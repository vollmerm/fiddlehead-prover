from __future__ import annotations

"""Rewriting engine and state for normalization/proof operations (untrusted).

The kernel owns rewrite rules, context equalities, indexing, congruence
reasoning, memoization, and induction-scheme registration. Higher-level proof
modules build on this engine.
"""

from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import (
    ContextManager,
    Dict,
    FrozenSet,
    Iterator,
    Optional,
    TYPE_CHECKING,
    Tuple,
)

from .syntax import (
    App,
    Const,
    Fun,
    Term,
    TypeConst,
    TypeTerm,
    TypeVar,
    V,
    Var,
    apply_subst,
    false,
    match,
    true,
)
from .trace import ProofNode, ProofTrace, Trace, _new_node, render_proof_trace
from .validation import (
    SortSignature,
    _matches_sort_name,
    _validate_rule_sorts,
    default_sort_signatures,
    infer_sort,
    infer_type,
)

if TYPE_CHECKING:
    from .theory import TheoremEnvironment


@dataclass(frozen=True)
class Rule:
    """A rewrite rule with optional equational side conditions.

    Attributes:
        lhs: Left-hand side pattern to match
        rhs: Right-hand side replacement
        conditions: Optional side conditions that must hold for the rule to apply
        skip_decrease_check: If True, skip the termination (decrease) check.
            Use this for induction hypothesis rules, lemmas, and other context rules
            where the decrease heuristic may incorrectly reject valid rewrites.
        name: Optional human-readable name. Theory installation registers the
            rule as ``theory.<theory-name>.<name>`` instead of a bare index.
            Ignored by rule equality and hashing.
        rigid: Variables that are *not* pattern variables. Matching only
            succeeds where a rigid variable lines up with itself. Contextual
            rules (clause assumptions, induction hypotheses) use this so that
            free variables of the clause, which denote fixed unknown values,
            are never instantiated.
    """

    lhs: Term
    rhs: Term
    conditions: Tuple[Tuple[Term, Term], ...] = ()
    skip_decrease_check: bool = False
    name: Optional[str] = field(default=None, compare=False)
    rigid: FrozenSet[Var] = frozenset()


def term_vars(term: Term) -> FrozenSet[Var]:
    """Return the set of variables occurring in ``term``."""

    out: set[Var] = set()
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Var):
            out.add(current)
        elif isinstance(current, Fun):
            stack.extend(current.args)
    return frozenset(out)


def rule_vars(rule: Rule) -> FrozenSet[Var]:
    """Return every variable occurring in a rule (sides and conditions)."""

    out = set(term_vars(rule.lhs)) | set(term_vars(rule.rhs))
    for left, right in rule.conditions:
        out |= term_vars(left) | term_vars(right)
    return frozenset(out)


def match_rule(rule: Rule, term: Term) -> Optional[Dict[Var, Term]]:
    """Match ``rule.lhs`` against ``term`` honouring ``rule.rigid``."""

    if not rule.rigid:
        return match(rule.lhs, term)
    initial: Dict[Var, Term] = {v: v for v in rule.rigid}
    return match(rule.lhs, term, initial)


class RuleIndex:
    """Index rules by lhs head symbol for faster candidate lookup."""

    def __init__(self, rules: list[Rule]):
        self.by_symbol: Dict[Optional[str], list[Rule]] = {}
        for rule in rules:
            match rule.lhs:
                case Fun(symbol, _):
                    self.by_symbol.setdefault(symbol, []).append(rule)
                case Var():
                    self.by_symbol.setdefault(None, []).append(rule)

    def get(self, term: Term) -> list[Rule]:
        match term:
            case Fun(symbol, _):
                return self.by_symbol.get(symbol, []) + self.by_symbol.get(None, [])
            case Var():
                return self.by_symbol.get(None, [])
        raise TypeError(f"Unsupported term type: {type(term)!r}")


def builtin_rules() -> list[Rule]:
    """Return core boolean/equality simplification rules."""

    x = V("builtin_x")
    y = V("builtin_y")
    return [
        Rule(App("eq", x, x), true),
        Rule(App("neq", x, x), false),
        Rule(App("if", true, x, y), x),
        Rule(App("if", false, x, y), y),
        Rule(App("if", x, y, y), y),
        Rule(App("if", x, true, true), true),
        Rule(App("if", x, false, false), false),
        Rule(App("not", true), false),
        Rule(App("not", false), true),
        Rule(App("and", true, x), x),
        Rule(App("and", false, x), false),
        Rule(App("and", x, true), x),
        Rule(App("and", x, false), false),
        Rule(App("and", x, x), x),
        Rule(App("or", true, x), true),
        Rule(App("or", false, x), x),
        Rule(App("or", x, true), true),
        Rule(App("or", x, false), x),
        Rule(App("or", x, x), x),
    ]


@dataclass(frozen=True)
class Context:
    """Local assumptions used for contextual equality reasoning.

    Equalities are split into three categories:
    - substitutions: equalities where at least one side is a bare variable (x = t)
      These act as local bindings and go into EqClasses for substitution behavior.
    - ground_equalities: equalities with no variables, used for EqClasses congruence closure
    - rewrite_equalities: non-ground equalities between compound terms
      (f(x) = g(y)). These become *rigid* rewrite rules: their variables are
      the clause's fixed unknowns, so they only rewrite exact occurrences.
    - ih_rules: induction hypotheses as conditional rules whose flexible
      (pattern) variables are exactly those generalized by the induction.

    Rewrite equalities and IH rules do NOT go into EqClasses.
    """

    substitutions: Tuple[Tuple[Term, Term], ...] = ()
    ground_equalities: Tuple[Tuple[Term, Term], ...] = ()
    rewrite_equalities: Tuple[Tuple[Term, Term], ...] = ()
    disequalities: Tuple[Tuple[Term, Term], ...] = ()
    ih_rules: Tuple[Rule, ...] = ()

    def is_empty(self) -> bool:
        return not (
            self.substitutions
            or self.ground_equalities
            or self.rewrite_equalities
            or self.disequalities
            or self.ih_rules
        )


BACKCHAIN_LIMIT = 4


@dataclass
class EngineConfig:
    """Normalization configuration: precedence plus AC operator sets."""

    precedence: Dict[str, int]
    assoc: set[str]
    comm: set[str]


def default_engine_config() -> EngineConfig:
    """Construct the default rewriting/ordering configuration."""

    return EngineConfig(
        precedence={
            "not": 2,
            "and": 2,
            "or": 2,
            "S": 2,
            "if": 1,
            "eq": 1,
            "neq": 1,
            "0": 0,
            "1": 0,
            "true": 0,
            "false": 0,
        },
        assoc=set(),
        comm=set(),
    )


def _prec(config: EngineConfig, symbol: str) -> int:
    return config.precedence.get(symbol, 0)


def _lpo_greater(config: EngineConfig, left: Term, right: Term) -> bool:
    if left is right:
        return False

    match left, right:
        case _, Var():
            return True
        case Var(), Fun():
            return False
        case Fun(left_symbol, left_args), Fun(right_symbol, right_args):
            if any(
                _lpo_greater(config, arg, right) or arg is right for arg in left_args
            ):
                return True
            if _prec(config, left_symbol) > _prec(config, right_symbol) and all(
                _lpo_greater(config, left, arg) for arg in right_args
            ):
                return True
            if left_symbol == right_symbol:
                for left_arg, right_arg in zip(left_args, right_args):
                    if left_arg is right_arg:
                        continue
                    if _lpo_greater(config, left_arg, right_arg):
                        return True
                    if _lpo_greater(config, right_arg, left_arg):
                        return False
    return False


def _decreases(config: EngineConfig, before: Term, after: Term) -> bool:
    return _lpo_greater(config, before, after)


def _term_key(term: Term) -> tuple[object, ...]:
    match term:
        case Fun(symbol, args):
            return (0, symbol, len(args), tuple(_term_key(arg) for arg in args))
        case Var(name):
            return (1, name)
    raise TypeError(f"Unsupported term type: {type(term)!r}")


def _rep_priority(term: Term) -> tuple[int, tuple[object, ...]]:
    match term:
        case Fun(_, args) if not args:
            return (0, _term_key(term))
        case Var():
            return (1, _term_key(term))
        case Fun():
            return (2, _term_key(term))
    raise TypeError(f"Unsupported term type: {type(term)!r}")


class EqClasses:
    """Union-find congruence closure over terms."""

    def __init__(self) -> None:
        self.parent: Dict[Term, Term] = {}
        self.rank: Dict[Term, int] = {}
        self.terms: set[Term] = set()
        self.rep: Dict[Term, Term] = {}

    def _ensure(self, term: Term) -> None:
        if term not in self.parent:
            self.parent[term] = term
            self.rank[term] = 0
            self.terms.add(term)
            self.rep[term] = term

    def _register(self, term: Term) -> None:
        self._ensure(term)
        match term:
            case Fun(_, args):
                for arg in args:
                    self._register(arg)

    def find(self, term: Term) -> Term:
        self._ensure(term)
        parent = self.parent[term]
        if parent is not term:
            self.parent[term] = self.find(parent)
        return self.parent[term]

    def union(self, left: Term, right: Term) -> bool:
        self._register(left)
        self._register(right)
        root_left = self.find(left)
        root_right = self.find(right)
        if root_left is root_right:
            return False

        swapped = False
        if self.rank[root_left] < self.rank[root_right]:
            root_left, root_right = root_right, root_left
            swapped = True
        elif self.rank[root_left] == self.rank[root_right] and _term_key(
            root_right
        ) < _term_key(root_left):
            root_left, root_right = root_right, root_left
            swapped = True

        self.parent[root_right] = root_left
        if not swapped:
            self.rank[root_left] += 1
        if _rep_priority(self.rep[root_right]) < _rep_priority(self.rep[root_left]):
            self.rep[root_left] = self.rep[root_right]
        return True

    def close_congruence(self) -> None:
        # Repeatedly merge terms with equal symbols and equivalent arguments.
        changed = True
        while changed:
            changed = False
            sig_to_term: Dict[Tuple[str, Tuple[Term, ...]], Term] = {}
            for term in list(self.terms):
                match term:
                    case Fun(symbol, args):
                        signature = (symbol, tuple(self.find(arg) for arg in args))
                        other = sig_to_term.get(signature)
                        if other is None:
                            sig_to_term[signature] = term
                        elif self.union(term, other):
                            changed = True

    def canonical(self, term: Term) -> Term:
        self._register(term)
        self.close_congruence()
        match term:
            case Var():
                return self.rep[self.find(term)]
            case Fun(symbol, args):
                canonical_args = tuple(self.canonical(arg) for arg in args)
                rebuilt = Fun(symbol, canonical_args)
                self._register(rebuilt)
                self.close_congruence()
                return self.rep[self.find(rebuilt)]
        raise TypeError(f"Unsupported term type: {type(term)!r}")

    def are_equal(self, left: Term, right: Term) -> bool:
        return self.canonical(left) is self.canonical(right)


def _build_eq_classes(ctx: Context, extra_terms: Tuple[Term, ...] = ()) -> EqClasses:
    eq_classes = EqClasses()
    for left, right in ctx.substitutions:
        eq_classes._register(left)
        eq_classes._register(right)
        eq_classes.union(left, right)
    for left, right in ctx.ground_equalities:
        eq_classes._register(left)
        eq_classes._register(right)
        eq_classes.union(left, right)
    for left, right in ctx.disequalities:
        eq_classes._register(left)
        eq_classes._register(right)
    for term in extra_terms:
        eq_classes._register(term)
    eq_classes.close_congruence()
    return eq_classes


def _schematic_rules(ctx: Context, config: EngineConfig) -> Iterator[Rule]:
    """Yield rewrite rules from context equalities that require pattern matching.

    Context equalities are oriented into rules and marked to skip the decrease
    check. Every variable in them is rigid: a clause assumption ``f(x) = g(x)``
    states a fact about the fixed (implicitly universally quantified) value
    ``x``, not ``forall x``, so it must only rewrite literal occurrences.
    """
    for lhs, rhs in ctx.rewrite_equalities:
        rigid = term_vars(lhs) | term_vars(rhs)
        left, right = orient_equality(config, lhs, rhs)
        yield Rule(left, right, skip_decrease_check=True, rigid=rigid)
    for ih in ctx.ih_rules:
        left, right = orient_equality(config, ih.lhs, ih.rhs)
        if left is ih.lhs:
            yield ih
        else:
            yield Rule(
                left,
                right,
                ih.conditions,
                skip_decrease_check=True,
                name=ih.name,
                rigid=ih.rigid,
            )


def orient_equality(config: EngineConfig, lhs: Term, rhs: Term) -> Tuple[Term, Term]:
    """Orient an equality for use as a contextual rewrite (LPO, then key order)."""

    if _decreases(config, lhs, rhs):
        return lhs, rhs
    if _decreases(config, rhs, lhs):
        return rhs, lhs
    if _term_key(lhs) <= _term_key(rhs):
        return rhs, lhs
    return lhs, rhs


def _ac_normalize(config: EngineConfig, term: Term) -> Term:
    match term:
        case Fun(symbol, (left, right)) if symbol in config.assoc:
            flat: list[Term] = []

            def collect(current: Term) -> None:
                match current:
                    case Fun(inner_symbol, (inner_left, inner_right)) if (
                        inner_symbol == symbol
                    ):
                        collect(inner_left)
                        collect(inner_right)
                    case _:
                        flat.append(current)

            collect(term)
            if symbol in config.comm:
                flat.sort(key=_term_key)

            out = flat[-1]
            for current in reversed(flat[:-1]):
                out = Fun(symbol, (current, out))
            return out

    return term


def is_ground(term: Term) -> bool:
    """Return ``True`` when ``term`` contains no variables."""

    match term:
        case Var():
            return False
        case Fun(_, args):
            return all(is_ground(arg) for arg in args)
    raise TypeError(f"Unsupported term type: {type(term)!r}")


@dataclass(frozen=True)
class InductionConstructor:
    """Constructor metadata for one induction step."""

    symbol: str
    arity: int
    recursive_positions: Tuple[int, ...] = ()


@dataclass(frozen=True)
class InductionScheme:
    """Named induction scheme for a specific sort."""

    name: str
    sort: str
    base_terms: Tuple[Term, ...]
    constructors: Tuple[InductionConstructor, ...]


def nat_induction_scheme(
    zero: Optional[Term] = None, succ_symbol: str = "S"
) -> InductionScheme:
    """Build the standard unary natural-number induction scheme."""

    if zero is None:
        zero = Const("0")
    return InductionScheme(
        name="nat",
        sort="Nat",
        base_terms=(zero,),
        constructors=(InductionConstructor(succ_symbol, 1, (0,)),),
    )


def list_induction_scheme(
    nil_symbol: str = "nil", cons_symbol: str = "cons"
) -> InductionScheme:
    """Build the standard list induction scheme."""

    return InductionScheme(
        name="list",
        sort="List",
        base_terms=(Const(nil_symbol),),
        constructors=(InductionConstructor(cons_symbol, 2, (1,)),),
    )


def map_induction_scheme(
    empty_symbol: str = "empty", put_symbol: str = "put"
) -> InductionScheme:
    """Build the standard map induction scheme."""

    return InductionScheme(
        name="map",
        sort="Map",
        base_terms=(Const(empty_symbol),),
        constructors=(InductionConstructor(put_symbol, 3, (0,)),),
    )


def tree_induction_scheme(
    leaf_symbol: str = "leaf", node_symbol: str = "node"
) -> InductionScheme:
    """Build the standard binary-tree induction scheme."""

    return InductionScheme(
        name="tree",
        sort="Tree",
        base_terms=(Const(leaf_symbol),),
        constructors=(InductionConstructor(node_symbol, 3, (0, 2)),),
    )


def int_induction_scheme(
    zero: Optional[Term] = None,
    succ_symbol: str = "zsucc",
    pred_symbol: str = "zpred",
) -> InductionScheme:
    """Build the standard integer induction scheme.

    Integer induction uses two synthetic constructors:

    * ``zsucc`` (successor) — represents ``zint(S(a), b)``
    * ``zpred`` (predecessor) — represents ``zint(a, S(b))``

    Both are Int -> Int and unfold the pair representation.
    """
    if zero is None:
        zero = Const("z0")
    return InductionScheme(
        name="int",
        sort="Int",
        base_terms=(zero,),
        constructors=(
            InductionConstructor(succ_symbol, 1, (0,)),
            InductionConstructor(pred_symbol, 1, (0,)),
        ),
    )


def var_matches_scheme(var: Var, scheme: InductionScheme) -> bool:
    return var.sort is None or var.sort == scheme.sort


@dataclass
class Engine:
    """Mutable proving engine with rules, caches, and typing/theory state."""

    rules: list[Rule]
    ctx: Context = Context()
    trace: Trace | None = None
    fuel: int = 1000
    config: EngineConfig = field(default_factory=default_engine_config)
    ground_cache: Dict[Term, Term] = field(default_factory=dict)
    schemes: Dict[str, InductionScheme] = field(default_factory=dict)
    sort_signatures: Dict[str, SortSignature] = field(
        default_factory=default_sort_signatures
    )
    sort_arities: Dict[str, int] = field(default_factory=dict)
    installed_theories: Dict[str, str] = field(default_factory=dict)
    theory: TheoremEnvironment | None = None

    def __post_init__(self) -> None:
        self.sort_signatures = dict(self.sort_signatures)
        self.sort_arities = dict(self.sort_arities)
        self.installed_theories = dict(self.installed_theories)
        self.index = RuleIndex(self.rules)
        self.memo: Dict[Term, Term] = {}
        self.eq_classes: Optional[EqClasses] = None
        self._var_intern: Dict[Tuple[str, Optional[str]], Var] = {}
        self._backchain_depth = 0
        for index, rule in enumerate(self.rules):
            _validate_rule_sorts(rule, self, f"rule[{index}]")

    @contextmanager
    def var_context(self) -> Iterator[None]:
        """Enter an engine-scoped variable interning context.

        Inside this context, ``V()`` uses the engine's private interner
        instead of the shared global one.  The context restores the previous
        state (or clears the shadow when no previous context existed).
        Idempotent: re-entering the same engine's context from a recursive
        call is a no-op.
        """
        from .syntax import _engine_interner

        current = _engine_interner.get()
        if current is self._var_intern:
            yield
            return
        token = _engine_interner.set(self._var_intern)
        try:
            yield
        finally:
            _engine_interner.reset(token)

    def _ensure_eq_classes(self, term: Optional[Term] = None) -> None:
        if self.eq_classes is None:
            extra = (term,) if term is not None else ()
            self.eq_classes = _build_eq_classes(self.ctx, extra)
        elif term is not None:
            self.eq_classes._register(term)
            self.eq_classes.close_congruence()

    def holds(self, left: Term, right: Term) -> bool:
        """Check equality under rewriting plus contextual assumptions."""

        left = self.normalize(left)
        right = self.normalize(right)
        self._ensure_eq_classes(left)
        self._ensure_eq_classes(right)
        eq_classes = self.eq_classes
        if eq_classes is None:
            raise RuntimeError("Equation classes were not initialized.")
        if self._disequal(left, right):
            return False
        return eq_classes.are_equal(left, right)

    def _disequal(self, left: Term, right: Term) -> bool:
        self._ensure_eq_classes(left)
        self._ensure_eq_classes(right)
        eq_classes = self.eq_classes
        if eq_classes is None:
            raise RuntimeError("Equation classes were not initialized.")
        for ctx_left, ctx_right in self.ctx.disequalities:
            if eq_classes.are_equal(left, ctx_left) and eq_classes.are_equal(
                right, ctx_right
            ):
                return True
            if eq_classes.are_equal(left, ctx_right) and eq_classes.are_equal(
                right, ctx_left
            ):
                return True
        return False

    def conditions_hold(
        self, conditions: Tuple[Tuple[Term, Term], ...], subst: Dict[Var, Term]
    ) -> bool:
        # Relieving a condition can itself require conditional rewriting; bound
        # the nesting (ACL2's backchain limit) so conditional rules whose
        # hypotheses mention their own left-hand side cannot recurse forever.
        if self._backchain_depth >= BACKCHAIN_LIMIT:
            return False
        saved_memo = self.memo
        self._backchain_depth += 1
        try:
            for left, right in conditions:
                if not self.holds(apply_subst(left, subst), apply_subst(right, subst)):
                    return False
            return True
        finally:
            self._backchain_depth -= 1
            self.memo = saved_memo

    def rewrite_once(self, term: Term, rule: Rule) -> Optional[Term]:
        """Apply one rule instance at the term root, if possible."""

        subst = match_rule(rule, term)
        if subst is None:
            return None
        if rule.conditions and not self.conditions_hold(rule.conditions, subst):
            return None
        new_term = apply_subst(rule.rhs, subst)
        if not rule.conditions and not rule.skip_decrease_check:
            symbol = getattr(term, "symbol", None)
            ac_symbols = self.config.assoc | self.config.comm
            if symbol in ac_symbols:
                new_term = _ac_normalize(self.config, new_term)
            if not _decreases(self.config, term, new_term):
                return None
        if self.trace is not None:
            self.trace.add(term, new_term, rule)
        return new_term

    def rewrite_term(self, term: Term) -> Term:
        """Rewrite one normalization step after recursively rewriting children."""

        if term in self.memo:
            return self.memo[term]

        self._ensure_eq_classes(term)
        if self.eq_classes is None:
            raise RuntimeError("Equation classes were not initialized.")
        term = self.eq_classes.canonical(term)

        match term:
            case Fun(symbol, args):
                rewritten_args = tuple(self.rewrite_term(arg) for arg in args)
                term = Fun(symbol, rewritten_args)

        term = _ac_normalize(self.config, term)
        term = self.eq_classes.canonical(term)

        match term:
            case Fun("eq", (left, right)):
                if self.eq_classes.are_equal(left, right):
                    self.memo[term] = true
                    return true
                if self._disequal(left, right):
                    self.memo[term] = false
                    return false
            case Fun("neq", (left, right)):
                if self.eq_classes.are_equal(left, right):
                    self.memo[term] = false
                    return false
                if self._disequal(left, right):
                    self.memo[term] = true
                    return true

        for rule in self.index.get(term):
            rewritten = self.rewrite_once(term, rule)
            if rewritten is not None:
                self.memo[term] = rewritten
                return rewritten

        for rule in _schematic_rules(self.ctx, self.config):
            rewritten = self.rewrite_once(term, rule)
            if rewritten is not None:
                self.memo[term] = rewritten
                return rewritten

        self.memo[term] = term
        return term

    def normalize(self, term: Term) -> Term:
        """Normalize a term to a rewrite fixed point within available fuel."""

        original = term
        original_is_ground = is_ground(original)
        context_free = self.ctx.is_empty()
        self._ensure_eq_classes(term)

        for _ in range(self.fuel):
            # rewrite_term performs a single rewrite layer, so memoized results are
            # only valid within one layer. Clearing avoids reusing stale
            # intermediate forms across normalize iterations.
            self.memo = {}
            if context_free and is_ground(term) and term in self.ground_cache:
                cached = self.ground_cache[term]
                if original_is_ground:
                    self.ground_cache[original] = cached
                return cached

            rewritten = self.rewrite_term(term)
            if rewritten == term:
                break
            term = rewritten

        if context_free and original_is_ground:
            self.ground_cache[original] = term
        if context_free and is_ground(term):
            self.ground_cache[term] = term
        return term

    def normalize_under_context(self, term: Term, ctx: Context) -> Term:
        """Normalize a term under a temporary context, restoring the original after."""

        saved_ctx = self.ctx
        saved_eq = self.eq_classes
        saved_memo = None if ctx.is_empty() else self.memo
        self.ctx = ctx
        self.eq_classes = None
        if saved_memo is not None:
            self.memo = {}
        try:
            return self.normalize(term)
        finally:
            self.ctx = saved_ctx
            self.eq_classes = saved_eq
            if saved_memo is not None:
                self.memo = saved_memo

    def holds_under_context(self, left: Term, right: Term, ctx: Context) -> bool:
        """Check equality under a temporary context, restoring the original after."""

        saved_ctx = self.ctx
        saved_eq = self.eq_classes
        saved_memo = None if ctx.is_empty() else self.memo
        self.ctx = ctx
        self.eq_classes = None
        if saved_memo is not None:
            self.memo = {}
        try:
            return self.holds(left, right)
        finally:
            self.ctx = saved_ctx
            self.eq_classes = saved_eq
            if saved_memo is not None:
                self.memo = saved_memo

    def register_scheme(self, scheme: InductionScheme) -> None:
        for index, base in enumerate(scheme.base_terms):
            base_type = infer_type(base, self)
            match base_type:
                case TypeConst(name, _):
                    if name != scheme.sort:
                        raise ValueError(
                            f"Induction scheme {scheme.name} base[{index}] has type "
                            f"{base_type}, expected {scheme.sort}."
                        )
                case _:
                    raise ValueError(
                        f"Induction scheme {scheme.name} base[{index}] has non-constructor "
                        f"type {base_type}."
                    )
        for constructor in scheme.constructors:
            signature = self.sort_signatures.get(constructor.symbol)
            if signature is None:
                continue
            if len(signature.arg_sorts) != constructor.arity:
                raise ValueError(
                    f"Induction constructor {constructor.symbol} arity {constructor.arity} "
                    f"mismatches declared arity {len(signature.arg_sorts)}."
                )
            if not _matches_sort_name(signature.result_sort, scheme.sort):
                raise ValueError(
                    f"Induction constructor {constructor.symbol} returns "
                    f"{signature.result_sort}, expected {scheme.sort}."
                )
            for position in constructor.recursive_positions:
                if position < 0 or position >= len(signature.arg_sorts):
                    raise ValueError(
                        f"Induction constructor {constructor.symbol} recursive arg index "
                        f"{position} out of range."
                    )
                expected = signature.arg_sorts[position]
                if not _matches_sort_name(expected, scheme.sort):
                    raise ValueError(
                        f"Induction constructor {constructor.symbol} recursive arg {position} "
                        f"sort {expected} does not match scheme sort {scheme.sort}."
                    )
        self.schemes[scheme.name] = scheme

    def get_scheme(self, name: str) -> Optional[InductionScheme]:
        return self.schemes.get(name)

    def get_scheme_for_sort(self, sort: str) -> Optional[InductionScheme]:
        for scheme in self.schemes.values():
            if scheme.sort == sort:
                return scheme
        return None

    def reset_rules(self, rules: list[Rule]) -> None:
        for index, rule in enumerate(rules):
            _validate_rule_sorts(rule, self, f"rule[{index}]")
        self.rules = list(rules)
        self.index = RuleIndex(self.rules)
        self.memo = {}
        self.eq_classes = None
        self.ground_cache.clear()

    def register_sort_signature(self, symbol: str, signature: SortSignature) -> None:
        self.sort_signatures[symbol] = signature

    def get_sort_signature(self, symbol: str) -> Optional[SortSignature]:
        return self.sort_signatures.get(symbol)


def make_engine(
    rules: list[Rule],
    ctx: Context = Context(),
    trace: Optional[Trace] = None,
    fuel: int = 1000,
    config: Optional[EngineConfig] = None,
    ground_cache: Optional[Dict[Term, Term]] = None,
    schemes: Optional[Dict[str, InductionScheme]] = None,
    sort_signatures: Optional[Dict[str, SortSignature]] = None,
    sort_arities: Optional[Dict[str, int]] = None,
    installed_theories: Optional[Dict[str, str]] = None,
) -> Engine:
    """Construct an ``Engine``.

    Every input is copied, so engines never share mutable state — installing
    a theory into one engine cannot affect another built from the same
    arguments. Two deliberate exceptions are shared by reference:
    ``ground_cache`` (pass one dict to several engines to reuse normalized
    ground terms) and ``trace`` (an output sink for rewrite steps).
    """

    cfg = (
        default_engine_config()
        if config is None
        else EngineConfig(
            precedence=dict(config.precedence),
            assoc=set(config.assoc),
            comm=set(config.comm),
        )
    )
    sigs = (
        default_sort_signatures() if sort_signatures is None else dict(sort_signatures)
    )
    return Engine(
        rules=list(rules),
        ctx=ctx,
        trace=trace,
        fuel=fuel,
        config=cfg,
        ground_cache={} if ground_cache is None else ground_cache,
        schemes={} if schemes is None else dict(schemes),
        sort_signatures=sigs,
        sort_arities={} if sort_arities is None else dict(sort_arities),
        installed_theories={}
        if installed_theories is None
        else dict(installed_theories),
    )


def normalize(term: Term, engine: Engine) -> Term:
    """Normalize via the provided engine."""

    return engine.normalize(term)


def register_induction_scheme(engine: Engine, scheme: InductionScheme) -> None:
    """Register an induction scheme on an engine."""

    engine.register_scheme(scheme)


def get_induction_scheme(engine: Engine, name: str) -> Optional[InductionScheme]:
    """Look up a registered induction scheme by name."""

    return engine.get_scheme(name)


def get_induction_scheme_for_sort(
    engine: Engine, sort: str
) -> Optional[InductionScheme]:
    """Return a registered induction scheme compatible with ``sort``."""

    return engine.get_scheme_for_sort(sort)


def register_sort_signature(
    engine: Engine, symbol: str, signature: SortSignature
) -> None:
    """Register a symbol sort signature on an engine."""

    engine.register_sort_signature(symbol, signature)


def get_sort_signature(engine: Engine, symbol: str) -> Optional[SortSignature]:
    """Get a symbol sort signature from an engine."""

    return engine.get_sort_signature(symbol)


__all__ = [
    "Term",
    "TypeTerm",
    "TypeVar",
    "TypeConst",
    "Var",
    "Fun",
    "V",
    "Const",
    "App",
    "true",
    "false",
    "match",
    "apply_subst",
    "Rule",
    "Context",
    "EngineConfig",
    "Engine",
    "InductionConstructor",
    "InductionScheme",
    "builtin_rules",
    "default_engine_config",
    "default_sort_signatures",
    "infer_type",
    "infer_sort",
    "nat_induction_scheme",
    "list_induction_scheme",
    "map_induction_scheme",
    "tree_induction_scheme",
    "int_induction_scheme",
    "make_engine",
    "normalize",
    "register_induction_scheme",
    "get_induction_scheme",
    "get_induction_scheme_for_sort",
    "register_sort_signature",
    "get_sort_signature",
    "SortSignature",
]
