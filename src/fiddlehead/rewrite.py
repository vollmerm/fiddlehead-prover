from __future__ import annotations

"""Rewriting engine and state for normalization/proof operations (untrusted).

The engine owns rewrite rules, context equalities, indexing, congruence
reasoning, memoization, and induction-scheme registration. Every
normalization also builds a lazy kernel proof (see :mod:`.certify`).
Higher-level proof modules build on this engine.
"""

from contextlib import contextmanager
import weakref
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
from .certify import (
    BridgeRuleProof,
    HypProof,
    KernelBridge,
    Pf,
    RuleProof,
    sym as pf_sym,
    trans as pf_trans,
)
from .logic.formula import Eqn, Hyp
from .notation import NotationTable, builtin_notations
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
    from .logic.kernel import LogicEnv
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
        proof: Why the rule holds (a kernel theorem or a goal hypothesis).
            Rules without one get a theorem from the engine's
            :class:`~fiddlehead.certify.KernelBridge` on first use: derived
            when that is easy, otherwise a tracked axiom. Ignored by rule
            equality and hashing.
    """

    lhs: Term
    rhs: Term
    conditions: Tuple[Tuple[Term, Term], ...] = ()
    skip_decrease_check: bool = False
    name: Optional[str] = field(default=None, compare=False)
    rigid: FrozenSet[Var] = frozenset()
    proof: Optional[RuleProof] = field(default=None, compare=False, repr=False)

    def flipped(self) -> "Rule":
        """The same equation used right to left."""

        proof = self.proof.flipped() if self.proof is not None else BridgeRuleProof(self, True)
        return Rule(
            self.rhs,
            self.lhs,
            self.conditions,
            skip_decrease_check=True,
            name=self.name,
            rigid=self.rigid,
            proof=proof,
        )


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
        Rule(App("implies", true, x), x),
        Rule(App("implies", false, x), true),
        Rule(App("implies", x, true), true),
        Rule(App("implies", x, x), true),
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
            "implies": 2,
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


def _lpo_greater(
    config: EngineConfig,
    left: Term,
    right: Term,
    memo: Optional[Dict[Tuple[int, int], bool]] = None,
) -> bool:
    """Whether ``left`` is greater than ``right`` in the term order.

    Results for pairs of subterms are remembered for the duration of one
    top-level comparison (keyed by object identity: the subterms stay
    alive until it returns). Without that, comparing terms such as deep
    unary numerals under ``mul`` takes exponential time."""

    if memo is None:
        memo = {}
    key = (id(left), id(right))
    cached = memo.get(key)
    if cached is not None:
        return cached
    result = _lpo_greater_step(config, left, right, memo)
    memo[key] = result
    return result


def _lpo_greater_step(
    config: EngineConfig, left: Term, right: Term, memo: Dict[Tuple[int, int], bool]
) -> bool:
    if left is right:
        return False

    match left, right:
        case _, Var():
            return True
        case Var(), Fun():
            return False
        case Fun(left_symbol, left_args), Fun(right_symbol, right_args):
            if any(
                _lpo_greater(config, arg, right, memo) or arg is right for arg in left_args
            ):
                return True
            if _prec(config, left_symbol) > _prec(config, right_symbol) and all(
                _lpo_greater(config, left, arg, memo) for arg in right_args
            ):
                return True
            if left_symbol == right_symbol:
                for left_arg, right_arg in zip(left_args, right_args):
                    if left_arg is right_arg:
                        continue
                    if _lpo_greater(config, left_arg, right_arg, memo):
                        return True
                    if _lpo_greater(config, right_arg, left_arg, memo):
                        return False
    return False


def _decreases(config: EngineConfig, before: Term, after: Term) -> bool:
    return _lpo_greater(config, before, after)


class RuleError(ValueError):
    """A rewrite rule that can never fire (or is otherwise unusable)."""


class NormalizationDiverged(RuntimeError):
    """Normalization did not reach a normal form: some rules probably loop."""


def _symbols_of(term: Term) -> set[str]:
    out: set[str] = set()
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Fun):
            out.add(current.symbol)
            stack.extend(current.args)
    return out


def check_rule_decreasing(rule: "Rule", config: EngineConfig, where: str = "") -> None:
    """Reject an unconditional rule that does not decrease in the term order.

    Such a rule would be skipped at every use (the engine only applies
    decreasing unconditional rules), so registering it is almost certainly a
    mistake. The error says how to fix it.
    """

    if rule.conditions or rule.skip_decrease_check or rule.rigid:
        return
    rhs = rule.rhs
    if _decreases(config, rule.lhs, rhs) or _decreases(
        config, rule.lhs, _ac_normalize(config, rhs)
    ):
        return
    label = f"{where}: " if where else ""
    text = f"{label}rule {rule.lhs} -> {rule.rhs} does not decrease in the term order, so it would never fire."
    extra = term_vars(rhs) - term_vars(rule.lhs)
    if isinstance(rule.lhs, Var):
        raise RuleError(f"{text} Its left-hand side is a variable.")
    if extra:
        names = ", ".join(sorted(v.name for v in extra))
        raise RuleError(f"{text} Its right-hand side has variables not on the left: {names}.")
    assert isinstance(rule.lhs, Fun)
    head = rule.lhs.symbol
    others = sorted(_symbols_of(rhs) - {head})
    needed = max((_prec(config, s) for s in others), default=0) + 1
    trial = EngineConfig(
        precedence={**config.precedence, head: max(needed, _prec(config, head))},
        assoc=config.assoc,
        comm=config.comm,
    )
    if _decreases(trial, rule.lhs, rhs):
        raise RuleError(
            f"{text} Give {head} a higher precedence than {', '.join(others)}: "
            f"engine.config.precedence[{head!r}] = {trial.precedence[head]}."
        )
    raise RuleError(
        f"{text} Raising the precedence of {head} does not help (is a recursive "
        "call on a smaller argument?). Reorient the rule, or pass "
        "skip_decrease_check=True if you know it terminates."
    )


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
    """Union-find congruence closure over terms, with explanations.

    Besides the union-find structure, a *proof forest* records why classes
    were merged (Nieuwenhuis–Oliveras): each edge carries either a lazy proof
    of the equation between its endpoints, or marks a congruence. ``explain``
    turns the forest path between two terms into a proof.
    """

    def __init__(self, bridge: KernelBridge) -> None:
        self.bridge = bridge
        self.parent: Dict[Term, Term] = {}
        self.rank: Dict[Term, int] = {}
        self.terms: set[Term] = set()
        self.rep: Dict[Term, Term] = {}
        self.edge: Dict[Term, Tuple[Term, object]] = {}
        self._dirty = False

    def _ensure(self, term: Term) -> None:
        if term not in self.parent:
            self.parent[term] = term
            self.rank[term] = 0
            self.terms.add(term)
            self.rep[term] = term
            self._dirty = True

    def _register(self, term: Term) -> None:
        if term in self.parent:
            return  # its subterms were registered with it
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

    def union(self, left: Term, right: Term, reason: object) -> bool:
        """Merge the classes of ``left`` and ``right``.

        ``reason`` is a :class:`Pf` proving ``left = right`` (either way
        round), or ``("cong", left, right)`` for a congruence.
        """

        self._register(left)
        self._register(right)
        root_left = self.find(left)
        root_right = self.find(right)
        if root_left is root_right:
            return False

        self._reroot(left)
        self.edge[left] = (right, reason)
        self._dirty = True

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

    def _reroot(self, node: Term) -> None:
        path: list[Tuple[Term, Term, object]] = []
        current = node
        while current in self.edge:
            nxt, reason = self.edge[current]
            path.append((current, nxt, reason))
            current = nxt
        for current, _, _ in path:
            del self.edge[current]
        for current, nxt, reason in path:
            self.edge[nxt] = (current, reason)

    def close_congruence(self) -> None:
        # Repeatedly merge terms with equal symbols and equivalent arguments.
        # Without any merge, distinct (hash-consed) terms are never congruent.
        if not self._dirty or not self.edge:
            return
        self._dirty = False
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
                        elif self.union(term, other, ("cong", term, other)):
                            changed = True

    # -- explanations -------------------------------------------------------

    def _edge_proof(self, node: Term, other: Term, reason: object) -> Pf:
        if isinstance(reason, Pf):
            return reason if reason.lhs == node else pf_sym(reason)
        assert isinstance(reason, tuple) and reason[0] == "cong"
        _, first, second = reason
        if first != node:
            first, second = second, first
        assert isinstance(first, Fun) and isinstance(second, Fun)
        return self.bridge.cong(
            first.symbol,
            [self.explain(a, b) for a, b in zip(first.args, second.args)],
        )

    def explain(self, left: Term, right: Term) -> Pf:
        """A proof of ``left = right`` for two terms in the same class."""

        if left == right:
            return self.bridge.refl(left)
        left_path = [left]
        while left_path[-1] in self.edge:
            left_path.append(self.edge[left_path[-1]][0])
        on_left = {t: i for i, t in enumerate(left_path)}
        right_path = [right]
        while right_path[-1] not in on_left:
            if right_path[-1] not in self.edge:
                raise ValueError(f"explain: {left} and {right} are not equal")
            right_path.append(self.edge[right_path[-1]][0])
        meet = right_path[-1]
        proof = self.bridge.refl(left)
        for node in left_path[: on_left[meet]]:
            nxt, reason = self.edge[node]
            proof = pf_trans(proof, self._edge_proof(node, nxt, reason))
        back = self.bridge.refl(right)
        for node in right_path[:-1]:
            nxt, reason = self.edge[node]
            back = pf_trans(back, self._edge_proof(node, nxt, reason))
        return pf_trans(proof, pf_sym(back))

    def canonical_pf(self, term: Term) -> Tuple[Term, Pf]:
        if not self.edge:
            # Nothing merged yet: every term is its own representative.
            self._register(term)
            return term, self.bridge.refl(term)
        self._register(term)
        self.close_congruence()
        match term:
            case Var():
                rep = self.rep[self.find(term)]
                return rep, self.explain(term, rep)
            case Fun(symbol, args):
                pairs = [self.canonical_pf(arg) for arg in args]
                rebuilt = Fun(symbol, tuple(t for t, _ in pairs))
                proof = self.bridge.cong(symbol, [p for _, p in pairs])
                self._register(rebuilt)
                self.close_congruence()
                rep = self.rep[self.find(rebuilt)]
                return rep, pf_trans(proof, self.explain(rebuilt, rep))
        raise TypeError(f"Unsupported term type: {type(term)!r}")

    def canonical(self, term: Term) -> Term:
        return self.canonical_pf(term)[0]

    def are_equal(self, left: Term, right: Term) -> bool:
        return self.canonical(left) is self.canonical(right)


def _build_eq_classes(
    ctx: Context, bridge: KernelBridge, extra_terms: Tuple[Term, ...] = ()
) -> EqClasses:
    eq_classes = EqClasses(bridge)
    for left, right in ctx.substitutions + ctx.ground_equalities:
        eq_classes._register(left)
        eq_classes._register(right)
        eq_classes.union(left, right, bridge.assume(left, right))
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
        proof = HypProof(Hyp.plain(Eqn(lhs, rhs)), flip=(left, right) != (lhs, rhs))
        yield Rule(left, right, skip_decrease_check=True, rigid=rigid, proof=proof)
    for ih in ctx.ih_rules:
        left, right = orient_equality(config, ih.lhs, ih.rhs)
        if left is ih.lhs:
            yield ih
        else:
            yield ih.flipped()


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


def _ac_normalize_pf(
    config: EngineConfig, bridge: KernelBridge, term: Term
) -> Tuple[Term, Pf]:
    normalized = _ac_normalize(config, term)
    if normalized == term:
        return term, bridge.refl(term)
    assert isinstance(term, Fun)
    return normalized, bridge.ac_step(
        term.symbol, term, normalized, comm=term.symbol in config.comm
    )


def _fully_bound(rule: "Rule", subst: Dict[Var, Term]) -> bool:
    """Whether every variable of the rule's conditions is bound (rigid
    variables count as bound), and the proof can be instantiated."""

    if rule.proof is not None and not rule.proof.can_apply(subst):
        return False
    for left, right in rule.conditions:
        for var in term_vars(left) | term_vars(right):
            if var not in subst and var not in rule.rigid:
                return False
    return True


def _match_modulo_comm(
    pattern: Term, term: Term, subst: Dict[Var, Term], comm: set[str]
) -> Iterator[Dict[Var, Term]]:
    """All matches of ``pattern`` against ``term`` where arguments of
    binary commutative symbols may be swapped."""

    if isinstance(pattern, Var):
        bound = subst.get(pattern)
        if bound is None:
            yield {**subst, pattern: term}
        elif bound == term:
            yield subst
        return
    assert isinstance(pattern, Fun)
    if not isinstance(term, Fun) or term.symbol != pattern.symbol:
        return
    if len(term.args) != len(pattern.args):
        return
    orders = [term.args]
    if pattern.symbol in comm and len(term.args) == 2 and term.args[0] != term.args[1]:
        orders.append((term.args[1], term.args[0]))
    for args in orders:
        partial: list[Dict[Var, Term]] = [subst]
        for p, t in zip(pattern.args, args):
            partial = [m for current in partial for m in _match_modulo_comm(p, t, current, comm)]
            if not partial:
                break
        yield from partial


def _comm_bridge(bridge: KernelBridge, config: EngineConfig, term: Term, target: Term) -> Pf:
    """``term = target`` where they differ by swapping arguments of
    commutative symbols."""

    if term == target:
        return bridge.refl(term)
    assert isinstance(term, Fun) and isinstance(target, Fun)
    if term.symbol in config.comm and len(term.args) == 2 and (
        term.args[0] == target.args[1] or term.args[1] == target.args[0]
    ):
        swapped = Fun(term.symbol, (term.args[1], term.args[0]))
        step = bridge.ac_step(term.symbol, term, swapped, comm=True)
        return pf_trans(step, _comm_bridge(bridge, config, swapped, target))
    return bridge.cong(
        term.symbol,
        [_comm_bridge(bridge, config, a, b) for a, b in zip(term.args, target.args)],
    )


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
    """Mutable proving engine with rules, caches, and typing/theory state.

    Every normalization also produces a lazy kernel proof (see
    :mod:`fiddlehead.certify`); the ``*_pf`` methods return it.
    """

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
    bridge: KernelBridge = field(default_factory=KernelBridge)
    validate_rules: bool = field(default=True, repr=False)
    notation: NotationTable = field(
        default_factory=lambda: NotationTable(builtin_notations()), repr=False
    )

    def __post_init__(self) -> None:
        self.sort_signatures = dict(self.sort_signatures)
        self.sort_arities = dict(self.sort_arities)
        self.installed_theories = dict(self.installed_theories)
        self.bridge.attach(self.sort_signatures, self.sort_arities)
        self.index = RuleIndex(self.rules)
        self.memo: Dict[Term, Tuple[Term, Pf]] = {}
        self.eq_classes: Optional[EqClasses] = None
        self._var_intern: Dict[Tuple[str, Optional[str]], Var] = {}
        self._backchain_depth = 0
        if self.validate_rules:
            for index, rule in enumerate(self.rules):
                _validate_rule_sorts(rule, self, f"rule[{index}]")
                check_rule_decreasing(rule, self.config, rule.name or f"rule[{index}]")
        self._fired: list[Rule] = []
        self._normalize_depth = 0
        self._condition_ok: Dict[Tuple[Term, Term], Pf] = {}
        self._condition_failed: set[Tuple[Term, Term, int]] = set()
        self._condition_stack: set[Tuple[Term, Term]] = set()
        found = _ENGINES.get(self.bridge.logic)
        if found is None or found() is None:
            _ENGINES[self.bridge.logic] = weakref.ref(self)

    @property
    def logic(self) -> "LogicEnv":
        """The kernel environment theorems from this engine live in."""

        return self.bridge.logic

    def derive(self, ctx: Context = Context()) -> Engine:
        """A fresh engine with the same rules and kernel link, under ``ctx``."""

        return make_engine(
            rules=self.rules,
            ctx=ctx,
            trace=self.trace,
            fuel=self.fuel,
            config=self.config,
            ground_cache=self.ground_cache,
            schemes=self.schemes,
            sort_signatures=self.sort_signatures,
            sort_arities=self.sort_arities,
            bridge=self.bridge,
            validate_rules=False,
            notation=self.notation,
        )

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

    def _ensure_eq_classes(self, term: Optional[Term] = None) -> EqClasses:
        if self.eq_classes is None:
            extra = (term,) if term is not None else ()
            self.eq_classes = _build_eq_classes(self.ctx, self.bridge, extra)
        elif term is not None:
            self.eq_classes._register(term)
            self.eq_classes.close_congruence()
        return self.eq_classes

    def holds(self, left: Term, right: Term) -> Optional[Pf]:
        """Check equality under rewriting plus contextual assumptions.

        Returns a (lazy) proof of ``left = right``, or ``None``.
        """

        left_nf, left_pf = self.normalize_pf(left)
        right_nf, right_pf = self.normalize_pf(right)
        eq_classes = self._ensure_eq_classes(left_nf)
        self._ensure_eq_classes(right_nf)
        if self._disequal(left_nf, right_nf) is not None:
            return None
        if not eq_classes.are_equal(left_nf, right_nf):
            return None
        return pf_trans(
            left_pf, pf_trans(self._explain(left_nf, right_nf), pf_sym(right_pf))
        )

    def _disequal(self, left: Term, right: Term) -> Optional[Pf]:
        """A proof of ``eq(left, right) = false`` from a context disequality."""

        eq_classes = self._ensure_eq_classes(left)
        self._ensure_eq_classes(right)
        bridge = self.bridge
        for ctx_left, ctx_right in self.ctx.disequalities:
            hyp = bridge.assume(App("eq", ctx_left, ctx_right), false)
            if eq_classes.are_equal(left, ctx_left) and eq_classes.are_equal(
                right, ctx_right
            ):
                to_ctx = bridge.cong(
                    "eq",
                    [self._explain(left, ctx_left), self._explain(right, ctx_right)],
                )
                return pf_trans(to_ctx, hyp)
            if eq_classes.are_equal(left, ctx_right) and eq_classes.are_equal(
                right, ctx_left
            ):
                to_ctx = bridge.cong(
                    "eq",
                    [self._explain(left, ctx_right), self._explain(right, ctx_left)],
                )
                return pf_trans(
                    to_ctx, pf_trans(bridge.eq_comm(ctx_right, ctx_left), hyp)
                )
        return None

    def _explain(self, left: Term, right: Term) -> Pf:
        """Proof of ``left = right`` for terms with the same canonical form."""

        eq_classes = self._ensure_eq_classes()
        left_c, left_pf = eq_classes.canonical_pf(left)
        right_c, right_pf = eq_classes.canonical_pf(right)
        return pf_trans(
            left_pf, pf_trans(eq_classes.explain(left_c, right_c), pf_sym(right_pf))
        )

    def conditions_hold(
        self, conditions: Tuple[Tuple[Term, Term], ...], subst: Dict[Var, Term]
    ) -> Optional[list[Pf]]:
        """Proofs of each instantiated condition, or ``None``."""

        # Relieving a condition can itself require conditional rewriting; bound
        # the nesting (ACL2's backchain limit) so conditional rules whose
        # hypotheses mention their own left-hand side cannot recurse forever.
        if self._backchain_depth >= BACKCHAIN_LIMIT:
            return None
        saved_memo = self.memo
        self._backchain_depth += 1
        try:
            proofs: list[Pf] = []
            for left, right in conditions:
                proof = self._condition(apply_subst(left, subst), apply_subst(right, subst))
                if proof is None:
                    return None
                proofs.append(proof)
            return proofs
        finally:
            self._backchain_depth -= 1
            self.memo = saved_memo

    def _condition(self, left: Term, right: Term) -> Optional[Pf]:
        """``holds`` for a rule condition, cached: successes always, failures
        per backchain depth; a condition already being relieved further up
        fails (it would only loop)."""

        key = (left, right)
        found = self._condition_ok.get(key)
        if found is not None:
            return found
        failed_key = (left, right, self._backchain_depth)
        if failed_key in self._condition_failed or key in self._condition_stack:
            return None
        self._condition_stack.add(key)
        try:
            proof = self.holds(left, right)
        finally:
            self._condition_stack.discard(key)
        if proof is None:
            self._condition_failed.add(failed_key)
        else:
            self._condition_ok[key] = proof
        return proof

    def rewrite_once(self, term: Term, rule: Rule) -> Optional[Tuple[Term, Pf]]:
        """Apply one rule instance at the term root, if possible.

        Matching is first syntactic; if that fails (or the instance's
        conditions fail) and the rule's left-hand side uses a commutative
        symbol, matches modulo commutativity are tried, with the reordering
        justified by an AC step.
        """

        if isinstance(rule.lhs, Var) and rule.lhs not in rule.rigid:
            # ``x -> r`` for an arbitrary ``x`` (e.g. the induction
            # hypothesis ``t1 = t2 if ...``) would match terms of any sort.
            return None
        subst = match_rule(rule, term)
        if subst is not None:
            found = self._apply_instance(term, rule, subst, None)
            if found is not None:
                return found
        comm = self.config.comm
        if not comm or not (_symbols_of(rule.lhs) & comm):
            return None
        initial: Dict[Var, Term] = {v: v for v in rule.rigid}
        for alt in _match_modulo_comm(rule.lhs, term, initial, comm):
            if subst is not None and alt == subst:
                continue
            instance = apply_subst(rule.lhs, alt)
            found = self._apply_instance(term, rule, alt, instance)
            if found is not None:
                return found
        return None

    def _apply_instance(
        self,
        term: Term,
        rule: Rule,
        subst: Dict[Var, Term],
        instance: Optional[Term],
    ) -> Optional[Tuple[Term, Pf]]:
        """Apply ``rule`` at ``subst``; ``instance`` (if given) is the rule's
        instantiated left-hand side, equal to ``term`` modulo commutativity."""

        if not self._sorts_fit(subst):
            return None
        if not _fully_bound(rule, subst):
            bound = self._bind_from_context(rule, subst)
            if bound is None:
                if rule.proof is not None and not rule.proof.can_apply(subst):
                    return None
            else:
                subst = bound
        condition_proofs: list[Pf] = []
        if rule.conditions:
            found = self.conditions_hold(rule.conditions, subst)
            if found is None:
                return None
            condition_proofs = found
        new_term = apply_subst(rule.rhs, subst)
        lhs = term if instance is None else instance
        proof = self.bridge.rule_step(rule, subst, condition_proofs, lhs, new_term)
        if instance is not None:
            proof = pf_trans(_comm_bridge(self.bridge, self.config, term, instance), proof)
        if not rule.conditions and not rule.skip_decrease_check:
            symbol = getattr(term, "symbol", None)
            ac_symbols = self.config.assoc | self.config.comm
            if symbol in ac_symbols:
                new_term, ac_proof = _ac_normalize_pf(self.config, self.bridge, new_term)
                proof = pf_trans(proof, ac_proof)
            if not _decreases(self.config, term, new_term):
                return None
        if self.trace is not None:
            self.trace.add(term, new_term, rule)
        self._fired.append(rule)
        return new_term, proof

    def _head_sort(self, term: Term) -> Optional[str]:
        """The name of ``term``'s sort, if it is evident from a variable's
        sort or a monomorphic result sort."""

        if isinstance(term, Var):
            return term.sort.split("[", 1)[0] if term.sort else None
        assert isinstance(term, Fun)
        signature = self.sort_signatures.get(term.symbol)
        if signature is not None and isinstance(signature.result_sort, TypeConst):
            return signature.result_sort.name
        return None

    def _sorts_fit(self, subst: Dict[Var, Term]) -> bool:
        """Matching ignores sorts; reject a match that binds a variable of
        one concrete sort to a term of another (the kernel would refuse to
        instantiate the rule's theorem)."""

        sorts = self.logic.sorts
        for var, term in subst.items():
            if var.sort is None:
                continue
            want = var.sort.split("[", 1)[0]
            have = self._head_sort(term)
            if have is not None and have != want and want in sorts and have in sorts:
                return False
        return True

    def _bind_from_context(
        self, rule: Rule, subst: Dict[Var, Term]
    ) -> Optional[Dict[Var, Term]]:
        """Bind a hypothesis rule's variables that its left-hand side does
        not determine by matching its conditions against context facts.

        For an IH ``forall y z. leq(x, y) = true, leq(y, z) = true ->
        leq(x, z) = true`` used on ``leq(x, c)``, ``y`` is found from a
        context assumption ``leq(x, b) = true``.
        """

        facts: list[Tuple[Term, Term]] = list(
            self.ctx.substitutions + self.ctx.ground_equalities + self.ctx.rewrite_equalities
        )
        facts += [(App("eq", l, r), false) for l, r in self.ctx.disequalities]

        def search(index: int, current: Dict[Var, Term]) -> Optional[Dict[Var, Term]]:
            if _fully_bound(rule, current):
                return current
            if index >= len(rule.conditions):
                return None
            cond_left, cond_right = rule.conditions[index]
            unbound = (term_vars(cond_left) | term_vars(cond_right)) - set(current)
            if not unbound:
                return search(index + 1, current)
            for fact_left, fact_right in facts:
                for left, right in ((fact_left, fact_right), (fact_right, fact_left)):
                    found = match(cond_left, left, dict(current))
                    if found is not None:
                        found = match(cond_right, right, found)
                    if found is not None:
                        result = search(index + 1, found)
                        if result is not None:
                            return result
            return search(index + 1, current)

        return search(0, dict(subst))

    def rewrite_term(self, term: Term) -> Tuple[Term, Pf]:
        """Rewrite one normalization step after recursively rewriting children."""

        cached = self.memo.get(term)
        if cached is not None:
            return cached
        original = term
        bridge = self.bridge

        eq_classes = self._ensure_eq_classes(term)
        term, proof = eq_classes.canonical_pf(term)

        match term:
            case Fun(symbol, args):
                rewritten = [self.rewrite_term(arg) for arg in args]
                proof = pf_trans(proof, bridge.cong(symbol, [p for _, p in rewritten]))
                term = Fun(symbol, tuple(t for t, _ in rewritten))

        term, ac_proof = _ac_normalize_pf(self.config, bridge, term)
        proof = pf_trans(proof, ac_proof)
        term, canon_proof = eq_classes.canonical_pf(term)
        proof = pf_trans(proof, canon_proof)

        def done(result: Term, step: Pf) -> Tuple[Term, Pf]:
            out = (result, pf_trans(proof, step))
            self.memo[original] = out
            return out

        match term:
            case Fun("eq", (left, right)):
                if eq_classes.are_equal(left, right):
                    return done(true, bridge.eq_true(self._explain(left, right)))
                diseq = self._disequal(left, right)
                if diseq is not None:
                    return done(false, diseq)
                distinct = bridge.distinct(left, right)
                if distinct is not None:
                    return done(false, distinct)
                injected = bridge.injective_eq(left, right)
                if injected is not None:
                    return done(injected.rhs, injected)
            case Fun("neq", (left, right)):
                to_not = bridge.definition("neq", 0, {Var("x"): left, Var("y"): right})
                if eq_classes.are_equal(left, right):
                    inner = bridge.cong("not", [bridge.eq_true(self._explain(left, right))])
                    return done(
                        false,
                        pf_trans(to_not, pf_trans(inner, bridge.definition("not", 0, {}))),
                    )
                diseq = self._disequal(left, right)
                if diseq is not None:
                    inner = bridge.cong("not", [diseq])
                    return done(
                        true,
                        pf_trans(to_not, pf_trans(inner, bridge.definition("not", 1, {}))),
                    )

        for rule in self.index.get(term):
            step = self.rewrite_once(term, rule)
            if step is not None:
                return done(*step)

        for rule in _schematic_rules(self.ctx, self.config):
            step = self.rewrite_once(term, rule)
            if step is not None:
                return done(*step)

        return done(term, bridge.refl(term))

    def normalize_pf(self, term: Term) -> Tuple[Term, Pf]:
        """Normalize ``term``; also return a lazy proof of ``term = result``.

        Raises :class:`NormalizationDiverged` when no normal form is reached
        within ``fuel`` rewrite rounds (or the recursion gets too deep).
        """

        if self._normalize_depth == 0:
            self._fired = []
        self._normalize_depth += 1
        try:
            return self._normalize_pf(term)
        except RecursionError:
            if self._normalize_depth > 1:
                raise
            raise NormalizationDiverged(self._divergence_message(term, "recursed too deeply"))
        finally:
            self._normalize_depth -= 1

    def _divergence_message(self, term: Term, what: str) -> str:
        counts: Dict[str, int] = {}
        for rule in self._fired[-2000:]:
            label = rule.name or f"{rule.lhs} -> {rule.rhs}"
            counts[label] = counts.get(label, 0) + 1
        busiest = sorted(counts.items(), key=lambda item: -item[1])[:4]
        rules = ", ".join(f"{name} ({n}x)" for name, n in busiest) or "<none>"
        shown = str(term)
        if len(shown) > 120:
            shown = shown[:117] + "..."
        return (
            f"Normalizing {shown} {what}. Most-used rules: {rules}. One of them "
            "probably loops; check its orientation (or skip_decrease_check)."
        )

    def _normalize_pf(self, term: Term) -> Tuple[Term, Pf]:
        original = term
        original_is_ground = is_ground(original)
        context_free = self.ctx.is_empty()
        self._ensure_eq_classes(term)
        proof = self.bridge.refl(term)

        for _ in range(self.fuel):
            # rewrite_term performs a single rewrite layer, so memoized results are
            # only valid within one layer. Clearing avoids reusing stale
            # intermediate forms across normalize iterations.
            self.memo = {}
            if context_free and is_ground(term) and term in self.ground_cache:
                cached = self.ground_cache[term]
                cached_proof = self.bridge.ground_proofs.get(term)
                # The cache may be shared with an engine using another
                # kernel link; only reuse results this link can justify.
                if cached_proof is not None and cached_proof.rhs == cached:
                    proof = pf_trans(proof, cached_proof)
                    if original_is_ground:
                        self.ground_cache[original] = cached
                        self.bridge.ground_proofs[original] = proof
                    return cached, proof

            rewritten, step = self.rewrite_term(term)
            if rewritten == term:
                break
            proof = pf_trans(proof, step)
            term = rewritten
        else:
            raise NormalizationDiverged(
                self._divergence_message(
                    original, f"did not reach a normal form in {self.fuel} rounds"
                )
            )

        if context_free and original_is_ground:
            self.ground_cache[original] = term
            self.bridge.ground_proofs[original] = proof
        if context_free and is_ground(term):
            self.ground_cache[term] = term
            self.bridge.ground_proofs[term] = self.bridge.refl(term)
        return term, proof

    def normalize(self, term: Term) -> Term:
        """Normalize a term to a rewrite fixed point within available fuel."""

        return self.normalize_pf(term)[0]

    def normalize_under_context(self, term: Term, ctx: Context) -> Term:
        """Normalize a term under a temporary context, restoring the original after."""

        saved_ctx = self.ctx
        saved_eq = self.eq_classes
        saved_memo = None if ctx.is_empty() else self.memo
        self.ctx = ctx
        self.eq_classes = None
        saved_caches = (self._condition_ok, self._condition_failed)
        self._condition_ok, self._condition_failed = {}, set()
        if saved_memo is not None:
            self.memo = {}
        try:
            return self.normalize(term)
        finally:
            self.ctx = saved_ctx
            self.eq_classes = saved_eq
            self._condition_ok, self._condition_failed = saved_caches
            if saved_memo is not None:
                self.memo = saved_memo

    def holds_under_context(self, left: Term, right: Term, ctx: Context) -> Optional[Pf]:
        """Check equality under a temporary context, restoring the original after."""

        saved_ctx = self.ctx
        saved_eq = self.eq_classes
        saved_memo = None if ctx.is_empty() else self.memo
        self.ctx = ctx
        self.eq_classes = None
        saved_caches = (self._condition_ok, self._condition_failed)
        self._condition_ok, self._condition_failed = {}, set()
        if saved_memo is not None:
            self.memo = {}
        try:
            return self.holds(left, right)
        finally:
            self.ctx = saved_ctx
            self.eq_classes = saved_eq
            self._condition_ok, self._condition_failed = saved_caches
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
            check_rule_decreasing(rule, self.config, rule.name or f"rule[{index}]")
        self.rules = list(rules)
        self.index = RuleIndex(self.rules)
        self._condition_ok = {}
        self._condition_failed = set()
        self.memo = {}
        self.eq_classes = None
        self.ground_cache.clear()
        self.bridge.ground_proofs.clear()

    def register_sort_signature(self, symbol: str, signature: SortSignature) -> None:
        self.sort_signatures[symbol] = signature

    def get_sort_signature(self, symbol: str) -> Optional[SortSignature]:
        return self.sort_signatures.get(symbol)


# The engine whose notation shows theorems of each kernel environment (the
# first live engine of the family; derived engines share its notation).
_ENGINES: "weakref.WeakKeyDictionary[LogicEnv, weakref.ref[Engine]]" = weakref.WeakKeyDictionary()


def engine_for(logic: "LogicEnv") -> Optional[Engine]:
    """An engine for the kernel environment ``logic``, if one is alive."""

    found = _ENGINES.get(logic)
    return found() if found is not None else None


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
    bridge: Optional[KernelBridge] = None,
    validate_rules: bool = True,
    signatures: Optional[Dict[str, SortSignature]] = None,
    precedence: Optional[Dict[str, int]] = None,
    notation: Optional[NotationTable] = None,
) -> Engine:
    """Construct an ``Engine``.

    Every input is copied, so engines never share mutable state — installing
    a theory into one engine cannot affect another built from the same
    arguments. Two deliberate exceptions are shared by reference:
    ``ground_cache`` (pass one dict to several engines to reuse normalized
    ground terms), ``trace`` (an output sink for rewrite steps), and
    ``notation`` (engines derived from one another read and write the same
    notation and program variables).
    """

    cfg = (
        default_engine_config()
        if config is None
        else EngineConfig(
            # Builtin symbols keep their default ranks unless overridden, so
            # the builtin rules stay decreasing under a custom config.
            precedence={**default_engine_config().precedence, **config.precedence},
            assoc=set(config.assoc),
            comm=set(config.comm),
        )
    )
    sigs = (
        default_sort_signatures() if sort_signatures is None else dict(sort_signatures)
    )
    # Extra signatures/precedences are in place before ``rules`` are checked,
    # so rules can mention symbols declared here.
    sigs.update(signatures or {})
    cfg.precedence.update(precedence or {})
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
        bridge=KernelBridge() if bridge is None else bridge,
        validate_rules=validate_rules,
        notation=NotationTable(builtin_notations()) if notation is None else notation,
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
    "RuleError",
    "NormalizationDiverged",
    "check_rule_decreasing",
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
