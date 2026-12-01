from __future__ import annotations

"""Connecting the untrusted engine to the trusted kernel (untrusted).

* :class:`Pf` is a *lazy* kernel proof of ``lhs = rhs``. The rewriting
  engine builds one for every step it takes, but kernel inferences only run
  when a successful proof forces it with :meth:`Pf.thm`. Failed search
  branches therefore cost no kernel work.
* :class:`RuleProof` says why a rewrite rule holds: a kernel theorem
  (:class:`TheoremProof`) or a hypothesis of the goal (:class:`HypProof`).
* :class:`KernelBridge` owns an engine's :class:`~fiddlehead.logic.LogicEnv`.
  It mirrors the engine's symbol signatures into it, gives rules without a
  proof a theorem (derived when possible, otherwise a tracked axiom), and
  holds associativity/commutativity theorems for AC normalization.

Nothing here is trusted: a bug can only make :meth:`Pf.thm` raise.
"""

from dataclasses import dataclass
import sys
from typing import (
    TYPE_CHECKING,
    Callable,
    Dict,
    Iterable,
    Mapping,
    Optional,
    Sequence,
    Tuple,
)

from .logic import kernel as K
from .logic.conv import Rewriter, RewriteError
from .logic.formula import Eqn, Hyp, Sequent, term_vars
from .syntax import Fun, Term, TypeConst, TypeTerm, TypeVar, Var, apply_subst
from .validation import SortSignature

if TYPE_CHECKING:
    from .rewrite import Rule

TRUE = K.TRUE
FALSE = K.FALSE


class ReplayError(RuntimeError):
    """A lazy proof could not be turned into a kernel theorem."""


# ---------------------------------------------------------------------------
# Lazy proofs
# ---------------------------------------------------------------------------


class Pf:
    """A lazy proof of ``lhs = rhs`` (possibly under hypotheses)."""

    __slots__ = ("lhs", "rhs", "_build", "_parts", "_thm")

    def __init__(
        self,
        lhs: Term,
        rhs: Term,
        build: Optional[Callable[[], K.Theorem]] = None,
        parts: Optional[Tuple["Pf", ...]] = None,
    ) -> None:
        self.lhs = lhs
        self.rhs = rhs
        self._build = build
        self._parts = parts
        self._thm: Optional[K.Theorem] = None

    @property
    def is_refl(self) -> bool:
        return self.lhs == self.rhs

    def thm(self) -> K.Theorem:
        if self._thm is not None:
            return self._thm
        if self._parts is not None:
            result: Optional[K.Theorem] = None
            for part in self._parts:
                step = part.thm()
                result = step if result is None else K.trans(result, step)
            assert result is not None
        else:
            assert self._build is not None
            result = self._build()
        if result.lhs != self.lhs or result.rhs != self.rhs:
            raise ReplayError(
                f"proof replay mismatch: expected {self.lhs} = {self.rhs}, "
                f"got {result.concl}"
            )
        self._thm = result
        return result

    def __repr__(self) -> str:
        return f"Pf({self.lhs} = {self.rhs})"


def force(pf: Pf) -> K.Theorem:
    """Force a lazy proof, with a recursion limit suitable for deep proofs."""

    limit = sys.getrecursionlimit()
    if limit < 20000:
        sys.setrecursionlimit(20000)
    try:
        return pf.thm()
    finally:
        sys.setrecursionlimit(limit)


def trans(first: Pf, second: Pf) -> Pf:
    if first.is_refl:
        return second
    if second.is_refl:
        return first
    if first.rhs != second.lhs:
        raise ReplayError(f"trans: {first.rhs} and {second.lhs} differ")
    parts = (first._parts or (first,)) + (second._parts or (second,))
    return Pf(first.lhs, second.rhs, parts=parts)


def sym(pf: Pf) -> Pf:
    if pf.is_refl:
        return pf
    return Pf(pf.rhs, pf.lhs, lambda: K.sym(pf.thm()))


def of_thm(thm: K.Theorem) -> Pf:
    pf = Pf(thm.lhs, thm.rhs)
    pf._thm = thm
    return pf


# ---------------------------------------------------------------------------
# Rule justifications
# ---------------------------------------------------------------------------


class RuleProof:
    """Why a rewrite rule ``lhs -> rhs if conditions`` holds."""

    def flipped(self) -> "RuleProof":
        raise NotImplementedError

    def can_apply(self, subst: Mapping[Var, Term]) -> bool:
        return True

    def build(
        self,
        bridge: "KernelBridge",
        rule: "Rule",
        subst: Mapping[Var, Term],
        conditions: Sequence[Pf],
    ) -> K.Theorem:
        raise NotImplementedError


@dataclass(frozen=True)
class TheoremProof(RuleProof):
    """The rule is (an orientation of) a theorem ``conds |- lhs = rhs``.

    The theorem's free variables are the rule's pattern variables; its
    hypotheses must be exactly the rule's conditions.
    """

    theorem: K.Theorem
    flip: bool = False

    def flipped(self) -> "TheoremProof":
        return TheoremProof(self.theorem, not self.flip)

    def build(
        self,
        bridge: "KernelBridge",
        rule: "Rule",
        subst: Mapping[Var, Term],
        conditions: Sequence[Pf],
    ) -> K.Theorem:
        thm = K.inst(self.theorem, dict(subst))
        for (left, right), cond in zip(rule.conditions, conditions):
            hyp = Hyp.plain(Eqn(apply_subst(left, dict(subst)), apply_subst(right, dict(subst))))
            if hyp in thm.hyps:
                thm = K.cut(thm, hyp, cond.thm())
        if self.flip:
            thm = K.sym(thm)
        return thm


@dataclass(frozen=True)
class HypProof(RuleProof):
    """The rule is a hypothesis of the goal (an assumption or an IH).

    ``eq_elim`` marks a hypothesis ``... -> eq(l, r) = true`` used as
    ``l -> r``. The hypothesis' bound variables are the pattern variables;
    its premises are the rule's conditions.
    """

    hyp: Hyp
    flip: bool = False
    eq_elim: bool = False

    def flipped(self) -> "HypProof":
        return HypProof(self.hyp, not self.flip, self.eq_elim)

    def can_apply(self, subst: Mapping[Var, Term]) -> bool:
        return all(v in subst for v in self.hyp.bound)

    def build(
        self,
        bridge: "KernelBridge",
        rule: "Rule",
        subst: Mapping[Var, Term],
        conditions: Sequence[Pf],
    ) -> K.Theorem:
        if self.hyp.is_plain:
            thm = K.assume(bridge.logic, self.hyp)
        else:
            binding = {v: subst[v] for v in self.hyp.bound}
            thm = K.use_hyp(bridge.logic, self.hyp, binding, [c.thm() for c in conditions])
        if self.eq_elim:
            thm = K.eq_elim(thm)
        if self.flip:
            thm = K.sym(thm)
        return thm


@dataclass(frozen=True)
class BridgeRuleProof(RuleProof):
    """Use the bridge's theorem for ``rule`` (a rule given without a proof)."""

    rule: "Rule"
    flip: bool = False

    def flipped(self) -> "BridgeRuleProof":
        return BridgeRuleProof(self.rule, not self.flip)

    def build(
        self,
        bridge: "KernelBridge",
        rule: "Rule",
        subst: Mapping[Var, Term],
        conditions: Sequence[Pf],
    ) -> K.Theorem:
        return TheoremProof(bridge.rule_theorem(self.rule), self.flip).build(
            bridge, rule, subst, conditions
        )


# ---------------------------------------------------------------------------
# The bridge
# ---------------------------------------------------------------------------


def new_logic_env() -> K.LogicEnv:
    """A logic environment with the builtin datatypes every engine assumes."""

    logic = K.LogicEnv()
    nat = TypeConst("Nat")
    logic.declare_datatype("Nat", [("0", ()), ("S", (nat,))])
    logic.define("1", SortSignature((), nat), [(Fun("1", ()), Fun("S", (Fun("0", ()),)))])
    bool_t = TypeConst("Bool")
    b = Var("b", "Bool")
    logic.define(
        "implies",
        SortSignature((bool_t, bool_t), bool_t),
        [
            (Fun("implies", (TRUE, b)), b),
            (Fun("implies", (FALSE, b)), TRUE),
        ],
    )
    return logic


def _term_symbols(term: Term) -> set[str]:
    out: set[str] = set()
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Fun):
            out.add(current.symbol)
            stack.extend(current.args)
    return out


def _type_names(type_term: TypeTerm, out: Dict[str, int]) -> None:
    if isinstance(type_term, TypeConst):
        out.setdefault(type_term.name, len(type_term.args))
        for arg in type_term.args:
            _type_names(arg, out)


def _rename_type_vars(sig: SortSignature) -> SortSignature:
    mapping: Dict[TypeVar, TypeVar] = {}

    def go(t: TypeTerm) -> TypeTerm:
        if isinstance(t, TypeVar):
            if t not in mapping:
                mapping[t] = TypeVar(f"T{len(mapping)}")
            return mapping[t]
        assert isinstance(t, TypeConst)
        return TypeConst(t.name, tuple(go(a) for a in t.args))

    args = tuple(go(a) for a in sig.arg_sorts)
    return SortSignature(args, go(sig.result_sort))


class KernelBridge:
    """Per-engine-family link to a :class:`~fiddlehead.logic.LogicEnv`."""

    def __init__(self, logic: Optional[K.LogicEnv] = None) -> None:
        self.logic = logic if logic is not None else new_logic_env()
        self.sort_signatures: Dict[str, SortSignature] = {}
        self.sort_arities: Dict[str, int] = {}
        self._synced: set[str] = set()
        self.attached = False
        self.ground_proofs: Dict[Term, Pf] = {}
        self._rule_theorems: Dict["Rule", K.Theorem] = {}
        self.assoc: Dict[str, K.Theorem] = {}
        self.comm: Dict[str, K.Theorem] = {}
        self._axiom_names: set[str] = set()
        self._derive_lemmas: Optional[Tuple[int, list[K.Theorem]]] = None

    # -- signatures ---------------------------------------------------------

    def attach(
        self, sort_signatures: Dict[str, SortSignature], sort_arities: Dict[str, int]
    ) -> None:
        """Follow an engine's (live) signature tables (only the first engine)."""

        if self.attached:
            return
        self.attached = True
        self.sort_signatures = sort_signatures
        self.sort_arities = sort_arities

    def sync(
        self,
        terms: Optional[Iterable[Term]] = None,
        symbols: Optional[Iterable[str]] = None,
        exclude: Iterable[str] = (),
    ) -> None:
        """Declare engine symbols the logic does not know yet (as
        uninterpreted functions), with the sorts their signatures use.

        With ``terms``/``symbols``, only the symbols occurring there are
        declared; otherwise every engine symbol is.
        """

        logic = self.logic
        if terms is None and symbols is None:
            needed = set(self.sort_signatures)
        else:
            needed = set(symbols or ())
            for term in terms or ():
                needed |= _term_symbols(term)
        needed -= set(exclude)
        needed -= self._synced
        for symbol in sorted(needed):
            sig = self.sort_signatures.get(symbol)
            if sig is None:
                continue
            existing = logic.sort_signatures.get(symbol)
            if existing is None:
                self.declare_sorts(sig)
                logic.declare_function(symbol, sig)
            elif _rename_type_vars(existing) != _rename_type_vars(sig):
                raise ValueError(
                    f"Symbol {symbol!r} has signature {sig} in the engine but "
                    f"{existing} in the logic."
                )
            self._synced.add(symbol)

    def declare_sorts(self, sig: SortSignature) -> None:
        """Declare (as abstract sorts) the sorts ``sig`` uses that are new."""

        sorts: Dict[str, int] = {}
        for t in (*sig.arg_sorts, sig.result_sort):
            _type_names(t, sorts)
        for name, arity in sorts.items():
            if name not in self.logic.sorts:
                self.logic.declare_sort(name, self.sort_arities.get(name, arity))

    def mark_synced(self, symbol: str) -> None:
        self._synced.add(symbol)

    # -- lazy proof constructors ---------------------------------------------

    def refl(self, term: Term) -> Pf:
        return Pf(term, term, lambda: K.refl(self.logic, term))

    def cong(self, symbol: str, args: Sequence[Pf]) -> Pf:
        left = Fun(symbol, tuple(a.lhs for a in args))
        if all(a.is_refl for a in args):
            return self.refl(left)
        right = Fun(symbol, tuple(a.rhs for a in args))
        proofs = tuple(args)

        def build() -> K.Theorem:
            return K.cong(
                self.logic,
                symbol,
                [K.refl(self.logic, p.lhs) if p.is_refl else p.thm() for p in proofs],
            )

        return Pf(left, right, build)

    def assume(self, left: Term, right: Term) -> Pf:
        """``left = right |- left = right``"""

        return Pf(left, right, lambda: K.assume(self.logic, Eqn(left, right)))

    def rule_step(
        self,
        rule: "Rule",
        subst: Mapping[Var, Term],
        conditions: Sequence[Pf],
        lhs: Term,
        rhs: Term,
    ) -> Pf:
        subst = dict(subst)
        conds = tuple(conditions)

        def build() -> K.Theorem:
            proof = rule.proof if rule.proof is not None else self.rule_proof(rule)
            return proof.build(self, rule, subst, conds)

        return Pf(lhs, rhs, build)

    def eq_true(self, pf: Pf) -> Pf:
        """``a = b``  ==>  ``eq(a, b) = true``"""

        return Pf(Fun("eq", (pf.lhs, pf.rhs)), TRUE, lambda: K.eq_true(self._thm(pf)))

    def _thm(self, pf: Pf) -> K.Theorem:
        return K.refl(self.logic, pf.lhs) if pf.is_refl else pf.thm()

    def eq_comm(self, a: Term, b: Term) -> Pf:
        """``eq(a, b) = eq(b, a)``"""

        if a == b:
            return self.refl(Fun("eq", (a, b)))
        return Pf(Fun("eq", (a, b)), Fun("eq", (b, a)), lambda: eq_comm_thm(self.logic, a, b))

    def distinct(self, left: Term, right: Term) -> Optional[Pf]:
        """``eq(C(..), D(..)) = false`` for distinct constructors ``C``, ``D``."""

        if not (isinstance(left, Fun) and isinstance(right, Fun)):
            return None
        constructors = self.logic.constructors
        dt = constructors.get(left.symbol)
        if dt is None or left.symbol == right.symbol or constructors.get(right.symbol) is not dt:
            return None

        def build() -> K.Theorem:
            absurd = K.explode(K.assume(self.logic, Eqn(left, right)), Eqn(TRUE, FALSE))
            return K.eq_false(absurd, left, right)

        return Pf(Fun("eq", (left, right)), FALSE, build)

    def injective_eq(self, left: Term, right: Term) -> Optional[Pf]:
        """``eq(C(..a..), C(..b..)) = eq(a, b)`` when the arguments differ in
        exactly one position."""

        if not (
            isinstance(left, Fun)
            and isinstance(right, Fun)
            and left.symbol == right.symbol
            and left.symbol in self.logic.constructors
        ):
            return None
        diffs = [i for i, (a, b) in enumerate(zip(left.args, right.args)) if a != b]
        if len(diffs) != 1:
            return None
        index = diffs[0]
        target = Fun("eq", (left.args[index], right.args[index]))
        return Pf(
            Fun("eq", (left, right)),
            target,
            lambda: injective_eq_thm(self.logic, left, right, index),
        )

    def definition(self, symbol: str, index: int, subst: Mapping[Var, Term]) -> Pf:
        thm = self.logic.definition_theorems(symbol)[index]
        lhs = apply_subst(thm.lhs, dict(subst))
        rhs = apply_subst(thm.rhs, dict(subst))
        return Pf(lhs, rhs, lambda: K.inst(thm, dict(subst)))

    def ac_step(self, op: str, before: Term, after: Term, comm: bool) -> Pf:
        if before == after:
            return self.refl(before)

        def build() -> K.Theorem:
            assoc, comm_thm = self.ac_theorems(op, comm)
            return K.ac_eq(assoc, comm_thm, before, after)

        return Pf(before, after, build)

    # -- rule theorems ---------------------------------------------------------

    def rule_proof(self, rule: "Rule") -> RuleProof:
        return TheoremProof(self.rule_theorem(rule))

    def rule_theorem(self, rule: "Rule") -> K.Theorem:
        """A theorem for a rule given without one: derived or an axiom."""

        cached = self._rule_theorems.get(rule)
        if cached is not None:
            return cached
        self.sync(terms=[rule.lhs, rule.rhs, *(t for c in rule.conditions for t in c)])
        eqn = Eqn(rule.lhs, rule.rhs)
        hyps = [Hyp.plain(Eqn(left, right)) for left, right in rule.conditions]
        thm = None
        if not rule.conditions:
            thm = derive_equation(self.logic, eqn, self._definition_lemmas())
        if thm is None:
            thm = self.logic.axiom(self._axiom_name(rule.name or f"rule {rule.lhs} -> {rule.rhs}"), Sequent.of(eqn, hyps))
        self._rule_theorems[rule] = thm
        return thm

    def axiom(self, name: str, sequent: Sequent) -> K.Theorem:
        terms = [t for h in sequent.hyps for e in h.equations() for t in e.terms()]
        self.sync(terms=[*terms, *sequent.concl.terms()])
        return self.logic.axiom(self._axiom_name(name), sequent)

    def _axiom_name(self, base: str) -> str:
        name = base
        n = 2
        while name in self.logic.axioms:
            name = f"{base}#{n}"
            n += 1
        return name

    def _definition_lemmas(self) -> list[K.Theorem]:
        count = len(self.logic.definitions)
        if self._derive_lemmas is None or self._derive_lemmas[0] != count:
            lemmas = [
                thm
                for symbol in self.logic.definitions
                for thm in self.logic.definition_theorems(symbol)
            ]
            self._derive_lemmas = (count, lemmas)
        return self._derive_lemmas[1]

    def ac_theorems(self, op: str, comm: bool) -> Tuple[K.Theorem, Optional[K.Theorem]]:
        """Assoc (and comm) theorems for ``op``; asserted as axioms if never
        proved (see :meth:`set_assoc` / :meth:`set_comm`)."""

        x, y, z = Var("ac_x"), Var("ac_y"), Var("ac_z")

        def f(a: Term, b: Term) -> Term:
            return Fun(op, (a, b))

        if op not in self.assoc:
            self.assoc[op] = self.axiom(
                f"{op}-assoc", Sequent.of(Eqn(f(f(x, y), z), f(x, f(y, z))))
            )
        if comm and op not in self.comm:
            self.comm[op] = self.axiom(f"{op}-comm", Sequent.of(Eqn(f(x, y), f(y, x))))
        return self.assoc[op], (self.comm[op] if comm else None)

    def set_assoc(self, thm: K.Theorem) -> None:
        self.assoc[K._check_assoc(thm)] = thm

    def set_comm(self, thm: K.Theorem) -> None:
        if not isinstance(thm.lhs, Fun):
            raise ValueError("Not a commutativity theorem.")
        K._check_comm(thm, thm.lhs.symbol)
        self.comm[thm.lhs.symbol] = thm


# ---------------------------------------------------------------------------
# Derived rules
# ---------------------------------------------------------------------------


def eq_comm_thm(logic: K.LogicEnv, a: Term, b: Term) -> K.Theorem:
    """``|- eq(a, b) = eq(b, a)`` by case analysis on ``eq(a, b)``."""

    eq_ab = Fun("eq", (a, b))
    # eq(a, b) = true: then a = b, so eq(b, a) = true too.
    hyp_t = K.assume(logic, Eqn(eq_ab, TRUE))
    ab = K.eq_elim(hyp_t)
    ba_true = K.eq_true(K.sym(ab))
    case_t = K.trans(hyp_t, K.sym(ba_true))
    # eq(a, b) = false: assuming b = a gives eq(a, b) = true, contradiction.
    hyp_f = K.assume(logic, Eqn(eq_ab, FALSE))
    b_is_a = K.assume(logic, Eqn(b, a))
    eq_ab_aa = K.cong(logic, "eq", [K.refl(logic, a), b_is_a])
    aa_true = K.eq_true(K.refl(logic, a))
    contradiction = K.trans(K.sym(aa_true), K.trans(K.sym(eq_ab_aa), hyp_f))
    ba_false = K.eq_false(contradiction, b, a)
    case_f = K.trans(hyp_f, K.sym(ba_false))
    return K.bool_cases(eq_ab, case_t, case_f)


def injective_eq_thm(logic: K.LogicEnv, left: Fun, right: Fun, index: int) -> K.Theorem:
    """``|- eq(C(..a..), C(..b..)) = eq(a, b)`` (arguments equal except at
    ``index``), by case analysis on ``eq(a, b)``."""

    a, b = left.args[index], right.args[index]
    whole = Fun("eq", (left, right))
    part = Fun("eq", (a, b))
    # eq(a, b) = true: then C(..a..) = C(..b..).
    part_true = K.assume(logic, Eqn(part, TRUE))
    ab = K.eq_elim(part_true)
    args = [ab if i == index else K.refl(logic, arg) for i, arg in enumerate(left.args)]
    whole_true = K.eq_true(K.cong(logic, left.symbol, args))
    case_t = K.trans(whole_true, K.sym(part_true))
    # eq(a, b) = false: C(..a..) = C(..b..) would give a = b, contradiction.
    part_false = K.assume(logic, Eqn(part, FALSE))
    from_whole = K.eq_true(K.injective(K.assume(logic, Eqn(left, right)), index))
    absurd = K.trans(K.sym(from_whole), part_false)
    whole_false = K.eq_false(absurd, left, right)
    case_f = K.trans(whole_false, K.sym(part_false))
    return K.bool_cases(part, case_t, case_f)


def _bool_vars(logic: K.LogicEnv, eqn: Eqn) -> list[Var]:
    try:
        typing = K._typecheck(logic, Sequent.of(eqn))
    except ValueError:
        return []
    out = []
    for var in sorted(eqn.vars(), key=lambda v: v.name):
        if typing.resolve(typing.env[var]) == TypeConst("Bool"):
            out.append(var)
    return out


def derive_equation(
    logic: K.LogicEnv,
    eqn: Eqn,
    lemmas: Sequence[K.Theorem],
    facts: Sequence[Eqn] = (),
    split_depth: int = 3,
) -> Optional[K.Theorem]:
    """Try to prove ``facts |- eqn`` by rewriting with ``lemmas`` and case
    analysis on Boolean variables. Used to justify simple builtin rules."""

    def attempt(current_facts: Sequence[Eqn], depth: int) -> Optional[K.Theorem]:
        rewriter = Rewriter(logic, lemmas=lemmas, fuel=2000)
        for fact in current_facts:
            rewriter.add_fact(K.assume(logic, fact))
        try:
            proof = rewriter.prove_eqn(eqn)
        except (RewriteError, ValueError, RecursionError):
            proof = None
        if proof is not None or depth <= 0:
            return proof
        fixed = {f.lhs for f in current_facts}
        for var in _bool_vars(logic, eqn):
            if var in fixed:
                continue
            on_true = attempt([*current_facts, Eqn(var, TRUE)], depth - 1)
            if on_true is None:
                return None
            on_false = attempt([*current_facts, Eqn(var, FALSE)], depth - 1)
            if on_false is None:
                return None
            try:
                return K.bool_cases(var, on_true, on_false)
            except ValueError:
                return None
        return None

    return attempt(list(facts), split_depth)


# ---------------------------------------------------------------------------
# Propositional lemmas
# ---------------------------------------------------------------------------

_PROP_CACHE: "Dict[int, Dict[Tuple[Tuple[Eqn, ...], Eqn], K.Theorem]]" = {}


def prop_lemma(logic: K.LogicEnv, premises: Sequence[Eqn], concl: Eqn) -> K.Theorem:
    """``premises |- concl`` for equations over Boolean variables and the
    builtin connectives, by case analysis on every variable (all variables
    must be Bool-typed). Cached per logic. Raises ``ValueError`` if it does
    not hold."""

    key = (tuple(premises), concl)
    cache = _PROP_CACHE.setdefault(id(logic), {})
    found = cache.get(key)
    if found is not None and found.env is logic:
        return found
    variables = sorted(
        {v for e in (*premises, concl) for v in e.vars()}, key=lambda v: v.name
    )
    lemmas = [
        thm for symbol in logic.definitions for thm in logic.definition_theorems(symbol)
    ]

    def leaf(facts: Sequence[Eqn]) -> K.Theorem:
        rewriter = Rewriter(logic, lemmas=lemmas, fuel=2000)
        for fact in facts:
            rewriter.add_fact(K.assume(logic, fact))
        for premise in premises:
            left = rewriter.normalize(premise.lhs)
            right = rewriter.normalize(premise.rhs)
            if left.rhs != right.rhs:
                # This case contradicts a premise: anything follows.
                absurd = K.trans(K.sym(left), K.trans(K.assume(logic, premise), right))
                return K.explode(absurd, concl)
        proof = rewriter.prove_eqn(concl)
        if proof is None:
            raise ValueError(f"prop_lemma: {concl} does not follow from {list(premises)}")
        return proof

    def split(index: int, facts: list[Eqn]) -> K.Theorem:
        if index == len(variables):
            return leaf(facts)
        var = variables[index]
        on_true = split(index + 1, facts + [Eqn(var, TRUE)])
        on_false = split(index + 1, facts + [Eqn(var, FALSE)])
        return K.bool_cases(var, on_true, on_false)

    thm = split(0, [])
    cache[key] = thm
    return thm
