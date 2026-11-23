from __future__ import annotations

"""Proof-producing rewriting on top of the kernel (untrusted).

:class:`Rewriter` normalizes terms with oriented equations and returns a
kernel :class:`Theorem` ``|- t = normal_form``. Nothing here is trusted:
every step is a kernel rule application, so bugs can only make rewriting
fail or loop, never prove something false.

Rule sources:

* **lemmas**: theorems ``H |- l = r`` used left to right. All variables are
  pattern variables; each hypothesis of the instance is a *condition*,
  discharged by normalizing both sides to the same term and ``cut``.
* **facts**: theorems whose variables are the goal's fixed unknowns (e.g.
  ``assume(x = 0)``). They only rewrite exact occurrences and keep their
  hypotheses.
* **schematic hypotheses** (induction hypotheses): used with ``use_hyp``;
  their bound variables are pattern variables, their premises are
  conditions.
"""

from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, Optional, Sequence, Tuple

from ..syntax import Fun, Term, Var, apply_subst, match
from . import kernel as K
from .formula import Eqn, Hyp, Sequent, term_vars


class RewriteError(RuntimeError):
    """Raised when rewriting runs out of fuel (probable non-termination)."""


@dataclass(frozen=True)
class _Rule:
    lhs: Term
    rigid: FrozenSet[Var]
    theorem: Optional[K.Theorem] = None
    hyp: Optional[Hyp] = None
    discharge: bool = False
    name: str = ""


class Rewriter:
    def __init__(
        self,
        env: K.LogicEnv,
        lemmas: Iterable[K.Theorem] = (),
        facts: Iterable[K.Theorem] = (),
        hyps: Iterable[Hyp] = (),
        fuel: int = 100_000,
        condition_depth: int = 4,
    ) -> None:
        self.env = env
        self.fuel = fuel
        self.condition_depth = condition_depth
        self._depth = 0
        self.rules: list[_Rule] = []
        for thm in lemmas:
            self.add_lemma(thm)
        for thm in facts:
            self.add_fact(thm)
        for hyp in hyps:
            self.add_hyp(hyp)
        self._memo: Dict[Term, K.Theorem] = {}

    # -- rule registration ------------------------------------------------

    def add_lemma(self, thm: K.Theorem, name: str = "") -> None:
        self.rules.append(_Rule(thm.lhs, frozenset(), theorem=thm, discharge=True, name=name))
        self._memo = {}

    def add_fact(self, thm: K.Theorem, name: str = "") -> None:
        rigid = thm.sequent.free_vars()
        self.rules.append(_Rule(thm.lhs, rigid, theorem=thm, name=name))
        self._memo = {}

    def add_hyp(self, hyp: Hyp, name: str = "") -> None:
        concl = hyp.concl
        rigid = hyp.free_vars()
        self.rules.append(_Rule(concl.lhs, rigid, hyp=hyp, name=name))
        self._memo = {}

    # -- rewriting --------------------------------------------------------

    def normalize(self, term: Term) -> K.Theorem:
        """Return ``|- term = nf`` (possibly with hypotheses)."""

        cached = self._memo.get(term)
        if cached is not None:
            return cached
        if isinstance(term, Var):
            current = K.refl(self.env, term)
            step = self._step(term)
            result = current if step is None else K.trans(step, self.normalize(step.rhs))
        else:
            assert isinstance(term, Fun)
            arg_thms = [self.normalize(arg) for arg in term.args]
            if all(t.lhs == t.rhs for t in arg_thms):
                current = K.refl(self.env, term)
            else:
                current = K.cong(self.env, term.symbol, arg_thms)
            step = self._step(current.rhs)
            if step is not None:
                rest = self.normalize(step.rhs)
                result = K.trans(current, K.trans(step, rest))
            else:
                result = current
        self._memo[term] = result
        return result

    def prove_eqn(self, eqn: Eqn) -> Optional[K.Theorem]:
        """Prove ``lhs = rhs`` by normalizing both sides, if they meet."""

        left = self.normalize(eqn.lhs)
        right = self.normalize(eqn.rhs)
        if left.rhs != right.rhs:
            return None
        return K.trans(left, K.sym(right))

    def _tick(self) -> None:
        self.fuel -= 1
        if self.fuel < 0:
            raise RewriteError("Rewriting ran out of fuel; a rule set probably loops.")

    def _step(self, term: Term) -> Optional[K.Theorem]:
        """One rewrite at the root of ``term`` (whose arguments are normal)."""

        builtin = self._builtin_step(term)
        if builtin is not None:
            return builtin
        for rule in self.rules:
            initial: Dict[Var, Term] = {v: v for v in rule.rigid}
            subst = match(rule.lhs, term, initial)
            if subst is None:
                continue
            subst = {v: t for v, t in subst.items() if v not in rule.rigid}
            thm = self._apply(rule, subst)
            if thm is not None and thm.lhs == term and thm.rhs != term:
                self._tick()
                return thm
        return None

    def _builtin_step(self, term: Term) -> Optional[K.Theorem]:
        if isinstance(term, Fun) and term.symbol == "eq" and len(term.args) == 2:
            left, right = term.args
            if left == right:
                self._tick()
                return K.eq_true(K.refl(self.env, left))
            if (
                isinstance(left, Fun)
                and isinstance(right, Fun)
                and left.symbol != right.symbol
                and left.symbol in self.env.constructors
                and self.env.constructors.get(right.symbol) is self.env.constructors[left.symbol]
            ):
                self._tick()
                contradiction = K.explode(
                    K.assume(self.env, Eqn(left, right)), Eqn(K.TRUE, K.FALSE)
                )
                return K.eq_false(contradiction, left, right)
        return None

    def _apply(self, rule: _Rule, subst: Dict[Var, Term]) -> Optional[K.Theorem]:
        if rule.theorem is not None:
            thm = K.inst(rule.theorem, subst) if subst else rule.theorem
            if not rule.discharge:
                return thm
            for hyp in sorted(thm.hyps, key=str):
                if not hyp.is_plain:
                    return None
                proof = self._prove_condition(hyp.concl)
                if proof is None:
                    return None
                thm = K.cut(thm, hyp, proof)
            return thm
        assert rule.hyp is not None
        hyp = rule.hyp
        # Bound variables not fixed by matching the lhs stay as themselves is
        # not allowed (they would escape); require the lhs to bind them all.
        if set(subst) != set(hyp.bound):
            missing = set(hyp.bound) - set(subst)
            if missing:
                return None
        premises, _ = hyp.instantiate(subst)
        proofs = []
        for premise in premises:
            proof = self._prove_condition(premise)
            if proof is None:
                return None
            proofs.append(proof)
        return K.use_hyp(self.env, hyp, {v: subst[v] for v in hyp.bound}, proofs)

    def _prove_condition(self, eqn: Eqn) -> Optional[K.Theorem]:
        if self._depth >= self.condition_depth:
            return None
        self._depth += 1
        saved = self._memo
        try:
            return self.prove_eqn(eqn)
        finally:
            self._depth -= 1
            self._memo = saved


def prove_by_rewriting(
    env: K.LogicEnv,
    eqn: Eqn,
    lemmas: Sequence[K.Theorem] = (),
    hyps: Sequence[Hyp] = (),
) -> Optional[K.Theorem]:
    """Prove ``hyps |- eqn`` by rewriting with ``lemmas`` and the hypotheses.

    Plain hypotheses are used as rigid facts; schematic ones as conditional
    rules. The resulting theorem's hypotheses are a subset of ``hyps``.
    """

    rewriter = Rewriter(env, lemmas=lemmas)
    for hyp in hyps:
        if hyp.is_plain:
            fact = K.assume(env, hyp)
            rewriter.add_fact(_oriented(fact))
        else:
            rewriter.add_hyp(hyp)
    return rewriter.prove_eqn(eqn)


def _oriented(fact: K.Theorem) -> K.Theorem:
    """Orient a context fact: eliminate a variable when possible, otherwise
    use the equation as stated (induction hypotheses are stated in the
    direction that makes progress)."""

    lhs, rhs = fact.lhs, fact.rhs
    if isinstance(lhs, Var) and lhs not in term_vars(rhs):
        return fact
    if isinstance(rhs, Var) and rhs not in term_vars(lhs):
        return K.sym(fact)
    return fact


def prove_by_induction(
    env: K.LogicEnv,
    target: Sequent,
    var: Var,
    lemmas: Sequence[K.Theorem] = (),
    arbitrary: Sequence[Var] = (),
) -> Optional[K.Theorem]:
    """Structural induction on ``var``, closing each case by rewriting."""

    plan = K.induction_obligations(env, target, var, arbitrary)
    cases = []
    for obligation in plan.obligations:
        proof = prove_by_rewriting(env, obligation.concl, lemmas, tuple(obligation.hyps))
        if proof is None:
            return None
        cases.append(proof)
    return K.induct(plan, env, cases)
