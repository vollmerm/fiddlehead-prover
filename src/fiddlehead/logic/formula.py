from __future__ import annotations

"""Formulas of the trusted logic: equations, hypotheses, and sequents.

The logic is many-sorted equational Horn logic with schematic hypotheses:

* An :class:`Eqn` ``l = r`` is the only atomic formula. Boolean facts are
  equations with ``true``/``false`` (``eq(x, y) = true``).
* A :class:`Hyp` is either a plain equation, or a *schematic* hypothesis
  ``forall vs. (p1 /\\ ... /\\ pn -> c)``. Schematic hypotheses arise as
  induction hypotheses that generalize variables, and as conditional
  assumptions.
* A :class:`Sequent` ``H1, ..., Hn |- l = r``. Its free variables are
  implicitly universally quantified over the whole sequent.

Bound variables of a schematic hypothesis are renamed canonically to names
starting with :data:`BOUND_PREFIX` (in order of first occurrence), so
alpha-equivalent hypotheses are structurally equal. Free variables may never
use that prefix; this rules out capture during substitution.
"""

from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, Iterator, Mapping, Tuple

from ..syntax import Fun, Term, Var, apply_subst

BOUND_PREFIX = "⋆"  # '⋆'


def term_vars(term: Term) -> FrozenSet[Var]:
    out: set[Var] = set()
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Var):
            out.add(current)
        elif isinstance(current, Fun):
            stack.extend(current.args)
    return frozenset(out)


def _vars_in_order(terms: Iterable[Term]) -> list[Var]:
    seen: Dict[Var, None] = {}

    def visit(term: Term) -> None:
        if isinstance(term, Var):
            seen.setdefault(term, None)
        elif isinstance(term, Fun):
            for arg in term.args:
                visit(arg)

    for term in terms:
        visit(term)
    return list(seen)


def is_bound_name(var: Var) -> bool:
    return var.name.startswith(BOUND_PREFIX)


@dataclass(frozen=True)
class Eqn:
    """The atomic formula ``lhs = rhs``."""

    lhs: Term
    rhs: Term

    def subst(self, subst: Mapping[Var, Term]) -> Eqn:
        if not subst:
            return self
        return Eqn(apply_subst(self.lhs, dict(subst)), apply_subst(self.rhs, dict(subst)))

    def vars(self) -> FrozenSet[Var]:
        return term_vars(self.lhs) | term_vars(self.rhs)

    def terms(self) -> Tuple[Term, Term]:
        return (self.lhs, self.rhs)

    def __str__(self) -> str:
        return f"{self.lhs} = {self.rhs}"


@dataclass(frozen=True)
class Hyp:
    """A hypothesis ``forall bound. premises -> concl`` (in canonical form).

    Construct with :meth:`make` (or :meth:`plain`), which canonicalizes the
    bound variables; the raw constructor is only for already-canonical data.
    """

    bound: Tuple[Var, ...]
    premises: Tuple[Eqn, ...]
    concl: Eqn

    @staticmethod
    def plain(eqn: Eqn) -> Hyp:
        return Hyp((), (), eqn)

    @staticmethod
    def make(
        concl: Eqn,
        premises: Iterable[Eqn] = (),
        bound: Iterable[Var] = (),
    ) -> Hyp:
        premises = tuple(premises)
        bound_set = set(bound)
        for var in bound_set:
            if is_bound_name(var):
                raise ValueError(f"Variable {var.name!r} uses the reserved bound prefix.")
        order = [
            v
            for v in _vars_in_order(
                [concl.lhs, concl.rhs] + [t for p in premises for t in p.terms()]
            )
            if v in bound_set
        ]
        fresh = [Var(f"{BOUND_PREFIX}{i}", v.sort) for i, v in enumerate(order)]
        renaming: Dict[Var, Term] = dict(zip(order, fresh))
        return Hyp(
            tuple(fresh),
            tuple(p.subst(renaming) for p in premises),
            concl.subst(renaming),
        )

    @property
    def is_plain(self) -> bool:
        return not self.bound and not self.premises

    def free_vars(self) -> FrozenSet[Var]:
        out = set(self.concl.vars())
        for premise in self.premises:
            out |= premise.vars()
        return frozenset(out - set(self.bound))

    def subst_free(self, subst: Mapping[Var, Term]) -> Hyp:
        restricted = {v: t for v, t in subst.items() if v not in self.bound}
        if not restricted:
            return self
        return Hyp(
            self.bound,
            tuple(p.subst(restricted) for p in self.premises),
            self.concl.subst(restricted),
        )

    def instantiate(self, subst: Mapping[Var, Term]) -> Tuple[Tuple[Eqn, ...], Eqn]:
        """Instantiate the bound variables; returns (premises, conclusion)."""

        return (
            tuple(p.subst(subst) for p in self.premises),
            self.concl.subst(subst),
        )

    def equations(self) -> Iterator[Eqn]:
        yield from self.premises
        yield self.concl

    def __str__(self) -> str:
        body = str(self.concl)
        if self.premises:
            body = " /\\ ".join(str(p) for p in self.premises) + " -> " + body
        if self.bound:
            body = "forall " + " ".join(v.name for v in self.bound) + ". " + body
        return body


@dataclass(frozen=True)
class Sequent:
    """``hyps |- concl`` with free variables universally quantified."""

    hyps: FrozenSet[Hyp]
    concl: Eqn

    @staticmethod
    def of(concl: Eqn, hyps: Iterable[Hyp | Eqn] = ()) -> Sequent:
        return Sequent(
            frozenset(h if isinstance(h, Hyp) else Hyp.plain(h) for h in hyps), concl
        )

    def free_vars(self) -> FrozenSet[Var]:
        out = set(self.concl.vars())
        for hyp in self.hyps:
            out |= hyp.free_vars()
        return frozenset(out)

    def subst(self, subst: Mapping[Var, Term]) -> Sequent:
        return Sequent(
            frozenset(h.subst_free(subst) for h in self.hyps), self.concl.subst(subst)
        )

    def __str__(self) -> str:
        if not self.hyps:
            return f"|- {self.concl}"
        hyps = ", ".join(sorted(str(h) for h in self.hyps))
        return f"{hyps} |- {self.concl}"
