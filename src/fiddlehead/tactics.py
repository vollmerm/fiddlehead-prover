"""Tactics as values, and combinators for chaining them.

Each :class:`ProofSession` tactic method has a counterpart here that builds a
:class:`Tactic`; :meth:`ProofSession.run` applies tactics as one step (on
failure the session is unchanged, and ``undo`` reverts the whole run)::

    from fiddlehead.tactics import all_goals, auto, induct, simp, try_

    session.run(induct("n") >> auto())            # induct, then auto on every case
    session.run(induct("n"), all_goals(try_(simp())))

Combinators:

* ``t1 >> t2`` (:func:`then`): apply ``t1``, then ``t2`` to each goal it produced
* :func:`try_`: apply a tactic; if it fails or makes no progress, do nothing
* :func:`first`: the first tactic that succeeds
* :func:`repeat`: apply a tactic until it fails
* :func:`all_goals`: apply a tactic to every open goal

``str(tactic)`` gives its script text, e.g. ``induct('n') >> auto()``.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Optional

from .session import CaseNames, ProofSession, TacticError, VarRef, format_call
from .syntax import Term


@dataclass(frozen=True)
class Tactic:
    """A proof step: applied to a session, it acts on the current goal."""

    text: str
    apply: Callable[[ProofSession], None]
    # A basic tactic is one session method call: run on its own, it is
    # recorded in the session's script as that call.
    basic: bool = False

    def __call__(self, session: ProofSession) -> None:
        self.apply(session)

    def __rshift__(self, other: "Tactic") -> "Tactic":
        return then(self, other)

    def __str__(self) -> str:
        return self.text

    def __repr__(self) -> str:
        return f"Tactic({self.text})"


def _call(method: str, *args: Any, name: Optional[str] = None, **kwargs: Any) -> Tactic:
    """The tactic ``name(args)`` that calls session method ``method``."""

    return Tactic(
        format_call(name or method, args, kwargs),
        lambda session: getattr(session, method)(*args, **kwargs),
        basic=True,
    )


# -- basic tactics -----------------------------------------------------------


def simp() -> Tactic:
    """Simplify the goal (closes it if it becomes true)."""

    return _call("simp")


def split() -> Tactic:
    """Split an ``if`` or a connective into subgoals."""

    return _call("split")


def intro() -> Tactic:
    """For ``a ==> b``: assume ``a`` and prove ``b``."""

    return _call("intro")


def exact() -> Tactic:
    """Close a goal that is solved or follows from the assumptions."""

    return _call("exact")


def auto(**options: Any) -> Tactic:
    """Prove the goal with the automatic prover."""

    return _call("auto", **options)


def induct(var: VarRef, names: Optional[CaseNames] = None, **options: Any) -> Tactic:
    """Structural induction on ``var``."""

    return _call("induct", var, names=names, **options)


def induct_call(call: "str | Term") -> Tactic:
    """Induction along the recursive calls of e.g. ``"merge(xs, ys)"``."""

    return _call("induct_call", call)


def cases(target: "VarRef | Term", names: Optional[CaseNames] = None) -> Tactic:
    """Case analysis on a variable or term."""

    return _call("cases", target, names=names)


def rewrite(name: str) -> Tactic:
    """Rewrite once with a named rule or hypothesis (first match)."""

    return _call("rewrite_first", name, name="rewrite")


def apply(name: str) -> Tactic:
    """Backward reasoning with a lemma."""

    return _call("apply", name)


def have(name: str, statement: object) -> Tactic:
    """Prove an intermediate fact, then use it as rule ``name``."""

    return _call("have", name, statement)


# -- combinators ---------------------------------------------------------------


def then(first_tactic: Tactic, *rest: Tactic) -> Tactic:
    """Apply ``first_tactic``, then each of ``rest`` in turn to every goal
    the previous step produced (Coq's ``t1; t2``)."""

    def run(session: ProofSession) -> None:
        produced = session._apply_here(first_tactic)
        for tactic in rest:
            following = []
            for node in produced:
                if session._is_open(node):
                    session._focus(node)
                    following.extend(session._apply_here(tactic))
            produced = following

    return Tactic(" >> ".join(str(t) for t in (first_tactic, *rest)), run)


def try_(tactic: Tactic) -> Tactic:
    """Apply ``tactic``; if it fails or makes no progress, do nothing."""

    def run(session: ProofSession) -> None:
        try:
            session.run(tactic)
        except TacticError:
            pass

    return Tactic(f"try_({tactic})", run)


def first(*tactics: Tactic) -> Tactic:
    """Apply the first of ``tactics`` that succeeds."""

    def run(session: ProofSession) -> None:
        errors = []
        for tactic in tactics:
            try:
                session.run(tactic)
                return
            except TacticError as exc:
                errors.append(str(exc).splitlines()[0])
        raise TacticError("first", "no tactic applies:\n  " + "\n  ".join(errors))

    return Tactic(f"first({', '.join(str(t) for t in tactics)})", run)


def repeat(tactic: Tactic, limit: int = 100) -> Tactic:
    """Apply ``tactic`` to the goal and then to the goals it produces, until
    it fails (at most ``limit`` times)."""

    def run(session: ProofSession) -> None:
        pending = [session._open[0]] if session._open else []
        count = 0
        while pending and count < limit:
            node = pending.pop(0)
            if not session._is_open(node):
                continue
            session._focus(node)
            try:
                produced = session._apply_here(lambda s: s.run(tactic))
            except TacticError:
                continue
            count += 1
            pending = produced + pending

    return Tactic(f"repeat({tactic})", run)


def all_goals(tactic: Tactic) -> Tactic:
    """Apply ``tactic`` to every open goal."""

    def run(session: ProofSession) -> None:
        for node in list(session._open):
            if session._is_open(node):
                session._focus(node)
                session._apply_here(tactic)

    return Tactic(f"all_goals({tactic})", run)


__all__ = [
    "Tactic",
    "all_goals",
    "apply",
    "auto",
    "cases",
    "exact",
    "first",
    "have",
    "induct",
    "induct_call",
    "intro",
    "repeat",
    "rewrite",
    "simp",
    "split",
    "then",
    "try_",
]
