"""Verification-condition generation for ``lang.imp`` programs.

:func:`verify` proves ``{pre} cmd {post}``: it computes weakest
preconditions backwards through ``cmd`` (loops need an invariant), proves
the verification conditions (entailments between assertions) with the
prover, and assembles the triple with the derived Hoare rules of
:mod:`fiddlehead.hoare`. The result is a :class:`~fiddlehead.hoare.Triple`
whose kernel theorem depends on no axioms.

Weakest preconditions::

    wp(skip, Q)           = Q
    wp(x := a, Q)         = subst_assn(Q, x, a)
    wp(c1; c2, Q)         = wp(c1, wp(c2, Q))
    wp(if b c1 c2, Q)     = (b ==> wp(c1, Q)) /\\ (~b ==> wp(c2, Q))
    wp(while b do c, Q)   = I            (the loop's invariant)

with verification conditions ``I /\\ b ==> wp(c, I)`` and ``I /\\ ~b ==> Q``
for each loop, and ``pre ==> wp(cmd, post)``.
"""

from __future__ import annotations


from typing import Any, Mapping, Optional

from .hoare import HoareError, Triple, hoare_logic
from .lang.assertions import aand, abool, aimp, anot
from .rewrite import Engine
from .syntax import Fun, Term


def verify(
    engine: Engine,
    pre: Term,
    cmd: Term,
    post: Term,
    invariants: Optional[Mapping[Term, Term]] = None,
    **options: Any,
) -> Triple:
    """Prove ``{pre} cmd {post}``. ``invariants`` maps each ``cwhile(b, c)``
    subterm of ``cmd`` to its loop invariant. ``options`` are passed to
    ``prove`` for the verification conditions. Raises
    :class:`~fiddlehead.hoare.HoareError` (with the failed condition's
    diagnostics) if a verification condition cannot be proved."""

    hl = hoare_logic(engine)
    loops = dict(invariants or {})

    def wp(command: Term, q: Term) -> Triple:
        if not isinstance(command, Fun):
            raise HoareError(f"Not a command: {command}")
        symbol, args = command.symbol, command.args
        if symbol == "skip":
            return hl.skip(q)
        if symbol == "assign":
            return hl.assign(q, args[0], args[1])
        if symbol == "seq":
            second = wp(args[1], q)
            first = wp(args[0], second.pre)
            return hl.seq(first, second)
        if symbol == "cif":
            cond, then_cmd, else_cmd = args
            then = wp(then_cmd, q)
            orelse = wp(else_cmd, q)
            p = aand(aimp(abool(cond), then.pre), aimp(anot(abool(cond)), orelse.pre))
            then = hl.consequence(then, pre=aand(p, abool(cond)), **options)
            orelse = hl.consequence(orelse, pre=aand(p, anot(abool(cond))), **options)
            return hl.if_(cond, p, then, orelse)
        if symbol == "cwhile":
            cond, body_cmd = args
            invariant = loops.get(command)
            if invariant is None:
                raise HoareError(f"No invariant given for the loop {command}.")
            body = wp(body_cmd, invariant)
            body = hl.consequence(body, pre=aand(invariant, abool(cond)), **options)
            loop = hl.while_(cond, body)
            return hl.consequence(loop, post=q, **options)
        raise HoareError(f"Unknown command {command}")

    triple = wp(cmd, post)
    return hl.consequence(triple, pre=pre, **options)


__all__ = ["verify"]
