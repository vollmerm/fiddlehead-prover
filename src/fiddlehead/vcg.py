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

Programs and assertions can be written as text::

    verify(engine, "{x = 0} while x <= 2 do x := x + 1 end {x = 3}",
           invariants=["x <= 3"])
"""

from __future__ import annotations

import re
from typing import Any, List, Mapping, Optional, Sequence, Tuple, Union

from .hoare import HoareError, Triple, hoare_logic
from .lang.assertions import aand, abool, aimp, anot
from .rewrite import Engine
from .syntax import Fun, Term

Text = Union[Term, str]
Invariants = Union[Mapping[Term, Text], Sequence[Text]]

_TRIPLE = re.compile(r"^\s*\{(?P<pre>[^{}]*)\}(?P<cmd>.*)\{(?P<post>[^{}]*)\}\s*$", re.DOTALL)


def parse_triple(text: str, engine: Engine) -> Tuple[Term, Term, Term]:
    """``"{P} c {Q}"`` as the terms ``(P, c, Q)``. Names assigned in ``c``
    are program variables (in ``P`` and ``Q`` too); other names are logical
    variables."""

    match = _TRIPLE.match(text)
    if match is None:
        raise HoareError(f"Expected a triple {{P}} c {{Q}}: {text}")
    cmd = _command(match.group("cmd"), engine)
    return _assertion(match.group("pre"), engine), cmd, _assertion(match.group("post"), engine)


def _command(text: Text, engine: Engine) -> Term:
    from .parse import parse_term

    return parse_term(text, engine, sort="Com") if isinstance(text, str) else text


def _assertion(text: Text, engine: Engine) -> Term:
    from .parse import parse_term

    return parse_term(text, engine, sort="Assn") if isinstance(text, str) else text


def _loops(cmd: Term) -> List[Term]:
    """The ``cwhile`` subterms of ``cmd``, outermost and leftmost first."""

    if not isinstance(cmd, Fun):
        return []
    found: List[Term] = [cmd] if cmd.symbol == "cwhile" else []
    for arg in cmd.args:
        found.extend(_loops(arg))
    return found


def verify(
    engine: Engine,
    pre: Text,
    cmd: Optional[Text] = None,
    post: Optional[Text] = None,
    invariants: Optional[Invariants] = None,
    **options: Any,
) -> Triple:
    """Prove ``{pre} cmd {post}``.

    The parts are terms or text; ``verify(engine, "{P} c {Q}")`` takes the
    whole triple as text. ``invariants`` gives each loop's invariant: a list
    in the order the loops appear in ``cmd``, or a mapping from each
    ``cwhile(b, c)`` subterm. ``options`` are passed to ``prove`` for the
    verification conditions. Raises :class:`~fiddlehead.hoare.HoareError`
    (with the failed condition's diagnostics) if a verification condition
    cannot be proved."""

    hl = hoare_logic(engine)
    if cmd is None and post is None:
        if not isinstance(pre, str):
            raise HoareError("verify needs a command and a postcondition, or a triple as text.")
        pre, cmd, post = parse_triple(pre, engine)
    if cmd is None or post is None:
        raise HoareError("verify needs a precondition, a command, and a postcondition.")
    cmd = _command(cmd, engine)  # first: it declares the program variables
    pre, post = _assertion(pre, engine), _assertion(post, engine)
    loops: dict[Term, Term] = {}
    if isinstance(invariants, Mapping):
        loops = {_command(k, engine): _assertion(v, engine) for k, v in invariants.items()}
    elif invariants is not None:
        found = _loops(cmd)
        if len(invariants) != len(found):
            raise HoareError(f"The program has {len(found)} loop(s) but {len(invariants)} invariant(s) were given.")
        loops = {loop: _assertion(inv, engine) for loop, inv in zip(found, invariants)}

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
                raise HoareError(f"No invariant given for the loop {hl.format(command, 'Com')}.")
            body = wp(body_cmd, invariant)
            body = hl.consequence(body, pre=aand(invariant, abool(cond)), **options)
            loop = hl.while_(cond, body)
            return hl.consequence(loop, post=q, **options)
        raise HoareError(f"Unknown command {command}")

    triple = wp(cmd, post)
    return hl.consequence(triple, pre=pre, **options)


__all__ = ["parse_triple", "verify"]
