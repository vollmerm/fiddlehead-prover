"""Hoare logic for ``lang.imp`` as LCF-style derived rules.

A (partial-correctness) triple ``{P} c {Q}`` is the kernel theorem::

    halts(n, c, s) = true, holds(P, s) = true |- holds(Q, exec_s(n, c, s)) = true

for the fixed variables ``n`` (fuel) and ``s`` (state) of :data:`FUEL` and
:data:`STATE`: whenever ``c`` terminates from a state satisfying ``P``, the
final state satisfies ``Q``.

Each rule (skip, assign, seq, if, while) is proved *once* per engine as a
generic theorem over assertion/command variables, whose premises are
schematic hypotheses ``forall n s. halts(n, c, s) = true /\\ holds(P, s) =
true -> holds(Q, exec_s(n, c, s)) = true``. Applying a rule instantiates the
generic theorem and discharges those hypotheses with the premise triples by
the kernel's ``cut``. The consequence rule is ``inst`` and ``cut`` with
entailment theorems. So the rules are sound by construction: every
:class:`Triple` carries a kernel theorem, built only by kernel inferences.
"""

from __future__ import annotations


from dataclasses import dataclass, field, replace
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .certify import force
from .lang.assertions import aand, abool, anot, holds, subst_assn
from .lang.imp import assign, cif, cwhile, exec_s, halts, seq, skip
from .logic import kernel as K
from .logic.formula import Eqn, Hyp, Sequent
from .proof import Clause, ProofResult, _ih_rule, prove, render_failure
from .rewrite import Engine, engine_for
from .syntax import App, Fun, Term, V, Var, false, true
from .theory import get_theorem_environment

FUEL = V("hoare_n", "Nat")
STATE = V("hoare_s", "Map")


def triple_sequent(pre: Term, cmd: Term, post: Term) -> Sequent:
    """The sequent a triple ``{pre} cmd {post}`` stands for."""

    return Sequent.of(
        Eqn(holds(post, exec_s(FUEL, cmd, STATE)), true),
        [Eqn(halts(FUEL, cmd, STATE), true), Eqn(holds(pre, STATE), true)],
    )


@dataclass(frozen=True)
class Triple:
    """``{pre} cmd {post}``, carrying its kernel theorem.

    ``invariants`` records the invariant each loop of ``cmd`` was proved
    with, as ``(loop, invariant)`` pairs; it is only used for display.
    """

    pre: Term
    cmd: Term
    post: Term
    theorem: K.Theorem
    invariants: Tuple[Tuple[Term, Term], ...] = field(default=(), compare=False)

    def __post_init__(self) -> None:
        expected = triple_sequent(self.pre, self.cmd, self.post)
        if self.theorem.concl != expected.concl or not self.theorem.hyps <= expected.hyps:
            raise ValueError(f"{self.theorem} does not prove the triple {self}")

    def __str__(self) -> str:
        return show_triple(self, engine_for(self.theorem.env))

    def _repr_html_(self) -> str:
        from .display import triple_html

        return triple_html(self)


class HoareError(ValueError):
    """A rule was applied to triples that do not fit, or a verification
    condition could not be proved."""

    def __init__(self, message: str, result: Optional[ProofResult] = None) -> None:
        if result is not None:
            message = f"{message}\n\nProver report:\n{render_failure(result)}"
        super().__init__(message)
        self.result = result


# Pattern variables of the generic rule theorems.
_P, _Q, _R, _I = V("hl_P", "Assn"), V("hl_Q", "Assn"), V("hl_R", "Assn"), V("hl_I", "Assn")
_C, _C1, _C2 = V("hl_c", "Com"), V("hl_c1", "Com"), V("hl_c2", "Com")
_B = V("hl_b", "BExp")
_X, _A = V("hl_x", "Nat"), V("hl_a", "AExp")
_N, _S = V("hl_n", "Nat"), V("hl_s", "Map")


def _premise(pre: Term, cmd: Term, post: Term) -> Hyp:
    """The schematic hypothesis ``forall n s. {pre} cmd {post}``."""

    concl = Eqn(holds(post, exec_s(_N, cmd, _S)), true)
    premises = [Eqn(halts(_N, cmd, _S), true), Eqn(holds(pre, _S), true)]
    return Hyp.make(concl, premises, bound=(_N, _S))


class HoareLogic:
    """The Hoare rules for one engine (installs ``lang.assn`` if needed)."""

    def __init__(self, engine: Engine) -> None:
        from .lib import install_library

        install_library(engine, "lang.assn")
        self.engine = engine
        self._generic: Dict[str, K.Theorem] = {}

    # -- generic rule theorems -------------------------------------------------

    def _prove(
        self, name: str, assumptions: Sequence[tuple[Term, Term]], goal: Term, premises: Sequence[Hyp] = ()
    ) -> K.Theorem:
        found = self._generic.get(name)
        if found is not None:
            return found
        ihs = tuple(
            replace(_ih_rule(hyp, index), name=f"{name}.premise{index}")
            for index, hyp in enumerate(premises)
        )
        clause = Clause(tuple(assumptions), goal, (), ihs)
        result = prove(clause, self.engine, var=FUEL, induction_depth=1)
        if not result or result.theorem is None:
            raise HoareError(f"Could not prove the generic {name} rule.", result)
        self._generic[name] = result.theorem
        return result.theorem

    def _skip_thm(self) -> K.Theorem:
        return self._prove(
            "skip",
            [(halts(FUEL, skip, STATE), true), (holds(_P, STATE), true)],
            holds(_P, exec_s(FUEL, skip, STATE)),
        )

    def _assign_thm(self) -> K.Theorem:
        cmd = assign(_X, _A)
        return self._prove(
            "assign",
            [(halts(FUEL, cmd, STATE), true), (holds(subst_assn(_P, _X, _A), STATE), true)],
            holds(_P, exec_s(FUEL, cmd, STATE)),
        )

    def _seq_thm(self) -> K.Theorem:
        cmd = seq(_C1, _C2)
        return self._prove(
            "seq",
            [(halts(FUEL, cmd, STATE), true), (holds(_P, STATE), true)],
            holds(_R, exec_s(FUEL, cmd, STATE)),
            [_premise(_P, _C1, _Q), _premise(_Q, _C2, _R)],
        )

    def _if_thm(self) -> K.Theorem:
        cmd = cif(_B, _C1, _C2)
        return self._prove(
            "if",
            [(halts(FUEL, cmd, STATE), true), (holds(_P, STATE), true)],
            holds(_Q, exec_s(FUEL, cmd, STATE)),
            [
                _premise(aand(_P, abool(_B)), _C1, _Q),
                _premise(aand(_P, anot(abool(_B))), _C2, _Q),
            ],
        )

    def _while_thm(self) -> K.Theorem:
        found = self._generic.get("while")
        if found is not None:
            return found
        loop = cwhile(_B, _C)
        final = exec_s(FUEL, loop, STATE)
        # The invariant holds on exit...
        keeps = self._prove(
            "while-invariant",
            [(halts(FUEL, loop, STATE), true), (holds(_I, STATE), true)],
            holds(_I, final),
            [_premise(aand(_I, abool(_B)), _C, _I)],
        )
        # ...and the condition is false on exit.
        exits = self._prove(
            "while-exit",
            [(halts(FUEL, loop, STATE), true)],
            App("eq", App("eval_b", _B, final), false),
        )
        # holds(aand(I, anot(abool(b))), final) = and(holds(I, final), not(eval_b(b, final))).
        target = holds(aand(_I, anot(abool(_B))), final)
        base = self.engine.derive()
        unfolded, unfold_pf = base.normalize_pf(target)
        logic = self.engine.logic
        expected = App("and", holds(_I, final), App("not", App("eval_b", _B, final)))
        if unfolded != expected:
            raise HoareError(f"Unexpected unfolding of {target}: {unfolded}")
        pieces = K.cong(logic, "and", [keeps, K.cong(logic, "not", [exits])])
        closed, close_pf = base.normalize_pf(pieces.rhs)
        if closed != true:
            raise HoareError(f"Could not close the while rule: {closed}")
        thm = K.trans(force(unfold_pf), K.trans(pieces, force(close_pf)))
        self._generic["while"] = thm
        return thm

    def _apply(
        self, generic: K.Theorem, subst: Dict[Var, Term], premises: Sequence[tuple[Hyp, Triple]]
    ) -> K.Theorem:
        thm = K.inst(generic, subst)
        for hyp, triple in premises:
            hyp = hyp.subst_free(subst)
            if hyp in thm.hyps:
                binding = _binding_for(hyp)
                thm = K.cut(thm, hyp, triple.theorem, binding)
        return thm

    # -- rules ------------------------------------------------------------------

    def skip(self, post: Term) -> Triple:
        """``{Q} skip {Q}``"""

        return Triple(post, skip, post, K.inst(self._skip_thm(), {_P: post}))

    def assign(self, post: Term, var: Term, expr: Term) -> Triple:
        """``{Q[x := a]} x := a {Q}`` (the precondition is ``subst_assn(Q, x, a)``)."""

        thm = K.inst(self._assign_thm(), {_P: post, _X: var, _A: expr})
        return Triple(subst_assn(post, var, expr), assign(var, expr), post, thm)

    def seq(self, first: Triple, second: Triple) -> Triple:
        """``{P} c1 {Q}``, ``{Q} c2 {R}``  ==>  ``{P} c1; c2 {R}``"""

        if first.post != second.pre:
            raise HoareError(f"seq: {first.post} is not {second.pre}")
        subst = {_P: first.pre, _Q: first.post, _R: second.post, _C1: first.cmd, _C2: second.cmd}
        thm = self._apply(
            self._seq_thm(),
            subst,
            [(_premise(_P, _C1, _Q), first), (_premise(_Q, _C2, _R), second)],
        )
        return Triple(
            first.pre, seq(first.cmd, second.cmd), second.post, thm,
            first.invariants + second.invariants,
        )

    def if_(self, cond: Term, pre: Term, then: Triple, orelse: Triple) -> Triple:
        """``{P /\\ b} c1 {Q}``, ``{P /\\ ~b} c2 {Q}``  ==>  ``{P} if b c1 c2 {Q}``"""

        if then.pre != aand(pre, abool(cond)) or orelse.pre != aand(pre, anot(abool(cond))):
            raise HoareError("if: the branch preconditions must be P /\\ b and P /\\ ~b.")
        if then.post != orelse.post:
            raise HoareError("if: the branches must have the same postcondition.")
        subst = {_P: pre, _Q: then.post, _B: cond, _C1: then.cmd, _C2: orelse.cmd}
        thm = self._apply(
            self._if_thm(),
            subst,
            [
                (_premise(aand(_P, abool(_B)), _C1, _Q), then),
                (_premise(aand(_P, anot(abool(_B))), _C2, _Q), orelse),
            ],
        )
        return Triple(
            pre, cif(cond, then.cmd, orelse.cmd), then.post, thm,
            then.invariants + orelse.invariants,
        )

    def while_(self, cond: Term, body: Triple) -> Triple:
        """``{I /\\ b} c {I}``  ==>  ``{I} while b do c {I /\\ ~b}``"""

        invariant = body.post
        if body.pre != aand(invariant, abool(cond)):
            raise HoareError("while: the body's precondition must be I /\\ b.")
        subst = {_I: invariant, _B: cond, _C: body.cmd}
        thm = self._apply(
            self._while_thm(), subst, [(_premise(aand(_I, abool(_B)), _C, _I), body)]
        )
        loop = cwhile(cond, body.cmd)
        return Triple(
            invariant, loop, aand(invariant, anot(abool(cond))), thm,
            body.invariants + ((loop, invariant),),
        )

    def entails(self, stronger: Term, weaker: Term, **options: Any) -> K.Theorem:
        """``holds(stronger, s) = true |- holds(weaker, s) = true``, proved by
        the prover (a verification condition)."""

        clause = Clause(((holds(stronger, _S), true),), holds(weaker, _S))
        options.setdefault("induction_depth", 1)
        result = prove(clause, self.engine, **options)
        if not result or result.theorem is None:
            raise HoareError(self._vc_failure(stronger, weaker, result), result)
        return result.theorem

    # -- display ------------------------------------------------------------------

    def format(self, term: Term, sort: Optional[str] = None, unicode: bool = False) -> str:
        """``term`` in the engine's notation (``sort``: ``"Assn"``, ``"Com"``)."""

        from .notation import Formatter

        return Formatter(self.engine, unicode).term(term, sort)

    def show(self, triple: Triple, unicode: bool = False) -> str:
        """``{pre} cmd {post}`` in the engine's notation."""

        return show_triple(triple, self.engine, unicode)

    def decorated(self, triple: Triple, unicode: bool = False) -> str:
        """The triple as a decorated program, one statement per line, with
        each loop's invariant before it::

            {true}
            x := 0;
            {true}
            while x != a do
              x := x + 1
            end
            {x = a}
        """

        return "\n".join(line for _, line in decorated_lines(triple, self.engine, unicode))

    def _vc_failure(self, stronger: Term, weaker: Term, result: ProofResult) -> str:
        """The failed condition, with its substitutions carried out, and the
        counterexample's state as program-variable values."""

        left, right = self.engine.normalize(stronger), self.engine.normalize(weaker)
        lines = [
            "Could not prove the verification condition",
            f"  {self.format(left, 'Assn')}  ==>  {self.format(right, 'Assn')}",
        ]
        mentioned = _program_variables_in(left) | _program_variables_in(right)
        example = result.counterexample
        if example is not None:
            values = []
            for var, value in example.assignment:
                if var == _S:
                    values.extend(_state_values(value, self.engine, mentioned))
                else:
                    values.append(f"{var.name} = {self.format(value)}")
            if values:
                lines.append(f"It is false when {', '.join(values)}.")
        return "\n".join(lines)

    def consequence(
        self,
        triple: Triple,
        pre: Optional[Term] = None,
        post: Optional[Term] = None,
        **options: Any,
    ) -> Triple:
        """Strengthen the precondition / weaken the postcondition, proving
        ``pre ==> triple.pre`` and ``triple.post ==> post``."""

        thm = triple.theorem
        new_pre = triple.pre if pre is None else pre
        new_post = triple.post if post is None else post
        if new_pre != triple.pre:
            vc = K.inst(self.entails(new_pre, triple.pre, **options), {_S: STATE})
            hyp = Hyp.plain(Eqn(holds(triple.pre, STATE), true))
            if hyp in thm.hyps:
                thm = K.cut(thm, hyp, vc)
        if new_post != triple.post:
            final = exec_s(FUEL, triple.cmd, STATE)
            vc = K.inst(self.entails(triple.post, new_post, **options), {_S: final})
            hyp = Hyp.plain(Eqn(holds(triple.post, final), true))
            thm = K.cut(vc, hyp, thm) if hyp in vc.hyps else vc
        return Triple(new_pre, triple.cmd, new_post, thm, triple.invariants)


def show_triple(triple: Triple, engine: Optional[Engine] = None, unicode: bool = False) -> str:
    """``{pre} cmd {post}`` in the engine's notation (raw terms without one)."""

    from .notation import Formatter

    fmt = Formatter(engine, unicode)
    pre, post = fmt.term(triple.pre, "Assn"), fmt.term(triple.post, "Assn")
    return f"{{{pre}}} {fmt.term(triple.cmd, 'Com')} {{{post}}}"


def decorated_lines(
    triple: Triple, engine: Optional[Engine] = None, unicode: bool = False
) -> List[Tuple[str, str]]:
    """The triple as a decorated program: ``(kind, line)`` pairs, where
    ``kind`` is ``"pre"``, ``"post"``, ``"invariant"`` or ``"code"``. Each
    loop is preceded by its invariant (when the triple records it)."""

    from .notation import Formatter

    fmt = Formatter(engine, unicode)
    invariants = dict(triple.invariants)
    lines: List[Tuple[str, str]] = [("pre", f"{{{fmt.term(triple.pre, 'Assn')}}}")]

    def flatten(cmd: Term) -> List[Term]:
        if isinstance(cmd, Fun) and cmd.symbol == "seq" and len(cmd.args) == 2:
            return flatten(cmd.args[0]) + flatten(cmd.args[1])
        return [cmd]

    def layout(cmd: Term, indent: str, last: bool) -> None:
        parts = flatten(cmd)
        for index, part in enumerate(parts):
            end = "" if last and index == len(parts) - 1 else ";"
            block(part, indent, end)

    def block(cmd: Term, indent: str, end: str) -> None:
        if isinstance(cmd, Fun) and cmd.symbol == "cwhile" and len(cmd.args) == 2:
            invariant = invariants.get(cmd)
            if invariant is not None:
                lines.append(("invariant", f"{indent}{{{fmt.term(invariant, 'Assn')}}}"))
            lines.append(("code", f"{indent}while {fmt.term(cmd.args[0], 'BExp')} do"))
            layout(cmd.args[1], indent + "  ", True)
            lines.append(("code", f"{indent}end{end}"))
        elif isinstance(cmd, Fun) and cmd.symbol == "cif" and len(cmd.args) == 3:
            lines.append(("code", f"{indent}if {fmt.term(cmd.args[0], 'BExp')} then"))
            layout(cmd.args[1], indent + "  ", True)
            lines.append(("code", f"{indent}else"))
            layout(cmd.args[2], indent + "  ", True)
            lines.append(("code", f"{indent}end{end}"))
        else:
            lines.append(("code", f"{indent}{fmt.term(cmd, 'Com')}{end}"))

    layout(triple.cmd, "", True)
    lines.append(("post", f"{{{fmt.term(triple.post, 'Assn')}}}"))
    return lines


def _program_variables_in(term: Term) -> set[int]:
    """The numbers of the program variables (``avar(n)``) in ``term``."""

    from .notation import numeral_value

    if not isinstance(term, Fun):
        return set()
    if term.symbol == "avar" and len(term.args) == 1:
        number = numeral_value(term.args[0])
        return {number} if number is not None else set()
    out: set[int] = set()
    for arg in term.args:
        out |= _program_variables_in(arg)
    return out


def _state_values(state: Term, engine: Engine, mentioned: set[int]) -> list[str]:
    """The values of the ``mentioned`` program variables in a state such as
    ``put(put(empty, 0, 1), 1, 2)``, by name (unset variables are 0)."""

    from .notation import notation_table, numeral_value

    table = notation_table(engine)
    numbers: Dict[int, str] = {}
    while isinstance(state, Fun) and state.symbol == "put" and len(state.args) == 3:
        state, key, value = state.args
        number = numeral_value(key)
        if number is not None:
            shown = numeral_value(value)
            numbers.setdefault(number, str(shown) if shown is not None else str(value))
    out = []
    for number in sorted(mentioned):
        name = table.program_variable_name(number) or f"avar({number})"
        out.append(f"{name} = {numbers.get(number, '0')}")
    return out


def _binding_for(hyp: Hyp) -> tuple[Var, ...]:
    """FUEL/STATE in the order of the hypothesis' bound variables."""

    out = []
    for bound in hyp.bound:
        out.append(FUEL if bound.sort == "Nat" else STATE)
    return tuple(out)


def hoare_logic(engine: Engine) -> HoareLogic:
    """The (cached) :class:`HoareLogic` of ``engine``."""

    env = get_theorem_environment(engine)
    found = getattr(env, "_hoare", None)
    if found is None:
        found = HoareLogic(engine)
        env._hoare = found  # type: ignore[attr-defined]
    return found


__all__ = [
    "FUEL",
    "STATE",
    "HoareError",
    "HoareLogic",
    "Triple",
    "decorated_lines",
    "hoare_logic",
    "show_triple",
    "triple_sequent",
]
