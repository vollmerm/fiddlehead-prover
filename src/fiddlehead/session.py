"""Interactive proof sessions (tactics) producing kernel theorems.

Each tactic replaces the current goal by subgoals and records how to build
the goal's theorem from theirs. When every goal is closed, :meth:`qed`
assembles the kernel :class:`~fiddlehead.logic.Theorem` (``theorem``).

A tactic that fails, or that leaves the goal unchanged, raises
:class:`TacticError` and leaves the session as it was. Tactics are also
values (see :mod:`fiddlehead.tactics`) that :meth:`ProofSession.run` applies,
with combinators such as ``then`` and ``try_`` for chaining them.
"""

from __future__ import annotations

import functools
from dataclasses import dataclass, field, replace
from typing import Any, Callable, Dict, Optional, Sequence, Tuple, TypeVar, Union

from .certify import HypProof
from .logic import kernel as K
from .logic.formula import Eqn, Hyp, _vars_in_order
from .rewrite import (
    Engine,
    InductionScheme,
    Rule,
    SortSignature,
    is_ground,
    term_vars,
)
from .proof import (
    Back,
    Clause,
    Combine,
    _select_induction_scheme,
    _contradiction,
    _format_clause as format_clause_text,
    _ih_rule,
    _subterms,
    case_analysis,
    check_clause_theorem,
    clause_vars,
    clause_solved,
    decompose_clause,
    ih_names,
    exact_step,
    induction_step,
    prove,
    render_failure,
    rename_case_variables,
    rewrite_step,
    simplify_clause_with_stages,
    simplify_clause_pf,
    solved_theorem,
    split_clause,
    split_combine,
    statement_theorem,
)
from .notation import Formatter, pretty, pretty_clause
from .rule_classes import RuleClass
from .select_induction import choose_induction_var
from .syntax import App, Fun, Term, Var, false, match, true
from .theory import (
    Lemma,
    RuleSource,
    get_theorem_environment,
)
from .trace import ProofNode, ProofTrace, _new_node
from .validation import _validate_clause_sorts


class TacticError(ValueError):
    """A tactic failed or made no progress; the session is unchanged."""

    def __init__(self, tactic: str, message: str) -> None:
        super().__init__(f"{tactic} failed: {message}")
        self.tactic = tactic


_F = TypeVar("_F", bound=Callable[..., Any])


def script_arg(value: Any, engine: Optional[Engine] = None) -> str:
    """Python source for a tactic argument, as it appears in a script:
    variables by name, terms and clauses as ``parse_term``/``parse`` calls
    on their text in ``engine``'s notation."""

    if isinstance(value, str):
        return repr(value)
    if isinstance(value, Var):
        return repr(value.name)
    if isinstance(value, Clause):
        text = pretty_clause(value, engine) if engine is not None else str(value)
        return f"parse({text!r}, engine)"
    if isinstance(value, Term):
        text = pretty(value, engine) if engine is not None else str(value)
        return f"parse_term({text!r}, engine)"
    if isinstance(value, list):
        return "[" + ", ".join(script_arg(v, engine) for v in value) + "]"
    if isinstance(value, tuple):
        inner = ", ".join(script_arg(v, engine) for v in value)
        return f"({inner},)" if len(value) == 1 else f"({inner})"
    if isinstance(value, dict):
        items = (f"{script_arg(k, engine)}: {script_arg(v, engine)}" for k, v in value.items())
        return "{" + ", ".join(items) + "}"
    return repr(value)


def format_call(
    method: str,
    args: Sequence[Any] = (),
    kwargs: Optional[Dict[str, Any]] = None,
    engine: Optional[Engine] = None,
) -> str:
    """``method(arg, ..., key=value)`` as script text (``None`` keyword
    arguments are left out)."""

    shown = [script_arg(a, engine) for a in args]
    shown += [f"{k}={script_arg(v, engine)}" for k, v in (kwargs or {}).items() if v is not None]
    return f"{method}({', '.join(shown)})"


def _tactic(name: str) -> Callable[[_F], _F]:
    """Mark a session method as a tactic: it needs an open goal, and errors
    it raises name the tactic. Called directly (not from :meth:`run`), it
    is one step: undone by :meth:`undo`, recorded in :meth:`script`, and on
    failure the session is left as it was."""

    def wrap(method: _F) -> _F:
        @functools.wraps(method)
        def run(self: "ProofSession", *args: Any, **kwargs: Any) -> Any:
            if not self._open:
                raise TacticError(name, "No goals left.")
            call = format_call(method.__name__, args, kwargs, self.engine)
            outer, self._active = self._active, name
            outer_call, self._call = self._call, call
            try:
                return self._transaction(lambda: method(self, *args, **kwargs), call)
            finally:
                self._active = outer
                self._call = outer_call

        return run  # type: ignore[return-value]

    return wrap


VarRef = Union[Var, str]
CaseNames = Union[Sequence[str], Dict[str, Sequence[str]]]


@dataclass
class _Node:
    """A goal in the session's proof tree."""

    clause: Clause
    children: list["_Node"] = field(default_factory=list)
    combine: Optional[Combine] = None
    theorem: Optional[K.Theorem] = None
    # The tactic that replaced or closed this goal, as script text.
    step: Optional[str] = None

    @property
    def is_open(self) -> bool:
        return self.theorem is None and self.combine is None


@dataclass
class _Checkpoint:
    """Session state to restore on undo or rollback."""

    open: list[_Node]
    node: Optional[_Node]
    children: list[_Node]
    combine: Optional[Combine]
    theorem: Optional[K.Theorem]
    step: Optional[str]


@dataclass
class _Step:
    """One undoable step: the checkpoints to restore, and its script text."""

    group: list[_Checkpoint]
    text: str


def _clause_vars(clause: Clause) -> set[Var]:
    from .rewrite import term_vars

    out = set(term_vars(clause.goal))
    for left, right in clause.assumptions + clause.disequalities:
        out |= term_vars(left) | term_vars(right)
    return out


class ProofSession:
    """Stateful, tactic-style wrapper around proof goals and traces."""

    def __init__(self, clause: Clause, engine: Engine):
        self.engine = engine
        _validate_clause_sorts(clause, engine, "clause")
        engine.bridge.sync(
            terms=[clause.goal, *(t for pair in clause.assumptions + clause.disequalities for t in pair)]
        )
        self._root = _Node(clause)
        self._open: list[_Node] = [self._root]
        self.theorem: Optional[K.Theorem] = None
        # Undo history: one step per tactic called directly (a compound
        # tactic run by ``run`` is a single step).
        self._history: list[_Step] = []
        self._group: Optional[list[_Checkpoint]] = None
        self._active: Optional[str] = None
        self._call: Optional[str] = None
        self.theory = get_theorem_environment(engine)
        self.trace = ProofTrace()
        self._trace_root = _new_node("session", clause, note="interactive")
        self.trace.roots.append(self._trace_root)
        self._ih_rules: Dict[str, Rule] = {}
        self._sync_ih_rules()

    def _format_clause(self, clause: Optional[Clause] = None) -> str:
        """Render a clause in a compact, REPL-friendly form."""

        current = self.current_goal() if clause is None else clause
        if current is None:
            return "<no goals>"

        fmt = self.formatter()
        lines: list[str] = [f"goal: {fmt.formula(current.goal)}"]
        if current.assumptions:
            lines.append("assumptions:")
            for index, (lhs, rhs) in enumerate(current.assumptions):
                lines.append(f"  {index}. {fmt.equation(lhs, rhs)}")
        else:
            lines.append("assumptions: <none>")
        if current.disequalities:
            lines.append("disequalities:")
            for index, (lhs, rhs) in enumerate(current.disequalities):
                lines.append(f"  {index}. {fmt.disequation(lhs, rhs)}")
        else:
            lines.append("disequalities: <none>")
        return "\n".join(lines)

    def formatter(self, unicode: bool = False) -> Formatter:
        """Formats terms in the engine's notation."""

        return Formatter(self.engine, unicode)

    def format_goal(self, clause: Optional[Clause] = None) -> str:
        """Public wrapper for rendering a goal or arbitrary clause."""

        return self._format_clause(clause)

    def format_rules(
        self,
        pattern: Optional[str] = None,
        rule_class: Optional[RuleClass] = None,
    ) -> str:
        """Render named rules in a readable list for REPL use."""

        named = self.theory.list_named_rule_entries(pattern, rule_class=rule_class)
        if not named:
            return "<no named rules>"
        lines: list[str] = []
        for name, entry in named.items():
            class_text = ",".join(str(spec) for spec in entry.rule_classes)
            label = entry.source.name.lower()
            if class_text:
                label = f"{label}|{class_text}"
            lines.append(f"- {name} [{label}]: {entry.rule.lhs} -> {entry.rule.rhs}")
        return "\n".join(lines)

    def format_ihs(self) -> str:
        """Render available induction hypotheses in a readable list."""

        if not self._ih_rules:
            return "<no induction hypotheses>"
        lines: list[str] = []
        for name, rule in self._ih_rules.items():
            lines.append(f"- {name}: {rule.lhs} -> {rule.rhs}")
        return "\n".join(lines)

    def _available_named_rules(self) -> str:
        names = list(self.theory.list_named_rules().keys())
        if not names:
            return "<none>"
        preview = ", ".join(names[:8])
        if len(names) > 8:
            preview += ", ..."
        return preview

    def _available_ihs(self) -> str:
        if not self._ih_rules:
            return "<none>"
        names = list(self._ih_rules.keys())
        preview = ", ".join(names[:8])
        if len(names) > 8:
            preview += ", ..."
        return preview

    def _tactic_error(self, tactic: str, error: Exception) -> TacticError:
        """Attach the active goal and useful rewrite context to an error."""

        if isinstance(error, TacticError):
            return error
        return TacticError(
            tactic,
            "\n".join(
                [
                    str(error),
                    self._format_clause(),
                    f"available IHs: {self._available_ihs()}",
                    f"rules that match the goal: {self._applicable_rules()}",
                ]
            ),
        )

    def _case_target(self, target: "VarRef | Term") -> Term:
        """``cases``' target: a variable (or its name), a term, or a term
        as text in the current goal's variables."""

        if isinstance(target, Var) or (isinstance(target, str) and target.isidentifier()):
            return self._var(target)
        if isinstance(target, str):
            from .parse import parse_term

            goal = self.current_goal()
            known = {v.name: v for v in clause_vars(goal)} if goal is not None else {}
            try:
                term = parse_term(target, self.engine, vars=known)
            except ValueError as exc:
                raise self._tactic_error("cases", exc) from exc
            unknown = sorted(v.name for v in term_vars(term) if known.get(v.name) != v)
            if unknown:
                names = ", ".join(sorted(known)) or "<none>"
                raise TacticError(
                    "cases", f"no variable {', '.join(unknown)} in the goal (variables: {names})"
                )
            return term
        return target

    def _var(self, ref: VarRef) -> Var:
        """A variable of the current goal, given as a ``Var`` or by name."""

        if isinstance(ref, Var):
            return ref
        goal = self.current_goal()
        found = [v for v in clause_vars(goal)] if goal is not None else []
        for var in found:
            if var.name == ref:
                return var
        names = ", ".join(sorted(v.name for v in found)) or "<none>"
        raise TacticError(self._active or "tactic", f"no variable {ref!r} in the goal (variables: {names})")

    def applicable_rules(self) -> Dict[str, Rule]:
        """Named rules and hypotheses whose left-hand side matches a subterm
        of the current goal."""

        goal = self.current_goal()
        if goal is None:
            return {}
        from .rewrite import match_rule

        candidates: Dict[str, Rule] = dict(self._ih_rules)
        candidates.update(
            {name: entry.rule for name, entry in self.theory.named_rules.items()}
        )
        subterms = _subterms(goal.goal)
        return {
            name: rule
            for name, rule in candidates.items()
            if any(match_rule(rule, sub) is not None for sub in subterms)
        }

    def _applicable_rules(self) -> str:
        names = list(self.applicable_rules())
        if not names:
            return "<none>"
        preview = ", ".join(names[:10])
        if len(names) > 10:
            preview += ", ..."
        return preview

    def _record(
        self,
        kind: str,
        clause: Clause,
        note: str = "",
        solved: Optional[bool] = None,
        children: Optional[list[ProofNode]] = None,
    ) -> None:
        node = _new_node(kind, clause, note=note)
        if children:
            node.children.extend(children)
        node.solved = solved
        self._trace_root.children.append(node)

    @property
    def goals(self) -> list[Clause]:
        """The open goals; the first is the current one."""

        return [node.clause for node in self._open]

    def current_goal(self) -> Optional[Clause]:
        """Return the active goal, or ``None`` when all goals are solved."""

        if not self._open:
            return None
        return self._open[0].clause

    def _checkpoint(self) -> None:
        node = self._open[0] if self._open else None
        point = _Checkpoint(
            list(self._open),
            node,
            list(node.children) if node else [],
            node.combine if node else None,
            node.theorem if node else None,
            node.step if node else None,
        )
        if self._group is not None:
            self._group.append(point)
        else:
            self._history.append(_Step([point], self._call or "?"))

    def _restore(self, group: list["_Checkpoint"]) -> None:
        for point in reversed(group):
            if point.node is not None:
                point.node.children = point.children
                point.node.combine = point.combine
                point.node.theorem = point.theorem
                point.node.step = point.step
            self._open = point.open
        self.theorem = None
        self._sync_ih_rules()

    def undo(self) -> None:
        """Undo the last tactic that changed the goals (a whole :meth:`run`
        counts as one)."""

        if not self._history:
            raise TacticError("undo", "Nothing to undo.")
        step = self._history.pop()
        self._restore(step.group)
        self._record("session-undo", self.current_goal() or Clause((), true, ()))

    def run(self, *tactics: Callable[["ProofSession"], None]) -> None:
        """Apply tactics (see :mod:`fiddlehead.tactics`) in order, as one
        step: if any fails, the session is left as it was, and :meth:`undo`
        reverts them together."""

        def apply_all() -> None:
            for tactic in tactics:
                tactic(self)

        if len(tactics) == 1 and getattr(tactics[0], "basic", False) and self._group is None:
            # One session method: it is its own step, recorded as that call.
            tactics[0](self)
            return
        self._transaction(apply_all, f"run({', '.join(str(t) for t in tactics)})")

    def _transaction(self, action: Callable[[], Any], text: str) -> Any:
        """Run ``action`` as one step (``text`` is its script line): undone
        together, and rolled back if it raises. Inside another step it
        becomes part of that one."""

        outer = self._group
        group: list[_Checkpoint] = []
        self._group = group
        self._checkpoint()  # restores the goal order a combinator may change
        try:
            result = action()
        except BaseException:
            self._group = outer
            self._restore(group)
            raise
        self._group = outer
        if outer is not None:
            outer.extend(group)
        elif len(group) > 1:  # something changed besides the goal order
            self._history.append(_Step(group, text))
        return result

    def script(self, name: str = "session") -> str:
        """The steps taken so far (and not undone), one per line, as Python
        that replays them on a fresh session called ``name``, e.g.
        ``session.induct('xs', names=['h', 't'])``. Compound steps use
        :mod:`fiddlehead.tactics` (``from fiddlehead.tactics import *``);
        term arguments use ``parse_term(..., engine)``."""

        return "\n".join(f"{name}.{step.text}" for step in self._history)

    def tree(self) -> Any:
        """The proof so far: each goal, the tactic applied to it, and
        whether it is proved (shown as HTML in a notebook)."""

        from .display import View, tree_html, tree_text

        return View(tree_html(self), tree_text(self))

    def widget(self) -> Any:
        """An interactive panel for this session (needs ``ipywidgets``):
        the goals, buttons for common tactics, undo, a box for typing
        tactics, the proof tree and the script so far."""

        from .widget import ProofWidget

        return ProofWidget(self)

    def _tree(self) -> list[Tuple[int, "_Node"]]:
        """The goals of the proof tree, depth first, with their depth."""

        rows: list[Tuple[int, _Node]] = []

        def walk(node: _Node, depth: int) -> None:
            rows.append((depth, node))
            for child in node.children:
                walk(child, depth + 1)

        walk(self._root, 0)
        return rows

    def _node_done(self, node: "_Node") -> bool:
        """Whether no goal below ``node`` (or ``node`` itself) is open."""

        if node.theorem is not None:
            return True
        if node.combine is None:
            return False
        return all(self._node_done(child) for child in node.children)

    def _is_open(self, node: "_Node") -> bool:
        return any(n is node for n in self._open)

    def _focus(self, node: "_Node") -> None:
        """Make the open goal ``node`` the current one."""

        self._open = [node] + [n for n in self._open if n is not node]
        self._sync_ih_rules()

    def _apply_here(self, tactic: Callable[["ProofSession"], None]) -> list["_Node"]:
        """Apply ``tactic`` to the current goal; the open goals it produced."""

        others = {id(n) for n in self._open[1:]}
        tactic(self)
        return [n for n in self._open if id(n) not in others]

    def _replace_current(self, new_goals: list[Clause], combine: Combine) -> None:
        """Replace the current goal by ``new_goals``; ``combine`` builds its
        theorem from theirs."""

        if len(new_goals) == 1 and new_goals[0] == self._open[0].clause:
            raise TacticError(self._active or "tactic", "the goal is unchanged")
        self._checkpoint()
        node = self._open[0]
        node.children = [_Node(goal) for goal in new_goals]
        node.combine = combine
        node.step = self._call
        self._open = node.children + self._open[1:]
        self._sync_ih_rules()

    def _step(self, new_goal: Clause, back: Back) -> None:
        self._replace_current([new_goal], lambda thms: back(thms[0]))

    def _close_current(self, theorem: K.Theorem) -> None:
        checked = check_clause_theorem(self._open[0].clause, theorem)
        self._checkpoint()
        node = self._open[0]
        node.theorem = checked
        node.step = self._call
        self._open = self._open[1:]
        self._sync_ih_rules()

    def _sync_ih_rules(self) -> None:
        """Extract and store IH rules from the current goal's assumptions."""
        if self._open:
            self._ih_rules = self._extract_ih_rules(self._open[0].clause)
        else:
            self._ih_rules = {}

    def _extract_ih_rules(self, clause: Clause) -> Dict[str, Rule]:
        """Collect the clause's hypotheses usable as rewrite rules.

        * ``IH.<i>``: induction hypotheses and applied lemmas (``clause.ihs``).
          These are schematic in their non-rigid variables.
        * ``H.<i>``: non-ground assumptions. Their variables are the clause's
          fixed unknowns, so they are rigid and only rewrite exact occurrences.
        """
        rules: Dict[str, Rule] = dict(zip(ih_names(clause), clause.ihs))
        for index, (lhs, rhs) in enumerate(clause.assumptions):
            if is_ground(lhs) and is_ground(rhs):
                continue
            rigid = term_vars(lhs) | term_vars(rhs)
            rules[f"H.{index}"] = Rule(
                lhs,
                rhs,
                skip_decrease_check=True,
                rigid=rigid,
                proof=HypProof(Hyp.plain(Eqn(lhs, rhs))),
            )
        return rules

    def assumptions(self) -> Tuple[Tuple[Term, Term], ...]:
        """Return assumptions of the current goal."""

        goal = self.current_goal()
        if goal is None:
            return ()
        return goal.assumptions

    @_tactic("keep_assumptions")
    def keep_assumptions(self, indices: list[int], keep_ihs: bool = True) -> None:
        """Retain only selected assumptions on the current goal.

        Dropping hypotheses is always sound (the remaining goal is stronger).
        Pass ``keep_ihs=False`` to also drop induction hypotheses and applied
        lemmas.
        """

        goal = self.goals[0]
        assumptions = list(goal.assumptions)
        chosen: list[Tuple[Term, Term]] = []
        for index in indices:
            if index < 0 or index >= len(assumptions):
                raise ValueError(f"Assumption index out of range: {index}")
            chosen.append(assumptions[index])
        next_goal = replace(
            goal,
            assumptions=tuple(chosen),
            ihs=goal.ihs if keep_ihs else (),
        )
        self._record(
            "session-keep-assumptions",
            goal,
            note=f"indices={indices}",
            children=[_new_node("goal", next_goal)],
        )
        # Fewer hypotheses: the subgoal's theorem proves the goal as is.
        self._step(next_goal, lambda thm: thm)

    @_tactic("simp")
    def simp(self) -> None:
        """Simplify the current goal and discharge it if it becomes solved."""

        original = self.goals[0]
        try:
            simplified, stage_data = simplify_clause_with_stages(
                original, self.engine
            )
            _, back = simplify_clause_pf(original, self.engine)
        except ValueError as exc:
            raise self._tactic_error("simp", exc) from exc
        stage_nodes = [
            _new_node(f"stage-{name}", clause) for name, clause in stage_data
        ]
        contradiction = None if clause_solved(simplified) else _contradiction(simplified, self.engine)
        if clause_solved(simplified) or contradiction is not None:
            self._record(
                "session-simp",
                original,
                note="discharged" if contradiction is None else "contradictory assumptions",
                solved=True,
                children=stage_nodes + [_new_node("goal", simplified)],
            )
            thm = solved_theorem(self.engine) if contradiction is None else contradiction()
            self._close_current(back(thm))
            return
        self._record(
            "session-simp",
            original,
            solved=False,
            children=stage_nodes + [_new_node("goal", simplified)],
        )
        self._step(simplified, back)

    @_tactic("split")
    def split(self) -> None:
        """Split the current goal into branch subgoals."""

        original = self.goals[0]
        try:
            branches = split_clause(original)
            combine: Optional[Combine] = None
            if len(branches) > 1:
                combine = split_combine(original, self.engine)
            else:
                decomposed = decompose_clause(original, self.engine)
                if decomposed is not None:
                    branches, combine = decomposed
        except ValueError as exc:
            raise self._tactic_error("split", exc) from exc
        if combine is None:
            raise TacticError("split", "the goal has no if-expression or connective to split.")
        kids = [
            _new_node("session-branch", branch, note=f"index={index}")
            for index, branch in enumerate(branches)
        ]
        self._record(
            "session-split", original, note=f"branches={len(branches)}", children=kids
        )
        self._replace_current(branches, combine)

    @_tactic("intro")
    def intro(self) -> None:
        """For a goal ``implies(a, b)``: assume ``a`` and prove ``b``."""

        original = self.goals[0]
        goal = original.goal
        if not (isinstance(goal, Fun) and goal.symbol == "implies"):
            raise self._tactic_error("intro", ValueError("The goal is not an implication."))
        decomposed = decompose_clause(original, self.engine)
        assert decomposed is not None
        branches, combine = decomposed
        self._record("session-intro", original, children=[_new_node("goal", branches[0])])
        self._replace_current(branches, combine)

    @_tactic("cases")
    def cases(self, target: "VarRef | Term", names: Optional[CaseNames] = None) -> None:
        """Case analysis on a variable (``Var`` or name) or a term, one goal
        per constructor.

        For a variable ``x`` each goal has ``x`` replaced by ``C(args)``
        everywhere, induction hypotheses included. For a term ``t`` each goal
        assumes ``C(args) = t``. ``names`` names the new variables: a list
        (across constructors, in order) or a mapping from constructor name to
        argument names, e.g. ``cases("n", names=["k"])``. A term can be
        given as text in the goal's variables: ``cases("x = y")`` splits on
        whether ``x = y`` holds.
        """

        original = self.goals[0]
        term = self._case_target(target)
        try:
            result = case_analysis(original, term, self.engine)
            if result is None:
                raise ValueError(f"{term} is not of a datatype.")
            branches, combine, constructors = result
            if names is not None:
                branches, combine = rename_case_variables(
                    original, branches, combine, constructors, names
                )
        except ValueError as exc:
            raise self._tactic_error("cases", exc) from exc
        kids = [_new_node("cases-branch", b, note=f"index={i}") for i, b in enumerate(branches)]
        self._record("session-cases", original, note=str(term), children=kids)
        self._replace_current(branches, combine)

    @_tactic("have")
    def have(self, name: str, statement: object) -> None:
        """Prove an intermediate fact first, then use it on the current goal.

        ``statement`` is a :class:`Clause` or clause text. Its variables that
        occur in the current goal mean the same values; the others are
        universally quantified. The fact is proved in the current context
        (new goal first) and then available as rule ``name``.
        """

        from .parse import parse_clause

        original = self.goals[0]
        fixed = _clause_vars(original)
        if isinstance(statement, str):
            statement = parse_clause(statement, self.engine, vars={v.name: v for v in fixed})
        if not isinstance(statement, Clause):
            raise ValueError("have() needs a Clause or clause text.")
        _validate_clause_sorts(statement, self.engine, f"have {name}")
        premises = [Eqn(l, r) for l, r in statement.assumptions] + [
            Eqn(App("eq", l, r), false) for l, r in statement.disequalities
        ]
        concl = Eqn(statement.goal, true)
        bound = _clause_vars(statement) - fixed
        hyp = Hyp.make(concl, premises, bound)
        order = [
            v
            for v in _vars_in_order([concl.lhs, concl.rhs] + [t for p in premises for t in p.terms()])
            if v in bound
        ]
        rule = replace(_ih_rule(hyp, 0), name=name)
        subgoal = Clause(
            original.assumptions + statement.assumptions,
            statement.goal,
            original.disequalities + statement.disequalities,
            original.ihs,
        )
        main = replace(original, ihs=original.ihs + (rule,))

        def combine(thms: Sequence[K.Theorem]) -> K.Theorem:
            fact, result = thms
            if hyp in result.hyps:
                result = K.cut(result, hyp, fact, order)
            return result

        self._record(
            "session-have",
            original,
            note=name,
            children=[_new_node("goal", subgoal), _new_node("goal", main)],
        )
        self._replace_current([subgoal, main], combine)

    @_tactic("apply")
    def apply(self, name: str) -> None:
        """Backward reasoning with lemma ``name`` (``H |- l = r``): match its
        conclusion with the goal ``eq(l', r')`` (either way round) and replace
        the goal by its hypotheses, instantiated."""

        original = self.goals[0]
        lemma = self.theory.lemmas.get(name)
        if lemma is None:
            raise self._tactic_error("apply", ValueError(f"Unknown lemma: {name}"))
        thm = lemma.theorem
        goal = original.goal
        targets: list[Tuple[Term, Term, bool]] = []
        if isinstance(goal, Fun) and goal.symbol == "eq":
            targets = [(goal.args[0], goal.args[1], False), (goal.args[1], goal.args[0], True)]
        found = None
        for left, right, flip in targets:
            subst = match(thm.lhs, left)
            if subst is not None:
                subst = match(thm.rhs, right, subst)
            if subst is not None:
                found = (subst, flip, True)
                break
        if found is None and thm.rhs == true:
            subst = match(thm.lhs, goal)
            if subst is not None:
                found = (subst, False, False)
        if found is None:
            raise self._tactic_error(
                "apply", ValueError(f"The conclusion of {name} ({thm.concl}) does not match the goal.")
            )
        subst, flip, wrap = found
        hyps = sorted(thm.hyps, key=str)
        if any(not h.is_plain for h in hyps):
            raise self._tactic_error("apply", ValueError(f"{name} has schematic hypotheses."))
        instances = [h.concl.subst(subst) for h in hyps]
        unbound = {v for h in hyps for v in h.concl.vars()} - set(subst)
        if unbound:
            names = ", ".join(sorted(v.name for v in unbound))
            raise self._tactic_error(
                "apply", ValueError(f"Cannot determine {names} from the goal.")
            )
        subgoals = [replace(original, goal=App("eq", e.lhs, e.rhs)) for e in instances]

        def combine(thms: Sequence[K.Theorem]) -> K.Theorem:
            result = K.inst(thm, subst)
            for instance, sub in zip(instances, thms):
                plain = Hyp.plain(instance)
                if plain in result.hyps:
                    result = K.cut(result, plain, K.eq_elim(sub))
            if flip:
                result = K.sym(result)
            return K.eq_true(result) if wrap else result

        self._record(
            "session-apply",
            original,
            note=name,
            children=[_new_node("goal", g) for g in subgoals],
        )
        if subgoals:
            self._replace_current(subgoals, combine)
        else:
            self._close_current(combine([]))

    def show(self, unicode: bool = False) -> str:
        """The current goal with numbered hypotheses, and how many remain."""

        if not self._open:
            return "No goals left."
        header = f"Goal 1 of {len(self._open)}:"
        text = format_clause_text(self._open[0].clause, self.formatter(unicode))
        return header + "\n" + "\n".join("  " + line for line in text.splitlines())

    @_tactic("induct")
    def induct(
        self,
        var: VarRef,
        scheme: Optional[InductionScheme] = None,
        scheme_name: Optional[str] = None,
        arbitrary: Sequence[VarRef] = (),
        names: Optional[CaseNames] = None,
    ) -> None:
        """Apply induction to the current goal for a chosen variable/scheme.

        ``var`` is a ``Var`` or the name of a variable of the goal.
        ``arbitrary`` lists variables to generalize in the induction
        hypothesis (all variables of the goal and its assumptions already
        are, except those of other induction hypotheses). ``names`` names
        the new variables, as for :meth:`cases`: ``induct("n", names=["k"])``
        gives the cases ``0`` and ``S(k)``.
        """

        original = self.goals[0]
        var = self._var(var)
        try:
            chosen = _select_induction_scheme(
                self.engine, var, scheme=scheme, scheme_name=scheme_name
            )
            branches, combine = self._induction(
                original, var, [self._var(v) for v in arbitrary], names
            )
        except ValueError as exc:
            raise self._tactic_error("induct", exc) from exc
        kids = [
            _new_node("induction-branch", branch, note=f"index={index}")
            for index, branch in enumerate(branches)
        ]
        self._record(
            "session-induct",
            original,
            note=f"var={var.name}, scheme={chosen.name}",
            children=kids,
        )
        self._replace_current(branches, combine)

    @_tactic("induct_call")
    def induct_call(self, call: "str | Term") -> None:
        """Induction along the recursive calls of a function.

        ``call`` is a call in the goal's variables, e.g. ``"merge(xs, ys)"``.
        There is one goal for each case of the function, with an induction
        hypothesis for each recursive call it makes there (see
        :mod:`fiddlehead.recursion`).
        """

        from .recursion import call_induction, scheme_for

        original = self.goals[0]
        term = self._case_target(call)
        try:
            if not isinstance(term, Fun):
                raise ValueError(f"{term} is not a call.")
            scheme = scheme_for(self.engine, term.symbol)
            branches, combine = call_induction(original, term.args, scheme, self.engine)
        except ValueError as exc:
            raise self._tactic_error("induct_call", exc) from exc
        kids = [_new_node("induction-branch", b, note=f"index={i}") for i, b in enumerate(branches)]
        self._record("session-induct-call", original, note=str(term), children=kids)
        self._replace_current(branches, combine)

    @_tactic("induct_many")
    def induct_many(
        self,
        vars: list[Var],
        schemes: Optional[list[Optional[InductionScheme]]] = None,
        scheme_names: Optional[list[Optional[str]]] = None,
    ) -> None:
        """Apply induction sequentially over multiple variables."""

        if not vars:
            raise ValueError("induct_many requires at least one variable.")
        if schemes is not None and len(schemes) != len(vars):
            raise ValueError("schemes length must match vars length.")
        if scheme_names is not None and len(scheme_names) != len(vars):
            raise ValueError("scheme_names length must match vars length.")

        original = self.goals[0]
        # Each level of induction is a node; ``levels`` holds the nodes whose
        # children are still to be expanded by the next variable.
        root = _Node(original)
        pending: list[_Node] = [root]
        plan: list[tuple[str, str]] = []
        try:
            for index, var in enumerate(vars):
                chosen = _select_induction_scheme(
                    self.engine,
                    var,
                    scheme=schemes[index] if schemes is not None else None,
                    scheme_name=scheme_names[index] if scheme_names is not None else None,
                )
                plan.append((var.name, chosen.name))
                next_pending: list[_Node] = []
                for node in pending:
                    branches, combine = self._induction(node.clause, var)
                    node.children = [_Node(b) for b in branches]
                    node.combine = combine
                    next_pending.extend(node.children)
                pending = next_pending
        except ValueError as exc:
            raise self._tactic_error("induct_many", exc) from exc

        kids = [
            _new_node("induction-branch", node.clause, note=f"index={index}")
            for index, node in enumerate(pending)
        ]
        note = ", ".join(f"{name}:{scheme_name}" for name, scheme_name in plan)
        self._record("session-induct-many", original, note=note, children=kids)
        self._checkpoint()
        current = self._open[0]
        current.children = root.children
        current.combine = root.combine
        self._open = pending + self._open[1:]
        self._sync_ih_rules()

    @_tactic("auto_induct")
    def auto_induct(self, names: Optional[CaseNames] = None) -> None:
        """Apply induction with automatic variable selection.

        The variable is chosen using heuristics (recursive call analysis,
        measure functions, type filtering). Raises ValueError if no
        suitable variable can be found.

        Raises:
            ValueError: If no suitable induction variable can be found.
        """
        original = self.goals[0]
        try:
            auto_var = choose_induction_var(original, self.engine)
            scheme = _select_induction_scheme(self.engine, auto_var)
            branches, combine = self._induction(original, auto_var, (), names)
        except ValueError as exc:
            raise self._tactic_error("auto_induct", exc) from exc
        kids = [
            _new_node("induction-branch", branch, note=f"index={index}")
            for index, branch in enumerate(branches)
        ]
        self._record(
            "session-auto-induct",
            original,
            note=f"auto-selected var={auto_var.name}, scheme={scheme.name}",
            children=kids,
        )
        self._replace_current(branches, combine)

    def _induction(
        self,
        clause: Clause,
        var: Var,
        arbitrary: Sequence[Var] = (),
        names: Optional[CaseNames] = None,
    ) -> Tuple[list[Clause], Combine]:
        result = induction_step(clause, var, self.engine, arbitrary)
        if result is None:
            raise ValueError(f"Induction on {var.name} does not apply to this goal.")
        branches, combine, plan = result
        if names is not None:
            branches, combine = rename_case_variables(
                clause, branches, combine, plan.constructor_terms, names
            )
        for index, branch in enumerate(branches):
            _validate_clause_sorts(branch, self.engine, f"induction branch[{index}]")
        return branches, combine

    @_tactic("rewrite_by_name")
    def rewrite_by_name(self, name: str) -> None:
        """Rewrite the current goal once using a named rule.

        Checks induction hypotheses first (e.g., 'IH.0'), then falls back
        to theory rules (definitions, lemmas, installed theories).

        Args:
            name: The name of the rule to apply (IH name or theory rule name).

        Raises:
            ValueError: If no goals remain or the named rule is not found.
        """

        if name in self._ih_rules:
            rule = self._ih_rules[name]
            original = self.goals[0]
            try:
                rewritten, back = rewrite_step(original, rule, self.engine, "root")
            except ValueError as exc:
                raise self._tactic_error(f"rewrite_by_name({name})", exc) from exc
            self._record(
                "session-rewrite-by-name",
                original,
                note=f"{name} (ih)",
                children=[_new_node("goal", rewritten)],
            )
            self._step(rewritten, back)
            return

        entry = self.theory.get_named_rule_info(name)
        if entry is None:
            raise ValueError(
                f"Unknown named rule: {name}\n"
                f"available IHs: {self._available_ihs()}\n"
                f"rules that match the goal: {self._applicable_rules()}"
            )

        rule, source = entry
        original = self.goals[0]
        user_rule = replace(rule, skip_decrease_check=True)
        try:
            rewritten, back = rewrite_step(original, user_rule, self.engine, "root")
        except ValueError as exc:
            raise self._tactic_error(f"rewrite_by_name({name})", exc) from exc
        self._record(
            "session-rewrite-by-name",
            original,
            note=f"{name} ({source.name.lower()})",
            children=[_new_node("goal", rewritten)],
        )
        self._step(rewritten, back)

    @_tactic("rewrite")
    def rewrite(self, rule: Rule) -> None:
        """Rewrite the current goal once using ``rule``.

        Note:
            The rule must originate from the theory (definitions, lemmas, or
            installed theories). Arbitrary user-provided rules are not allowed.
            Use rewrite_by_name() to apply named rules from the theory.
        """
        if not self.theory.is_theory_rule(rule):
            raise ValueError(
                "Cannot apply arbitrary rewrite. Use rewrite_by_name() "
                "with a rule from the theory (definitions, lemmas, or installed theories).\n"
                f"{self._format_clause()}"
            )
        original = self.goals[0]
        try:
            rewritten, back = rewrite_step(original, rule, self.engine, "root")
        except ValueError as exc:
            raise self._tactic_error("rewrite", exc) from exc
        self._record(
            "session-rewrite",
            original,
            note=f"{rule.lhs} -> {rule.rhs}",
            children=[_new_node("goal", rewritten)],
        )
        self._step(rewritten, back)

    @_tactic("rewrite_first")
    def rewrite_first(self, name: str) -> None:
        """Rewrite the current goal, drilling into subterms, applying at most once.

        Checks induction hypotheses first (e.g., 'IH.0'), then falls back
        to theory rules. Searches recursively into the arguments of function
        applications until the rule matches. Only applies the rewrite once,
        even if it could apply multiple times in different subtrees.

        Args:
            name: The name of the rule to apply (IH name or theory rule name).

        Raises:
            ValueError: If no goals remain or the rule doesn't match.
        """

        if name in self._ih_rules:
            rule = self._ih_rules[name]
            original = self.goals[0]
            try:
                rewritten, back = rewrite_step(original, rule, self.engine, "first")
            except ValueError as exc:
                raise self._tactic_error(f"rewrite_first({name})", exc) from exc
            self._record(
                "session-rewrite-first",
                original,
                note=f"{name} (ih)",
                children=[_new_node("goal", rewritten)],
            )
            self._step(rewritten, back)
            return

        entry = self.theory.get_named_rule_info(name)
        if entry is None:
            raise ValueError(
                f"Unknown named rule: {name}\n"
                f"available IHs: {self._available_ihs()}\n"
                f"rules that match the goal: {self._applicable_rules()}"
            )

        rule, source = entry
        original = self.goals[0]
        user_rule = replace(rule, skip_decrease_check=True)
        try:
            rewritten, back = rewrite_step(original, user_rule, self.engine, "first")
        except ValueError as exc:
            raise self._tactic_error(f"rewrite_first({name})", exc) from exc
        self._record(
            "session-rewrite-first",
            original,
            note=f"{name} ({source.name.lower()})",
            children=[_new_node("goal", rewritten)],
        )
        self._step(rewritten, back)

    @_tactic("rewrite_many")
    def rewrite_many(self, name: str) -> None:
        """Rewrite the current goal, applying the rule everywhere in subtrees.

        Checks induction hypotheses first (e.g., 'IH.0'), then falls back
        to theory rules. Recursively drills into all arguments of function
        applications and applies the rule at every matching position until
        no more matches exist.

        Args:
            name: The name of the rule to apply (IH name or theory rule name).

        Raises:
            ValueError: If no goals remain.
        """

        if name in self._ih_rules:
            rule = self._ih_rules[name]
            original = self.goals[0]
            try:
                rewritten, back = rewrite_step(original, rule, self.engine, "all")
            except ValueError as exc:
                raise self._tactic_error(f"rewrite_many({name})", exc) from exc
            self._record(
                "session-rewrite-many",
                original,
                note=f"{name} (ih)",
                children=[_new_node("goal", rewritten)],
            )
            self._step(rewritten, back)
            return

        entry = self.theory.get_named_rule_info(name)
        if entry is None:
            raise ValueError(
                f"Unknown named rule: {name}\n"
                f"available IHs: {self._available_ihs()}\n"
                f"rules that match the goal: {self._applicable_rules()}"
            )

        rule, source = entry
        original = self.goals[0]
        user_rule = replace(rule, skip_decrease_check=True)
        try:
            rewritten, back = rewrite_step(original, user_rule, self.engine, "all")
        except ValueError as exc:
            raise self._tactic_error(f"rewrite_many({name})", exc) from exc
        self._record(
            "session-rewrite-many",
            original,
            note=f"{name} ({source.name.lower()})",
            children=[_new_node("goal", rewritten)],
        )
        self._step(rewritten, back)

    def list_rules(
        self,
        pattern: Optional[str] = None,
        rule_class: Optional[RuleClass] = None,
    ) -> Dict[str, Rule]:
        """List named rules from the theory, optionally filtered by pattern.

        Args:
            pattern: Optional glob pattern to filter rule names (e.g., 'add*', '*comm*').
            rule_class: Optional rule class filter.

        Returns:
            Dictionary mapping rule names to their Rule objects.
        """
        named = self.theory.list_named_rule_entries(pattern, rule_class=rule_class)
        return {name: entry.rule for name, entry in named.items()}

    def list_ihs(self) -> Dict[str, Rule]:
        """List induction hypotheses available for the current goal.

        Returns empty dict for base cases or goals without IHs.

        Returns:
            Dictionary mapping IH names (e.g., 'IH.0', 'IH.1') to their Rule objects.
        """
        return dict(self._ih_rules)

    @_tactic("exact")
    def exact(self) -> None:
        """Discharge the current goal when it is directly solved."""

        original = self.goals[0]
        try:
            theorem = exact_step(original, self.engine)
        except ValueError as exc:
            raise self._tactic_error("exact", exc) from exc
        self._record(
            "session-exact",
            original,
            solved=True,
            children=[_new_node("goal", replace(original, goal=true))],
        )
        self._close_current(theorem)

    @_tactic("auto")
    def auto(self, **options: Any) -> None:
        """Prove the current goal with the automatic prover (the waterfall:
        simplification, case splits, and induction when the goal has a
        candidate variable). ``options`` are passed to
        :func:`~fiddlehead.proof.prove` (e.g. ``depth``, ``var``,
        ``induction_depth``). If it fails, the goal stays open and the error
        carries the failure report."""

        original = self.goals[0]
        result = prove(original, self.engine, **options)
        if not result or result.clause_theorem is None:
            raise TacticError("auto", "the goal was not proved.\n" + render_failure(result))
        self._record("session-auto", original, solved=True)
        self._close_current(result.clause_theorem)

    def register_lemma(self, lemma: Lemma) -> None:
        """Register a proved lemma in the session theorem environment."""

        self.theory.register_lemma(lemma)

    @_tactic("apply_lemma")
    def apply_lemma(self, name: str) -> None:
        """Add a proved lemma to the current goal as a schematic hypothesis.

        The lemma's variables are universally quantified, so it is added as a
        rule named ``lemma.<name>`` whose variables are all pattern variables
        (not as a plain assumption, whose variables would be rigid).
        """

        original = self.goals[0]
        lemma_rule = self.theory.lemma_rule(name, orientation="none")
        next_goal = replace(original, ihs=original.ihs + (lemma_rule,))
        self._record(
            "session-apply-lemma",
            original,
            note=name,
            children=[_new_node("goal", next_goal)],
        )
        # Lemma rules are theorems, not hypotheses: nothing to discharge.
        self._step(next_goal, lambda thm: thm)

    def register_definition(
        self,
        name: str,
        lhs: Term,
        rhs: Term,
        scope: str = "definitions",
    ) -> None:
        """Register a non-recursive definition rule in the theorem environment."""

        self.theory.register_definition(name, lhs, rhs, scope=scope)

    def register_recursive_definition(
        self,
        name: str,
        equations: Tuple[Tuple[Term, Term], ...],
        scope: str = "definitions",
        signature: Optional[SortSignature] = None,
        precedence: Optional[int] = None,
    ) -> None:
        """Register recursive definition equations in the theorem environment."""

        self.theory.register_recursive_definition(
            name,
            equations,
            scope=scope,
            signature=signature,
            precedence=precedence,
        )

    def register_lemma_rewrite(
        self,
        lemma_name: str,
        scope: str = "lemmas",
        orientation: str = "auto",
    ) -> None:
        """Register a lemma as an oriented rewrite rule."""

        self.theory.register_lemma_rewrite(
            lemma_name, scope=scope, orientation=orientation
        )

    def activate_scope(self, name: str) -> None:
        """Activate a theorem scope and sync engine rules."""

        self.theory.activate_scope(name)
        self._record(
            "session-activate-scope",
            self.current_goal() or Clause((), true, ()),
            note=name,
        )

    def deactivate_scope(self, name: str) -> None:
        """Deactivate a theorem scope and sync engine rules."""

        self.theory.deactivate_scope(name)
        self._record(
            "session-deactivate-scope",
            self.current_goal() or Clause((), true, ()),
            note=name,
        )

    def qed(self) -> bool:
        """Return whether all goals are discharged.

        On success the kernel theorem is available as ``theorem``
        (``H |- l = r`` for an ``eq(l, r)`` goal).
        """

        done = not self._open
        current = self.current_goal() or Clause((), true, ())
        self._record("session-qed", current, solved=done)
        if done and self.theorem is None:
            self.theorem = statement_theorem(self._build(self._root))
        return done

    def _build(self, node: _Node) -> K.Theorem:
        if node.theorem is not None:
            return node.theorem
        assert node.combine is not None
        thm = node.combine([self._build(child) for child in node.children])
        node.theorem = check_clause_theorem(node.clause, thm)
        return node.theorem

    def describe(self) -> str:
        """Return a human-friendly summary of the session state."""

        return (
            f"goals: {len(self.goals)}\n"
            f"{self._format_clause()}\n"
            f"available IHs: {self._available_ihs()}\n"
            f"named rules: {self._available_named_rules()}"
        )

    def __str__(self) -> str:
        return self.describe()

    def _repr_html_(self) -> str:
        from .display import session_html

        return session_html(self)
