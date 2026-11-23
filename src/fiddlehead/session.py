from __future__ import annotations

"""Interactive proof sessions (tactics) producing kernel theorems.

Each tactic replaces the current goal by subgoals and records how to build
the goal's theorem from theirs. When every goal is closed, :meth:`qed`
assembles the kernel :class:`~fiddlehead.logic.Theorem` (``theorem``).
"""

from dataclasses import dataclass, field, replace
from typing import Callable, Dict, Optional, Sequence, Tuple

from .certify import HypProof
from .logic import kernel as K
from .logic.formula import Eqn, Hyp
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
    check_clause_theorem,
    clause_solved,
    exact_step,
    induction_step,
    rewrite_step,
    simplify_clause_with_stages,
    simplify_clause_pf,
    solved_theorem,
    split_clause,
    split_combine,
    statement_theorem,
)
from .rule_classes import RuleClass
from .select_induction import choose_induction_var
from .syntax import Term, Var, true
from .theory import (
    Lemma,
    RuleSource,
    get_theorem_environment,
)
from .trace import ProofNode, ProofTrace, _new_node
from .validation import _validate_clause_sorts


@dataclass
class _Node:
    """A goal in the session's proof tree."""

    clause: Clause
    children: list["_Node"] = field(default_factory=list)
    combine: Optional[Combine] = None
    theorem: Optional[K.Theorem] = None

    @property
    def is_open(self) -> bool:
        return self.theorem is None and self.combine is None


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

        lines: list[str] = [f"goal: {current.goal}"]
        if current.assumptions:
            lines.append("assumptions:")
            for index, (lhs, rhs) in enumerate(current.assumptions):
                lines.append(f"  {index}. {lhs} = {rhs}")
        else:
            lines.append("assumptions: <none>")
        if current.disequalities:
            lines.append("disequalities:")
            for index, (lhs, rhs) in enumerate(current.disequalities):
                lines.append(f"  {index}. {lhs} != {rhs}")
        else:
            lines.append("disequalities: <none>")
        return "\n".join(lines)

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

    def _tactic_error(self, tactic: str, error: Exception) -> ValueError:
        """Attach the active goal and useful rewrite context to an error."""

        return ValueError(
            "\n".join(
                [
                    f"{tactic} failed: {error}",
                    self._format_clause(),
                    f"available IHs: {self._available_ihs()}",
                    f"named rules: {self._available_named_rules()}",
                ]
            )
        )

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

    def _replace_current(self, new_goals: list[Clause], combine: Combine) -> None:
        """Replace the current goal by ``new_goals``; ``combine`` builds its
        theorem from theirs."""

        node = self._open[0]
        node.children = [_Node(goal) for goal in new_goals]
        node.combine = combine
        self._open = node.children + self._open[1:]
        self._sync_ih_rules()

    def _step(self, new_goal: Clause, back: Back) -> None:
        self._replace_current([new_goal], lambda thms: back(thms[0]))

    def _close_current(self, theorem: K.Theorem) -> None:
        node = self._open[0]
        node.theorem = check_clause_theorem(node.clause, theorem)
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
        rules: Dict[str, Rule] = {}
        counter = 0
        for ih in clause.ihs:
            if ih.name is not None and ih.name.startswith("lemma."):
                rules[ih.name] = ih
                continue
            rules[f"IH.{counter}"] = ih
            counter += 1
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

    def keep_assumptions(self, indices: list[int], keep_ihs: bool = True) -> None:
        """Retain only selected assumptions on the current goal.

        Dropping hypotheses is always sound (the remaining goal is stronger).
        Pass ``keep_ihs=False`` to also drop induction hypotheses and applied
        lemmas.
        """

        goal = self.current_goal()
        if goal is None:
            raise ValueError("No goals left.")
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

    def simp(self) -> None:
        """Simplify the current goal and discharge it if it becomes solved."""

        if not self._open:
            raise ValueError("No goals left.")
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
        if clause_solved(simplified):
            self._record(
                "session-simp",
                original,
                note="discharged",
                solved=True,
                children=stage_nodes + [_new_node("goal", simplified)],
            )
            self._close_current(back(solved_theorem(self.engine)))
            return
        self._record(
            "session-simp",
            original,
            solved=False,
            children=stage_nodes + [_new_node("goal", simplified)],
        )
        self._step(simplified, back)

    def split(self) -> None:
        """Split the current goal into branch subgoals."""

        if not self._open:
            raise ValueError("No goals left.")
        original = self.goals[0]
        try:
            branches = split_clause(original)
        except ValueError as exc:
            raise self._tactic_error("split", exc) from exc
        kids = [
            _new_node("session-branch", branch, note=f"index={index}")
            for index, branch in enumerate(branches)
        ]
        self._record(
            "session-split", original, note=f"branches={len(branches)}", children=kids
        )
        if len(branches) == 1:
            return
        self._replace_current(branches, split_combine(original, self.engine))

    def induct(
        self,
        var: Var,
        scheme: Optional[InductionScheme] = None,
        scheme_name: Optional[str] = None,
    ) -> None:
        """Apply induction to the current goal for a chosen variable/scheme."""

        if not self._open:
            raise ValueError("No goals left.")
        original = self.goals[0]
        try:
            chosen = _select_induction_scheme(
                self.engine, var, scheme=scheme, scheme_name=scheme_name
            )
            branches, combine = self._induction(original, var)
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

    def induct_many(
        self,
        vars: list[Var],
        schemes: Optional[list[Optional[InductionScheme]]] = None,
        scheme_names: Optional[list[Optional[str]]] = None,
    ) -> None:
        """Apply induction sequentially over multiple variables."""

        if not self._open:
            raise ValueError("No goals left.")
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
        current = self._open[0]
        current.children = root.children
        current.combine = root.combine
        self._open = pending + self._open[1:]
        self._sync_ih_rules()

    def auto_induct(self) -> None:
        """Apply induction with automatic variable selection.

        The variable is chosen using heuristics (recursive call analysis,
        measure functions, type filtering). Raises ValueError if no
        suitable variable can be found.

        Raises:
            ValueError: If no suitable induction variable can be found.
        """
        if not self._open:
            raise ValueError("No goals left.")
        original = self.goals[0]
        try:
            auto_var = choose_induction_var(original, self.engine)
            scheme = _select_induction_scheme(self.engine, auto_var)
            branches, combine = self._induction(original, auto_var)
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

    def _induction(self, clause: Clause, var: Var) -> Tuple[list[Clause], Combine]:
        result = induction_step(clause, var, self.engine)
        if result is None:
            raise ValueError(f"Induction on {var.name} does not apply to this goal.")
        branches, combine, _ = result
        for index, branch in enumerate(branches):
            _validate_clause_sorts(branch, self.engine, f"induction branch[{index}]")
        return branches, combine

    def rewrite_by_name(self, name: str) -> None:
        """Rewrite the current goal once using a named rule.

        Checks induction hypotheses first (e.g., 'IH.0'), then falls back
        to theory rules (definitions, lemmas, installed theories).

        Args:
            name: The name of the rule to apply (IH name or theory rule name).

        Raises:
            ValueError: If no goals remain or the named rule is not found.
        """
        if not self._open:
            raise ValueError("No goals left.")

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
                f"named rules: {self._available_named_rules()}"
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

    def rewrite(self, rule: Rule) -> None:
        """Rewrite the current goal once using ``rule``.

        Note:
            The rule must originate from the theory (definitions, lemmas, or
            installed theories). Arbitrary user-provided rules are not allowed.
            Use rewrite_by_name() to apply named rules from the theory.
        """
        if not self._open:
            raise ValueError("No goals left.")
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
        if not self._open:
            raise ValueError("No goals left.")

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
                f"named rules: {self._available_named_rules()}"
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
        if not self._open:
            raise ValueError("No goals left.")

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
                f"named rules: {self._available_named_rules()}"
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

    def exact(self) -> None:
        """Discharge the current goal when it is directly solved."""

        if not self._open:
            raise ValueError("No goals left.")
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

    def register_lemma(self, lemma: Lemma) -> None:
        """Register a proved lemma in the session theorem environment."""

        self.theory.register_lemma(lemma)

    def apply_lemma(self, name: str) -> None:
        """Add a proved lemma to the current goal as a schematic hypothesis.

        The lemma's variables are universally quantified, so it is added as a
        rule named ``lemma.<name>`` whose variables are all pattern variables
        (not as a plain assumption, whose variables would be rigid).
        """

        if not self._open:
            raise ValueError("No goals left.")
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
