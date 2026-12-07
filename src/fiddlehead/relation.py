"""Relations defined by inference rules, encoded as derivation trees.

A relation such as big-step evaluation is declared by its rules, each a
clause ``premises |- conclusion`` (premises and side conditions before
``|-``)::

    tb.relation("ceval", ["Com", STATE, STATE], [
        ("E_Skip", "ceval(skip, s, s)"),
        ("E_Assign", "ceval(assign(x, a), s, put(s, x, eval_a(a, s)))"),
        ("E_Seq", "ceval(c1, s, m), ceval(c2, m, t) |- ceval(c1; c2, s, t)"),
        ("E_IfTrue", "eval_b(b, s) = true, ceval(c1, s, t) |- ceval(if b then c1 else c2 end, s, t)"),
        ...
    ])

This declares, with ordinary kernel declarations only:

* a datatype of derivations (``CevalDeriv``) with one constructor per rule,
  holding the values of the rule's variables and a derivation for each
  premise;
* a checker ``ceval(d, c, s, t)``, defined by recursion on the derivation
  ``d``: true when ``d`` is a derivation of the judgment ``ceval(c, s, t)``.

So the hypothesis ``ceval(d, c, s, t) = true`` says the judgment holds:
induction on ``d`` is rule induction, and case analysis on ``d`` is
inversion. To show that a judgment holds, build a derivation with
:func:`derive`: rule by rule (``rule``), from a hypothesis
(``assumption``), or by search (``auto``).

Premises may use the relation itself or relations declared before it in
the same theory. In rules, write program syntax for commands but
``assign(x, a)`` for assignment: inside ``x := a`` names are program
variables. A relation's argument types must be monomorphic.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Dict, List, Mapping, Optional, Sequence, Tuple

from .syntax import Fun, Term, TypeConst, TypeTerm, TypeVar, Var, false, true
from .validation import SortSignature

if TYPE_CHECKING:
    from .proof import Clause
    from .rewrite import Engine
    from .theory import TheoryBuilder


@dataclass(frozen=True)
class RelationRule:
    """One inference rule: its variables (stored in its derivation node, in
    this order), premises (other judgments), side conditions, and the
    arguments of its conclusion."""

    name: str
    variables: Tuple[Var, ...]
    premises: Tuple[Tuple[str, Tuple[Term, ...]], ...]
    conditions: Tuple[Tuple[Term, Term], ...]
    disequalities: Tuple[Tuple[Term, Term], ...]
    conclusion: Tuple[Term, ...]


@dataclass(frozen=True)
class Relation:
    """A relation declared by inference rules (see the module docs)."""

    name: str
    arg_types: Tuple[TypeTerm, ...]
    derivation: str
    rules: Tuple[RelationRule, ...]

    def rule(self, name: str) -> RelationRule:
        for rule in self.rules:
            if rule.name == name:
                return rule
        known = ", ".join(r.name for r in self.rules)
        raise ValueError(f"{self.name} has no rule {name!r} (rules: {known})")


RuleSpec = Tuple[str, str]


def _type(value: object) -> TypeTerm:
    if isinstance(value, str):
        return TypeConst(value)
    if isinstance(value, TypeTerm):
        return value
    raise ValueError(f"Not a type: {value!r}")


def _judgment_signature(relation_types: Sequence[TypeTerm]) -> SortSignature:
    """The relation as written in rules: a Boolean function of its arguments
    (no derivation)."""

    return SortSignature(tuple(relation_types), TypeConst("Bool"))


class _Judgments:
    """Registers relations' judgment signatures (without the derivation)
    on an engine for the duration of a ``with`` block."""

    def __init__(self, engine: "Engine", relations: Mapping[str, Sequence[TypeTerm]]) -> None:
        self.engine = engine
        self.relations = relations
        self.saved: Dict[str, Optional[SortSignature]] = {}

    def __enter__(self) -> "_Judgments":
        for name, types in self.relations.items():
            self.saved[name] = self.engine.sort_signatures.get(name)
            self.engine.sort_signatures[name] = _judgment_signature(types)
        return self

    def __exit__(self, *exc: object) -> None:
        for name, old in self.saved.items():
            if old is None:
                self.engine.sort_signatures.pop(name, None)
            else:
                self.engine.sort_signatures[name] = old


def _vars_in_order(terms: Sequence[Term]) -> List[Var]:
    out: List[Var] = []

    def walk(term: Term) -> None:
        if isinstance(term, Var):
            if term not in out:
                out.append(term)
        elif isinstance(term, Fun):
            for arg in term.args:
                walk(arg)

    for term in terms:
        walk(term)
    return out


def _var_types(clause: "Clause", engine: "Engine") -> Dict[Var, TypeTerm]:
    """The full type of each variable of a rule (``Map(Nat, Nat)``, not
    just ``Map``)."""

    from .validation import _apply_type_subst, _infer_type_inner, _unify_types

    env: Dict[Var, TypeTerm] = {}
    subst: Dict[TypeVar, TypeTerm] = {}
    counter = [0]
    for left, right in clause.assumptions + clause.disequalities:
        lt = _infer_type_inner(left, engine, env, subst, counter)
        rt = _infer_type_inner(right, engine, env, subst, counter)
        _unify_types(lt, rt, subst, "rule hypothesis")
    _infer_type_inner(clause.goal, engine, env, subst, counter)
    return {var: _apply_type_subst(t, subst) for var, t in env.items()}


def _has_type_vars(term: TypeTerm) -> bool:
    if isinstance(term, TypeVar):
        return True
    return isinstance(term, TypeConst) and any(_has_type_vars(a) for a in term.args)


def parse_rules(
    name: str,
    arg_types: Sequence[TypeTerm],
    specs: Sequence[RuleSpec],
    engine: "Engine",
    known: Dict[str, "Relation"],
) -> Tuple[Tuple[RelationRule, ...], Dict[Var, TypeTerm]]:
    """The rules of relation ``name`` from their text, and the type of each
    rule variable."""

    from .theory import parse_statement

    judgments = {rel.name: rel.arg_types for rel in known.values()}
    judgments[name] = tuple(arg_types)
    rules: List[RelationRule] = []
    types: Dict[Var, TypeTerm] = {}
    with _Judgments(engine, judgments):
        for rule_name, text in specs:
            clause = parse_statement(text, engine)
            goal = clause.goal
            if not (isinstance(goal, Fun) and goal.symbol == name):
                raise ValueError(f"Rule {rule_name}: the conclusion must be a {name}(...) judgment: {text!r}")
            premises: List[Tuple[str, Tuple[Term, ...]]] = []
            conditions: List[Tuple[Term, Term]] = []
            for left, right in clause.assumptions:
                if isinstance(left, Fun) and left.symbol in judgments and right == true:
                    premises.append((left.symbol, left.args))
                else:
                    conditions.append((left, right))
            rule_types = _var_types(clause, engine)
            for var, var_type in rule_types.items():
                if _has_type_vars(var_type):
                    raise ValueError(
                        f"Rule {rule_name}: the type of {var.name} ({var_type}) is not determined; "
                        "relations must be monomorphic."
                    )
            types.update(rule_types)
            terms: List[Term] = list(goal.args)
            for _, args in premises:
                terms.extend(args)
            for left, right in conditions + list(clause.disequalities):
                terms.extend((left, right))
            rules.append(
                RelationRule(
                    rule_name,
                    tuple(_vars_in_order(terms)),
                    tuple(premises),
                    tuple(conditions),
                    tuple(clause.disequalities),
                    goal.args,
                )
            )
    return tuple(rules), types


def _conjunction(parts: Sequence[Term]) -> Term:
    if not parts:
        return true
    out = parts[-1]
    for part in reversed(parts[:-1]):
        out = Fun("and", (part, out))
    return out


def _fact(left: Term, right: Term) -> Term:
    """The Boolean term for the condition ``left = right``."""

    if right == true:
        return left
    if right == false:
        return Fun("not", (left,))
    return Fun("eq", (left, right))


def declare_relation(
    tb: "TheoryBuilder",
    name: str,
    arg_sorts: Sequence[object],
    specs: Sequence[RuleSpec],
    engine: "Engine",
    derivation: Optional[str] = None,
) -> Relation:
    """Add relation ``name`` (its derivation datatype and checker) to
    ``tb``; ``engine`` knows the signatures and notation the rules use."""

    arg_types = tuple(_type(s) for s in arg_sorts)
    derivation = derivation or name[:1].upper() + name[1:] + "Deriv"
    known = {rel.name: rel for rel in tb._relations}
    rules, types = parse_rules(name, arg_types, specs, engine, known)
    deriv_type = TypeConst(derivation)

    def deriv_of(relation: str) -> TypeTerm:
        return deriv_type if relation == name else TypeConst(known[relation].derivation)

    constructors = []
    for rule in rules:
        fields = [types[v] for v in rule.variables] + [deriv_of(r) for r, _ in rule.premises]
        constructors.append((rule.name, fields))
    tb.datatype(derivation, constructors)

    actuals = tuple(Var(f"{name}_arg{i}", None) for i in range(len(arg_types)))
    actuals = tuple(
        Var(v.name, t.name if isinstance(t, TypeConst) else None) for v, t in zip(actuals, arg_types)
    )
    equations = []
    for rule in rules:
        subs = tuple(Var(f"{name}_{rule.name}_d{i}", derivation if r == name else known[r].derivation)
                     for i, (r, _) in enumerate(rule.premises))
        node = Fun(rule.name, rule.variables + subs)
        parts: List[Term] = [Fun("eq", (a, c)) for a, c in zip(actuals, rule.conclusion)]
        parts += [_fact(left, right) for left, right in rule.conditions]
        parts += [Fun("not", (Fun("eq", (left, right)),)) for left, right in rule.disequalities]
        parts += [Fun(r, (sub,) + args) for sub, (r, args) in zip(subs, rule.premises)]
        equations.append((Fun(name, (node,) + actuals), _conjunction(parts), f"{name}-{rule.name}"))
    tb.define(name, ([deriv_type, *arg_types], "Bool"), equations)
    relation = Relation(name, arg_types, derivation, rules)
    tb._relations.append(relation)
    return relation


def relations_of(engine: "Engine") -> Dict[str, Relation]:
    """The relations installed in ``engine``, by name."""

    from .theory import get_theorem_environment

    return get_theorem_environment(engine).relations


def parse_judgment(text: str, engine: "Engine") -> "Clause":
    """A judgment such as ``"ceval(x := 1, empty, t)"`` (optionally with
    hypotheses, ``"hyps |- judgment"``), written without the derivation."""

    from .theory import parse_statement

    relations = relations_of(engine)
    with _Judgments(engine, {r.name: r.arg_types for r in relations.values()}):
        clause = parse_statement(text, engine)
    goal = clause.goal
    if not (isinstance(goal, Fun) and goal.symbol in relations):
        names = ", ".join(sorted(relations)) or "<none installed>"
        raise ValueError(f"{text!r} is not a judgment of a relation ({names}).")
    return clause


# ---------------------------------------------------------------------------
# Building derivations
# ---------------------------------------------------------------------------


class DerivationError(Exception):
    """A rule or step that does not apply; the session is unchanged."""


def _is_hole(term: Term) -> bool:
    return isinstance(term, Var) and term.name.startswith("?")


def _holes_in(term: Term) -> List[Var]:
    if _is_hole(term):
        assert isinstance(term, Var)
        return [term]
    if isinstance(term, Fun):
        return [h for arg in term.args for h in _holes_in(arg)]
    return []


@dataclass
class _State:
    """Where a derivation stands: every goal so far (relation, arguments),
    the open ones in order, how each closed goal was solved, values found
    for holes, and conditions waiting for holes to be filled."""

    goals: Dict[int, Tuple[str, Tuple[Term, ...]]]
    open: List[int]
    solution: Dict[int, Tuple[str, Tuple[Term, ...], Tuple[int, ...]]]
    holes: Dict[Var, Term]
    pending: List[Term]
    counter: int = 0

    def copy(self) -> "_State":
        return _State(
            dict(self.goals), list(self.open), dict(self.solution), dict(self.holes),
            list(self.pending), self.counter,
        )


_HYP = "@hypothesis"


class DerivationSession:
    """Build a derivation of a judgment, rule by rule (see :func:`derive`)."""

    def __init__(
        self,
        hyps: "Clause",
        relation: str,
        args: Tuple[Term, ...],
        engine: "Engine",
        variables: Dict[str, Var],
        find: Sequence[str] = (),
    ) -> None:
        self.engine = engine
        self.hyps = hyps
        self.relations = relations_of(engine)
        self.relation = relation
        self._vars = dict(variables)
        unknown = [name for name in find if name not in self._vars]
        if unknown:
            raise ValueError(f"No variable {', '.join(unknown)} in the judgment.")
        holes = {self._vars[n]: Var("?" + n, self._vars[n].sort) for n in find}
        self.args = tuple(_subst(a, holes) for a in args)
        self.found_holes = {n: holes[self._vars[n]] for n in find}
        self._state = _State({0: (relation, self.args)}, [0], {}, {}, [], 0)
        self._history: List[Tuple[str, _State]] = []
        self.derivation: Optional[Term] = None
        self.theorem: Optional[object] = None

    # -- terms -----------------------------------------------------------------

    def _walk(self, term: Term, st: _State) -> Term:
        if isinstance(term, Var):
            if term in st.holes:
                return self._walk(st.holes[term], st)
            return term
        assert isinstance(term, Fun)
        if not term.args:
            return term
        return Fun(term.symbol, tuple(self._walk(a, st) for a in term.args))

    def _final(self, term: Term, st: _State) -> Term:
        term = self._walk(term, st)
        return term if _holes_in(term) else self.engine.normalize(term)

    def _is_constructor(self, term: Term) -> bool:
        return isinstance(term, Fun) and term.symbol in self.engine.logic.constructors

    def _unify(self, left: Term, right: Term, st: _State) -> bool:
        """Make ``left`` and ``right`` equal by filling holes; an equation
        that holes cannot settle (``t = put(s, x, 1)``) becomes a
        condition. False when they clearly differ."""

        left, right = self._walk(left, st), self._walk(right, st)
        if left == right:
            return True
        for hole, value in ((left, right), (right, left)):
            if _is_hole(hole):
                assert isinstance(hole, Var)
                if hole in _holes_in(value):
                    return False
                # ``value`` is walked: bound holes in it are filled in.
                st.holes[hole] = value if _holes_in(value) else self.engine.normalize(value)
                return True
        if isinstance(left, Fun) and isinstance(right, Fun):
            if left.symbol == right.symbol and len(left.args) == len(right.args):
                trial = st.copy()
                if all(self._unify(a, b, trial) for a, b in zip(left.args, right.args)):
                    st.holes, st.pending = trial.holes, trial.pending
                    return True
                if left.symbol in self.engine.logic.constructors:
                    return False
            elif self._is_constructor(left) and self._is_constructor(right):
                return False
        st.pending.append(Fun("eq", (left, right)))
        return True

    # -- conditions --------------------------------------------------------------

    def _holds(self, formula: Term) -> bool:
        from .proof import Clause, prove

        if self.engine.normalize(formula) == true:
            return True
        clause = Clause(self.hyps.assumptions, formula, self.hyps.disequalities)
        return bool(prove(clause, self.engine, depth=6, diagnose=False))

    def _settle(self, st: _State, require: bool = False) -> None:
        """Check the conditions with no holes left (all, with ``require``)."""

        waiting = []
        for formula in st.pending:
            formula = self._walk(formula, st)
            if _holes_in(formula):
                if require:
                    raise DerivationError(
                        f"{self._show(formula)}: holes {', '.join(h.name for h in _holes_in(formula))} "
                        "are not filled"
                    )
                waiting.append(formula)
            elif not self._holds(formula):
                raise DerivationError(f"could not prove the condition {self._show(formula)}")
        st.pending = waiting

    # -- steps -------------------------------------------------------------------

    def _apply(self, st: _State, gid: int, rule: RelationRule, bindings: Dict[str, Term]) -> _State:
        st = st.copy()
        relation, args = st.goals[gid]
        subst: Dict[Var, Term] = {}
        for var in rule.variables:
            if var.name in bindings:
                subst[var] = bindings[var.name]
            else:
                st.counter += 1
                subst[var] = Var(f"?{var.name}_{st.counter}", var.sort)
        unknown = set(bindings) - {v.name for v in rule.variables}
        if unknown:
            names = ", ".join(v.name for v in rule.variables)
            raise DerivationError(f"{rule.name} has no variable {', '.join(sorted(unknown))} (variables: {names})")
        for actual, pattern in zip(args, rule.conclusion):
            if not self._unify(actual, _subst(pattern, subst), st):
                raise DerivationError(f"{rule.name} does not conclude {self._show_judgment(relation, args, st)}")
        for left, right in rule.conditions:
            st.pending.append(_subst(_fact(left, right), subst))
        for left, right in rule.disequalities:
            st.pending.append(Fun("not", (Fun("eq", (_subst(left, subst), _subst(right, subst))),)))
        children = []
        for premise, premise_args in rule.premises:
            st.counter += 1
            st.goals[st.counter] = (premise, tuple(_subst(a, subst) for a in premise_args))
            children.append(st.counter)
        values = tuple(subst[v] for v in rule.variables)
        st.solution[gid] = (rule.name, values, tuple(children))
        at = st.open.index(gid)
        st.open[at : at + 1] = children
        self._settle(st)
        return st

    def _assume(self, st: _State, gid: int) -> _State:
        relation, args = st.goals[gid]
        for left, right in self.hyps.assumptions:
            if not (isinstance(left, Fun) and left.symbol == relation and right == true):
                continue
            trial = st.copy()
            if not all(self._unify(a, b, trial) for a, b in zip(args, left.args[1:])):
                continue
            try:
                self._settle(trial)
            except DerivationError:
                continue
            trial.solution[gid] = (_HYP, (left.args[0],), ())
            trial.open.remove(gid)
            return trial
        raise DerivationError(f"no hypothesis derives {self._show_judgment(relation, args, st)}")

    def _step(self, label: str, new: _State) -> "DerivationSession":
        self._history.append((label, self._state))
        self._state = new
        return self

    def _goal_id(self) -> int:
        if not self._state.open:
            raise DerivationError("No goals left; call qed().")
        return self._state.open[0]

    def rule(self, name: str, **bindings: object) -> "DerivationSession":
        """Prove the first goal by inference rule ``name``: its premises
        become goals. Rule variables the conclusion does not fix become
        holes (``?m3``), filled in by later steps, or give them here
        (``rule("E_Seq", m="put(s, 1, 2)")``)."""

        gid = self._goal_id()
        relation = self.relations[self._state.goals[gid][0]]
        rule = relation.rule(name)
        sorts = {v.name: v.sort for v in rule.variables}
        terms: Dict[str, Term] = {}
        for var_name, value in bindings.items():
            if isinstance(value, str):
                from .parse import parse_term

                value = parse_term(value, self.engine, vars=self._vars, sort=sorts.get(var_name))
            assert isinstance(value, (Var, Fun))
            terms[var_name] = value
        return self._step(f"rule {name}", self._apply(self._state, gid, rule, terms))

    def assumption(self) -> "DerivationSession":
        """Prove the first goal by a derivation among the hypotheses."""

        return self._step("assumption", self._assume(self._state, self._goal_id()))

    def auto(self, depth: int = 60) -> "DerivationSession":
        """Prove all remaining goals by searching for rules (and hypotheses)
        that apply, trying each in order, at most ``depth`` rules deep."""

        found = self._search(self._state, {g: 0 for g in self._state.open}, depth)
        if found is None:
            raise DerivationError(f"no derivation found within depth {depth}")
        return self._step("auto", found)

    def _search(self, st: _State, depths: Dict[int, int], limit: int) -> Optional[_State]:
        if not st.open:
            try:
                st = st.copy()
                self._settle(st, require=True)
            except DerivationError:
                return None
            return st
        gid = st.open[0]
        if depths[gid] >= limit:
            return None
        try:
            result = self._continue(self._assume(st, gid), depths, gid, limit)
            if result is not None:
                return result
        except DerivationError:
            pass
        for rule in self.relations[st.goals[gid][0]].rules:
            try:
                new = self._apply(st, gid, rule, {})
            except DerivationError:
                continue
            result = self._continue(new, depths, gid, limit)
            if result is not None:
                return result
        return None

    def _continue(self, new: _State, depths: Dict[int, int], gid: int, limit: int) -> Optional[_State]:
        deeper = dict(depths)
        for child in new.solution[gid][2]:
            deeper[child] = depths[gid] + 1
        return self._search(new, deeper, limit)

    def undo(self) -> "DerivationSession":
        if not self._history:
            raise DerivationError("Nothing to undo.")
        self._state = self._history.pop()[1]
        self.derivation = self.theorem = None
        return self

    # -- results -----------------------------------------------------------------

    def qed(self) -> bool:
        """When no goals are left: build the derivation, and have the prover
        check the judgment for it (``theorem``)."""

        from .proof import Clause, prove

        st = self._state
        if st.open:
            return False
        self._settle(st, require=True)
        derivation = self._build(0, st)
        holes = _holes_in(derivation) + [h for a in self.args for h in _holes_in(self._walk(a, st))]
        if holes:
            raise DerivationError(
                f"The derivation is not complete: {', '.join(sorted({h.name for h in holes}))} not filled."
            )
        args = tuple(self._final(a, st) for a in self.args)
        goal = Fun(self.relation, (derivation,) + args)
        clause = Clause(self.hyps.assumptions, goal, self.hyps.disequalities, engine=self.engine)
        result = prove(clause, self.engine)
        if not result:
            raise DerivationError(f"The prover could not check the derivation: {result.reason}")
        self.derivation = derivation
        self.theorem = result.theorem
        return True

    def _build(self, gid: int, st: _State) -> Term:
        name, values, children = st.solution[gid]
        if name == _HYP:
            return values[0]
        return Fun(
            name,
            tuple(self._final(v, st) for v in values) + tuple(self._build(c, st) for c in children),
        )

    @property
    def found(self) -> Dict[str, Term]:
        """Values found for the ``find`` variables."""

        return {n: self._final(h, self._state) for n, h in self.found_holes.items()}

    @property
    def goals(self) -> List[str]:
        st = self._state
        return [self._show_judgment(*st.goals[g], st) for g in st.open]

    # -- display -----------------------------------------------------------------

    def _show(self, term: Term) -> str:
        from .notation import pretty

        try:
            with _Judgments(self.engine, {r.name: r.arg_types for r in self.relations.values()}):
                return pretty(term, self.engine)
        except Exception:  # noqa: BLE001 - fall back to the raw term
            return str(term)

    def _show_judgment(self, relation: str, args: Tuple[Term, ...], st: _State) -> str:
        from .notation import pretty

        shown = Fun(relation, tuple(self._final(a, st) for a in args))
        try:
            with _Judgments(self.engine, {r.name: r.arg_types for r in self.relations.values()}):
                return pretty(shown, self.engine)
        except Exception:  # noqa: BLE001
            return str(shown)

    def describe(self) -> str:
        from .notation import pretty, pretty_equation

        lines = [
            pretty(l, self.engine) if r == true else pretty_equation(l, r, self.engine)
            for l, r in self.hyps.assumptions
        ]
        if lines:
            lines.append("-" * 20)
        st = self._state
        if not st.open:
            lines.append("no goals left" + ("" if self.theorem is None else " (qed)"))
        for i, gid in enumerate(st.open):
            lines.append(f"goal {i + 1}: {self._show_judgment(*st.goals[gid], st)}")
        for formula in st.pending:
            lines.append(f"waiting: {self._show(self._walk(formula, st))}")
        return "\n".join(lines)

    def __repr__(self) -> str:
        return self.describe()

    def _repr_html_(self) -> str:
        from html import escape

        return f"<pre>{escape(self.describe())}</pre>"


def _subst(term: Term, subst: Mapping[Var, Term]) -> Term:
    from .syntax import apply_subst

    return apply_subst(term, dict(subst))


def derive(text: str, engine: "Engine", find: Sequence[str] = ()) -> DerivationSession:
    """A session for deriving a judgment, written without its derivation
    and with any hypotheses before ``|-``::

        derive("ceval(x := 1; y := x, empty, t)", engine, find=["t"]).auto()
        derive("ceval(d, c, s, t) = true |- ceval(skip; c, s, t)", engine)

    Variables named in ``find`` are unknowns that the derivation fills in
    (``session.found``). ``qed()`` builds the derivation and its theorem."""

    from .parse import parse_clause

    relations = relations_of(engine)
    if not relations:
        raise ValueError("No relations are installed.")
    hyp_text, sep, goal_text = text.rpartition("|-")
    with engine.var_context():
        hyps = parse_clause(f"{hyp_text} |- true" if sep else "true", engine)
        variables: Dict[str, Var] = {}
        for left, right in hyps.assumptions + hyps.disequalities:
            for v in _vars_in_order([left, right]):
                variables.setdefault(v.name, v)
        with _Judgments(engine, {r.name: r.arg_types for r in relations.values()}):
            goal = parse_clause(goal_text, engine, vars=variables).goal
        for v in _vars_in_order([goal]):
            variables.setdefault(v.name, v)
    if not (isinstance(goal, Fun) and goal.symbol in relations):
        names = ", ".join(sorted(relations))
        raise ValueError(f"{goal_text.strip()!r} is not a judgment of a relation ({names}).")
    return DerivationSession(hyps, goal.symbol, goal.args, engine, variables, find)


__all__ = [
    "DerivationError",
    "DerivationSession",
    "Relation",
    "RelationRule",
    "declare_relation",
    "derive",
    "parse_judgment",
    "parse_rules",
    "relations_of",
]
