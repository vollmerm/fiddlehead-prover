from __future__ import annotations

"""Recursion that is not structural, and induction along a function's calls.

The kernel accepts only structural recursion. A function such as ``merge``,
where a different argument shrinks in each call, can still be defined if a
*measure*, a natural number computed from the arguments, gets smaller in
every recursive call (under the tests that guard the call):

1. ``f_fuel(n, xs)`` is ``f`` with a bound ``n`` on the depth of recursion.
   It is structural in ``n``. Nothing is said about ``f_fuel(0, xs)``.
2. ``f(xs) = f_fuel(S(measure(xs)), xs)``.
3. Any fuel above the measure gives the same result, so the equations ``f``
   was written with hold. They are theorems, and proofs use only them.

:func:`call_induction` is the matching proof principle: to prove a goal for
``f(xs)``, prove it in each case of ``f``, assuming it for the arguments of
the recursive calls made there. It is ordinary induction on a bound for the
measure, and works for structural functions too.

Nothing here is trusted: every step is a kernel rule.
"""

import itertools
from dataclasses import dataclass, replace
from typing import Callable, Dict, Iterator, List, Optional, Sequence, Tuple

from .certify import Pf, TheoremProof, force
from .logic import kernel as K
from .logic.formula import Eqn, Hyp, _vars_in_order
from .proof import Clause, Combine, ProofResult, _ih_hyp, _ih_mentions, _ih_rule, case_analysis
from .proof import clause_vars, fresh_var, induction_step, prove, statement_theorem
from .proof import simplify_clause_pf, substitute_clause
from .rewrite import Engine, Rule, SortSignature, term_vars
from .syntax import Fun, S, Subst, Term, TypeConst, TypeTerm, Var, add, apply_subst, eq, false
from .syntax import fn, length, match, true, zero
from .testing import find_counterexample
from .theory import NamedRuleInfo, RuleSource, TheoremEnvironment, get_theorem_environment
from .rule_classes import rewrite_rule_class
from .trace import ProofTrace

leq = fn("leq")

#: Definitions in this scope are never used for rewriting.
_FUEL_SCOPE = "recursion:fuel"


class RecursionFailed(ValueError):
    """A recursive definition or an induction along calls is not possible."""


class NotDecreasing(RecursionFailed):
    """A measure could not be shown to decrease in a recursive call."""

    def __init__(self, call: "Call", goal: Clause, refuted: bool) -> None:
        super().__init__(f"the measure may not decrease in the call with arguments "
                         f"{', '.join(map(str, call.args))}")
        self.call, self.goal, self.refuted = call, goal, refuted


@dataclass(frozen=True)
class Call:
    """A recursive call, and the tests (``c = true`` or ``c = false``) that
    hold where it is made."""

    args: Tuple[Term, ...]
    conditions: Tuple[Eqn, ...]


@dataclass(frozen=True)
class Tests:
    """The tests that guard an equation's recursive calls: ``condition``,
    then those left once it is decided."""

    condition: Term
    if_true: Optional["Tests"]
    if_false: Optional["Tests"]


@dataclass(frozen=True)
class Case:
    """One equation's argument patterns and recursive calls, each with a
    theorem ``conditions |- S(measure(args)) <= measure(patterns)``.

    ``tests`` is set if the equation applies to one of its own recursive
    calls. It is then not used for rewriting until its tests are decided, so
    proofs have to consider each outcome."""

    patterns: Tuple[Term, ...]
    calls: Tuple[Call, ...]
    decreases: Tuple[K.Theorem, ...]
    tests: Optional["Tests"] = None


@dataclass(frozen=True)
class RecursionScheme:
    """How a function recurses: its cases, and a measure of ``params``."""

    symbol: str
    params: Tuple[Var, ...]
    measure: Term
    cases: Tuple[Case, ...]

    def measure_of(self, args: Sequence[Term]) -> Term:
        return apply_subst(self.measure, dict(zip(self.params, args)))


# ---------------------------------------------------------------------------
# Recursive calls
# ---------------------------------------------------------------------------


def _mentions(term: Term, symbol: str) -> bool:
    return isinstance(term, Fun) and (
        term.symbol == symbol or any(_mentions(a, symbol) for a in term.args)
    )


#: For each connective, which arguments are guarded by the first one, and
#: the value it has there.
_GUARDED: Dict[str, Tuple[Fun, ...]] = {
    "if": (true, false),
    "and": (true,),
    "or": (false,),
}


def recursive_calls(
    term: Term, symbol: str, conditions: Tuple[Eqn, ...] = ()
) -> Iterator[Call]:
    """The calls to ``symbol`` in ``term``, with the tests that guard them."""

    if not isinstance(term, Fun) or not _mentions(term, symbol):
        return
    if term.symbol == symbol:
        if any(_mentions(a, symbol) for a in term.args):
            raise RecursionFailed("a recursive call is an argument of another")
        yield Call(term.args, conditions)
        return
    if term.symbol in _GUARDED and not _mentions(term.args[0], symbol):
        for arg, value in zip(term.args[1:], _GUARDED[term.symbol]):
            yield from recursive_calls(arg, symbol, (*conditions, Eqn(term.args[0], value)))
        return
    for arg in term.args:
        yield from recursive_calls(arg, symbol, conditions)


def _rebuild_calls(
    logic: K.LogicEnv,
    term: Term,
    symbol: str,
    replace_call: Callable[[Call], K.Theorem],
    conditions: Tuple[Eqn, ...] = (),
) -> K.Theorem:
    """``replace_call`` proves ``A = B`` for each call (under its
    conditions); this proves ``term[A] = term[B]``."""

    if not isinstance(term, Fun) or not _mentions(term, symbol):
        return K.refl(logic, term)
    if term.symbol == symbol:
        return replace_call(Call(term.args, conditions))
    if term.symbol not in _GUARDED or _mentions(term.args[0], symbol):
        return K.cong(
            logic,
            term.symbol,
            [_rebuild_calls(logic, a, symbol, replace_call, conditions) for a in term.args],
        )
    test = term.args[0]
    parts = [
        _rebuild_calls(logic, a, symbol, replace_call, (*conditions, Eqn(test, value)))
        for a, value in zip(term.args[1:], _GUARDED[term.symbol])
    ]
    left = Fun(term.symbol, (test, *(p.lhs for p in parts)))
    right = Fun(term.symbol, (test, *(p.rhs for p in parts)))

    def branch(value: Fun) -> K.Theorem:
        unfolded = [_decide(logic, side, value) for side in (left, right)]
        if unfolded[0].rhs == unfolded[1].rhs:
            middle = K.refl(logic, unfolded[0].rhs)
        else:
            middle = next(
                p for p, v in zip(parts, _GUARDED[term.symbol])
                if v == value and (p.lhs, p.rhs) == (unfolded[0].rhs, unfolded[1].rhs)
            )
        return K.trans(K.trans(unfolded[0], middle), K.sym(unfolded[1]))

    return K.bool_cases(test, branch(true), branch(false))


def _decide(logic: K.LogicEnv, term: Fun, value: Fun) -> K.Theorem:
    """``c = value |- if(c, a, b) = a`` (or ``b``); same for and, or."""

    known = K.assume(logic, Eqn(term.args[0], value))
    rest = [K.refl(logic, a) for a in term.args[1:]]
    step = K.cong(logic, term.symbol, [known, *rest])
    return K.trans(step, _unfold(logic, step.rhs))


def _unfold(logic: K.LogicEnv, term: Term) -> K.Theorem:
    """``term = r`` by the defining equation that matches ``term``."""

    assert isinstance(term, Fun)
    for theorem in logic.definition_theorems(term.symbol):
        subst = match(theorem.lhs, term)
        if subst is not None:
            return K.inst(theorem, subst)
    raise RecursionFailed(f"no equation applies to {term}")


# ---------------------------------------------------------------------------
# Order
# ---------------------------------------------------------------------------


class _Order:
    """The facts about ``leq`` that the constructions need."""

    def __init__(self, engine: Engine) -> None:
        self.logic = engine.logic
        lemmas = get_theorem_environment(engine).lemmas
        if "leq-trans" not in lemmas or "leq-refl" not in lemmas:
            raise RecursionFailed("this needs the theory lib.nat")
        self._trans = lemmas["leq-trans"].theorem
        self._refl = lemmas["leq-refl"].theorem

    @staticmethod
    def holds(a: Term, b: Term) -> Eqn:
        return Eqn(leq(a, b), true)

    def refl(self, a: Term) -> K.Theorem:
        (var,) = self._refl.sequent.free_vars()
        return K.inst(self._refl, {var: a})

    def trans(self, first: K.Theorem, second: K.Theorem) -> K.Theorem:
        """``a <= c`` from ``a <= b`` and ``b <= c``."""

        assert isinstance(first.lhs, Fun) and isinstance(second.lhs, Fun)
        (a, b), (_, c) = first.lhs.args, second.lhs.args
        assert isinstance(self._trans.lhs, Fun)
        x, z = self._trans.lhs.args
        assert isinstance(x, Var) and isinstance(z, Var)
        (y,) = self._trans.sequent.free_vars() - {x, z}
        out = K.inst(self._trans, {x: a, y: b, z: c})
        for proof in (first, second):
            hyp = Hyp.plain(proof.concl)
            if hyp in out.hyps:
                out = K.cut(out, hyp, proof)
        return out

    def drop_successors(self, theorem: K.Theorem) -> K.Theorem:
        """``a <= b`` from ``S(a) <= S(b)``."""

        return K.trans(K.sym(_unfold(self.logic, theorem.lhs)), theorem)

    def absurd(self, hyp: Eqn, target: Eqn) -> K.Theorem:
        """``S(a) <= 0 |- target``"""

        clash = K.trans(K.sym(K.assume(self.logic, hyp)), _unfold(self.logic, hyp.lhs))
        return K.explode(clash, target)


# ---------------------------------------------------------------------------
# Measures
# ---------------------------------------------------------------------------


def size_of(engine: Engine, term: Term, type_term: TypeTerm) -> Optional[Term]:
    """The size of a value: a number itself, a list's length, the number of
    constructors (that have parts of the same type) in any other datatype.
    ``None`` for types without recursive values."""

    if not isinstance(type_term, TypeConst):
        return None
    if type_term.name == "Nat":
        return term
    datatype = engine.logic.datatypes.get(type_term.name)
    if datatype is None or not any(c.recursive_positions for c in datatype.constructors):
        return None
    if type_term.name == "List" and "length" in engine.logic.definitions:
        return length(term)
    symbol = f"size_{type_term.name}"
    if symbol not in engine.logic.definitions:
        equations = []
        for ctor in datatype.constructors:
            args = [
                Var(f"x{i}", type_term.name if i in ctor.recursive_positions else None)
                for i in range(len(ctor.arg_types))
            ]
            total: Term = zero
            for index, position in enumerate(reversed(ctor.recursive_positions)):
                part = Fun(symbol, (args[position],))
                total = part if index == 0 else add(part, total)
            equations.append(
                (Fun(symbol, (Fun(ctor.symbol, tuple(args)),)), S(total) if ctor.recursive_positions else zero)
            )
        env = get_theorem_environment(engine)
        env.define(symbol, SortSignature((datatype.type,), TypeConst("Nat")), equations, precedence=5)
        env.activate_scope("definitions")
    return Fun(symbol, (term,))


def candidate_measures(
    engine: Engine, params: Sequence[Var], signature: SortSignature
) -> Iterator[Term]:
    """Sizes of single arguments, then sums of several."""

    sizes = [
        s for p, t in zip(params, signature.arg_sorts) if (s := size_of(engine, p, t)) is not None
    ]
    for count in range(1, min(len(sizes), 4) + 1):
        for chosen in itertools.combinations(sizes, count):
            total = chosen[-1]
            for size in reversed(chosen[:-1]):
                total = add(size, total)
            yield total


def recursion_scheme(
    engine: Engine,
    symbol: str,
    params: Sequence[Var],
    equations: Sequence[Tuple[Term, Term]],
    measure: Term,
) -> RecursionScheme:
    """Prove that ``measure`` decreases in every recursive call of the
    equations. Raises :class:`NotDecreasing`."""

    params = tuple(params)
    cases: List[Tuple[Tuple[Term, ...], Tuple[Call, ...]]] = []
    goals: List[List[Clause]] = []
    for lhs, rhs in equations:
        assert isinstance(lhs, Fun)
        calls = tuple(dict.fromkeys(recursive_calls(rhs, symbol)))
        bound = apply_subst(measure, dict(zip(params, lhs.args)))
        cases.append((lhs.args, calls))
        goals.append([
            Clause(
                tuple((c.lhs, c.rhs) for c in call.conditions),
                eq(leq(S(apply_subst(measure, dict(zip(params, call.args)))), bound), true),
                engine=engine,
            )
            for call in calls
        ])
    for (_, calls), clauses in zip(cases, goals):  # quick, so do it for all first
        for call, goal in zip(calls, clauses):
            if find_counterexample(goal, engine, max_depth=2, max_tests=100) is not None:
                raise NotDecreasing(call, goal, refuted=True)
    out = []
    for (patterns, calls), clauses in zip(cases, goals):
        proofs = []
        for call, goal in zip(calls, clauses):
            theorem = _prove_decrease(goal, engine)
            if theorem is None:
                raise NotDecreasing(call, goal, refuted=False)
            proofs.append(theorem)
        out.append((patterns, calls, tuple(proofs)))
    tests = [_tests(rhs, symbol) if _loops(lhs, rhs, symbol) else None for lhs, rhs in equations]
    return RecursionScheme(
        symbol, params, measure, tuple(Case(*parts, t) for parts, t in zip(out, tests))
    )


def _loops(lhs: Term, rhs: Term, symbol: str) -> bool:
    """Whether ``lhs = rhs`` applies to a recursive call in ``rhs``."""

    return any(match(lhs, Fun(symbol, c.args)) is not None for c in recursive_calls(rhs, symbol))


def _tests(rhs: Term, symbol: str) -> Optional[Tests]:
    guard = _guard(rhs, symbol)
    if guard is None:
        return None
    first, second = (
        _tests(_replace_term(rhs, guard, _outcome(guard, value)), symbol) for value in (true, false)
    )
    return Tests(guard.args[0], first, second)


def _guard(term: Term, symbol: str) -> Optional[Fun]:
    """The outermost ``if``, ``and`` or ``or`` that guards a recursive call."""

    if not isinstance(term, Fun) or not _mentions(term, symbol):
        return None
    if term.symbol in _GUARDED and not _mentions(term.args[0], symbol):
        return term
    return next((g for a in term.args if (g := _guard(a, symbol)) is not None), None)


def _outcome(guard: Fun, value: Fun) -> Term:
    """What ``guard`` is when its test has the given value."""

    if guard.symbol == "if":
        return guard.args[1] if value == true else guard.args[2]
    return guard.args[1] if _GUARDED[guard.symbol] == (value,) else value


def _replace_term(term: Term, old: Term, new: Term) -> Term:
    if term == old:
        return new
    if isinstance(term, Fun):
        return Fun(term.symbol, tuple(_replace_term(a, old, new) for a in term.args))
    return term


def _replace_equal(logic: K.LogicEnv, term: Term, equal: K.Theorem) -> K.Theorem:
    """``term = term[a := b]`` from ``a = b``."""

    if term == equal.lhs:
        return equal
    if not isinstance(term, Fun) or not term.args:
        return K.refl(logic, term)
    return K.cong(logic, term.symbol, [_replace_equal(logic, a, equal) for a in term.args])


def _prove_decrease(goal: Clause, engine: Engine) -> Optional[K.Theorem]:
    """Prove ``goal``, if need be by induction along the calls in it (as in
    ``length(fst(split(xs))) <= length(xs)``).

    Tests that have nothing to do with the measure can get in the way of an
    induction, so each test is also tried alone."""

    attempts = [goal]
    if len(goal.assumptions) > 1:
        attempts += [replace(goal, assumptions=(a,)) for a in reversed(goal.assumptions)]
    for attempt in attempts:
        result = prove(attempt, engine, diagnose=False)
        if result.theorem is not None:
            return result.theorem
    simplified, back = simplify_clause_pf(goal, engine)
    for call in find_calls(simplified, engine)[:3]:
        try:
            result = prove_by_calls(simplified, engine, call, diagnose=False)
        except RecursionFailed:
            continue
        if result.clause_theorem is not None:
            return statement_theorem(back(result.clause_theorem))
    return None


def scheme_for(engine: Engine, symbol: str) -> RecursionScheme:
    """The recursion scheme of a defined function."""

    env = get_theorem_environment(engine)
    known = env.recursion_schemes.get(symbol)
    if known is not None:
        return known
    definition = engine.logic.definitions.get(symbol)
    if definition is None or definition.recursive_position is None:
        raise RecursionFailed(f"{symbol} is not a recursive function")
    params = tuple(
        Var(f"arg{i}", t.name if isinstance(t, TypeConst) else None)
        for i, t in enumerate(definition.signature.arg_sorts)
    )
    position = definition.recursive_position
    measure = size_of(engine, params[position], definition.signature.arg_sorts[position])
    if measure is None:
        raise RecursionFailed(f"the argument {symbol} recurses on has no size")
    scheme = recursion_scheme(
        engine, symbol, params, [(e.lhs, e.rhs) for e in definition.equations], measure
    )
    env.recursion_schemes[symbol] = scheme
    return scheme


# ---------------------------------------------------------------------------
# Induction along calls
# ---------------------------------------------------------------------------


def _equations(clause: Clause) -> List[Eqn]:
    """The clause's assumptions as the kernel sees them."""

    return [Eqn(l, r) for l, r in clause.assumptions] + [
        Eqn(eq(l, r), false) for l, r in clause.disequalities
    ]


def _bound_values(hyp: Hyp, concl: Eqn, premises: Sequence[Eqn]) -> Subst:
    """The variables that ``hyp``'s bound variables stand for, where ``hyp``
    was made from ``concl`` and (some order of) ``premises``."""

    bound = set(hyp.bound)

    def extend(pattern: Eqn, target: Eqn, subst: Subst) -> Optional[Subst]:
        found = match(pattern.lhs, target.lhs, subst)
        found = None if found is None else match(pattern.rhs, target.rhs, found)
        if found is None or any(v != t for v, t in found.items() if v not in bound):
            return None
        return found

    def search(rest: Sequence[Eqn], subst: Subst) -> Optional[Subst]:
        if not rest:
            return subst
        for premise in premises:
            found = extend(rest[0], premise, subst)
            found = None if found is None else search(rest[1:], found)
            if found is not None:
                return found
        return None

    start = extend(hyp.concl, concl, {})
    result = None if start is None else search(hyp.premises, start)
    if result is None:
        raise RecursionFailed("the induction hypothesis has an unexpected form")
    return {v: result[v] for v in hyp.bound}


def _blocking(pattern: Term, term: Term) -> Optional[List[Var]]:
    """Variables of ``term`` where ``pattern`` has a constructor, or ``None``
    if they have different constructors somewhere."""

    if isinstance(pattern, Var):
        return []
    if isinstance(term, Var):
        return [term]
    assert isinstance(pattern, Fun) and isinstance(term, Fun)
    if pattern.symbol != term.symbol:
        return None
    out: List[Var] = []
    for p, t in zip(pattern.args, term.args):
        found = _blocking(p, t)
        if found is None:
            return None
        out += found
    return out


def call_induction(
    clause: Clause,
    args: Sequence[Term],
    scheme: RecursionScheme,
    engine: Engine,
    simplify: bool = True,
) -> Tuple[List[Clause], Combine]:
    """Induction along the recursive calls of a function applied to ``args``.

    One goal per case of the function. Its induction hypotheses say that the
    clause holds for the arguments of each recursive call (if the tests
    that guard the call hold), for all values of the clause's other
    variables. The arguments the function changes or looks into must be
    distinct variables.

    With ``simplify``, hypotheses are stated for the simplified arguments of
    the calls, and the outcomes of an equation's tests are separate goals
    where rewriting needs that (see :class:`Case`).
    """

    logic, order = engine.logic, _Order(engine)
    args = tuple(args)
    if len(args) != len(scheme.params):
        raise RecursionFailed(f"{scheme.symbol} takes {len(scheme.params)} arguments")
    moving = [
        i
        for i in range(len(args))
        if any(
            not isinstance(case.patterns[i], Var)
            or any(call.args[i] != case.patterns[i] for call in case.calls)
            for case in scheme.cases
        )
    ]
    variables: List[Var] = []
    for i in moving:
        arg = args[i]
        if not isinstance(arg, Var) or arg in variables:
            raise RecursionFailed(
                f"argument {i + 1} of {scheme.symbol} must be a variable of its own for this induction"
            )
        variables.append(arg)
    fixed_vars = {v for i, a in enumerate(args) if i not in moving for v in term_vars(a)}
    if fixed_vars & set(variables):
        raise RecursionFailed(f"the arguments of {scheme.symbol} depend on each other")

    kept = tuple(ih for ih in clause.ihs if not _ih_mentions(ih, set(variables)))
    clause = replace(clause, ihs=kept)
    goal = Eqn(clause.goal, true)
    context = _equations(clause)
    everything = clause_vars(clause)
    held = {v for ih in kept if (h := _ih_hyp(ih)) is not None for v in h.free_vars()}
    general = everything - set(variables) - fixed_vars - held

    # For every bound n, the clause holds when the measure is below n.
    names = {v.name for v in everything | fixed_vars | set(variables)}
    limit = fresh_var("bound", names, "Nat")
    measure = scheme.measure_of(args)
    below = order.holds(S(measure), limit)
    bounded = replace(clause, assumptions=(*clause.assumptions, (below.lhs, below.rhs)))
    outer = induction_step(bounded, limit, engine)
    if outer is None:
        raise RecursionFailed("induction does not apply to this goal")
    (_, step), outer_combine, plan = outer
    base_case = order.absurd(order.holds(S(measure), zero), goal)
    smaller = plan.constructor_terms[1]
    assert isinstance(smaller, Fun) and isinstance(smaller.args[0], Var)
    smaller_limit = smaller.args[0]
    (main_rule,) = [ih for ih in step.ihs if ih not in kept]
    main = _ih_hyp(main_rule)
    assert main is not None
    below_smaller = order.holds(S(measure), smaller_limit)
    main_values = _bound_values(main, goal, [*context, below_smaller])

    def leaf(
        current: Dict[Var, Term], case: Case
    ) -> Tuple[List[Clause], Combine]:
        actual = [apply_subst(a, current) for a in args]
        pattern_values: Subst = {}
        for pattern, term in zip(case.patterns, actual):
            found = match(pattern, term, pattern_values)
            assert found is not None
            pattern_values = found
        here = substitute_clause(clause, current)
        rules: List[Rule] = []
        derivations: Dict[Hyp, Tuple[Callable[[], K.Theorem], List[Var]]] = {}
        for call, decreases in zip(case.calls, case.decreases):
            # State the hypothesis for the simplified arguments, the form
            # they have in the goal once that is simplified.
            given = [apply_subst(a, pattern_values) for a in call.args]
            simpler = [engine.normalize_pf(a)[1] for a in given] if simplify else []
            call_args = [proof.rhs for proof in simpler] if simplify else given
            moved: Subst = {v: call_args[i] for v, i in zip(variables, moving)}
            tests = [c.subst(pattern_values) for c in call.conditions]
            premises = tests + [e.subst(moved) for e in context if e.subst(moved) not in _equations(here)]
            concl = goal.subst(moved)
            hyp = Hyp.make(concl, premises, general)
            terms = [concl.lhs, concl.rhs] + [t for p in premises for t in p.terms()]
            binding = [v for v in _vars_in_order(terms) if v in general]

            def derive(
                moved: Subst = moved,
                decreases: K.Theorem = decreases,
                simpler: List[Pf] = simpler,
            ) -> K.Theorem:
                # measure(call) < measure(here) <= n
                here_bound = K.assume(
                    logic, order.holds(S(apply_subst(measure, current)), S(smaller_limit))
                )
                present = decreases.sequent.free_vars()
                less = K.inst(
                    decreases, {v: t for v, t in pattern_values.items() if v in present}
                )
                if simpler:
                    assert isinstance(less.lhs, Fun)
                    changes = {p: force(s) for p, s in zip(scheme.params, simpler)}
                    smaller = _substitute_equals(logic, S(scheme.measure), changes)
                    same = K.cong(logic, "leq", [smaller, K.refl(logic, less.lhs.args[1])])
                    less = K.trans(K.sym(same), less)
                bound = order.trans(less, order.drop_successors(here_bound))
                assert main is not None
                values = {b: apply_subst(t, moved) for b, t in main_values.items()}
                wanted = main.instantiate(values)[0]
                return K.use_hyp(
                    logic,
                    main,
                    values,
                    [bound if e == bound.concl else K.assume(logic, e) for e in wanted],
                )

            if hyp not in derivations:
                rules.append(_ih_rule(hyp, len(rules)))
                derivations[hyp] = (derive, binding)
        result = replace(here, ihs=kept + tuple(rules))

        # Call the new variables what the function's equation calls them.
        taken = {v.name for v in clause_vars(result) if v not in pattern_values.values()}
        renaming: Dict[Var, Term] = {}
        for pattern_var, value in pattern_values.items():
            if isinstance(value, Var) and value not in fixed_vars:
                name = pattern_var.name
                if name in taken:
                    name = fresh_var(name, taken, value.sort).name
                taken.add(name)
                renaming[value] = Var(name, value.sort)
        shown = substitute_clause(result, renaming)
        shown_values = {v: apply_subst(t, renaming) for v, t in pattern_values.items()}
        goals, join = _by_outcome(shown, case.tests if simplify else None, shown_values)
        undo: Dict[Var, Term] = {t: v for v, t in renaming.items() if isinstance(t, Var)}

        def back(theorems: Sequence[K.Theorem]) -> K.Theorem:
            theorem = join(theorems)
            present = theorem.sequent.free_vars()
            theorem = K.inst(theorem, {v: t for v, t in undo.items() if v in present})
            for hyp, (derive, binding) in derivations.items():
                if hyp in theorem.hyps:
                    theorem = K.cut(theorem, hyp, derive(), binding)
            return theorem

        return goals, back

    def split(
        goal_clause: Clause, current: Dict[Var, Term]
    ) -> Tuple[List[Clause], Combine]:
        """Split the variables until one case of the function applies."""

        blocked: List[Tuple[Case, List[Var]]] = []
        for case in scheme.cases:
            found: Optional[List[Var]] = []
            for i in moving:
                more = _blocking(case.patterns[i], apply_subst(args[i], current))
                found = None if more is None or found is None else found + more
            if found is not None:
                blocked.append((case, found))
        if not blocked:
            raise RecursionFailed(f"{scheme.symbol} is not defined for all arguments")
        if not blocked[0][1]:
            return leaf(current, blocked[0][0])
        shared = [v for v in blocked[0][1] if all(v in found for _, found in blocked)]
        if not shared:
            raise RecursionFailed(f"the cases of {scheme.symbol} cannot be separated")
        analysis = case_analysis(goal_clause, shared[0], engine)
        if analysis is None:
            raise RecursionFailed(f"case analysis on {shared[0]} does not apply")
        branches, combine, terms = analysis
        goals: List[Clause] = []
        parts = []
        for branch, term in zip(branches, terms):
            inner = {v: apply_subst(t, {shared[0]: term}) for v, t in current.items()}
            sub_goals, sub_combine = split(branch, inner)
            parts.append((len(goals), len(goals) + len(sub_goals), sub_combine))
            goals += sub_goals
        return goals, lambda theorems: combine([c(theorems[a:b]) for a, b, c in parts])

    goals, inner_combine = split(step, {v: v for v in variables})

    def finish(theorems: Sequence[K.Theorem]) -> K.Theorem:
        out = outer_combine([base_case, inner_combine(theorems)])
        out = K.inst(out, {limit: S(measure)})
        hyp = Hyp.plain(order.holds(S(measure), S(measure)))
        return K.cut(out, hyp, order.refl(S(measure))) if hyp in out.hyps else out

    return goals, finish


def _by_outcome(
    clause: Clause, tests: Optional[Tests], values: Subst
) -> Tuple[List[Clause], Combine]:
    """One goal for each outcome of ``tests``."""

    if tests is None:
        return [clause], lambda theorems: theorems[0]
    condition = apply_subst(tests.condition, values)
    parts = [
        _by_outcome(
            replace(clause, assumptions=(*clause.assumptions, (condition, value))), rest, values
        )
        for value, rest in ((true, tests.if_true), (false, tests.if_false))
    ]
    (yes, join_yes), (no, join_no) = parts
    return yes + no, lambda theorems: K.bool_cases(
        condition, join_yes(theorems[: len(yes)]), join_no(theorems[len(yes) :])
    )


def _substitute_equals(
    logic: K.LogicEnv, term: Term, equal: Dict[Var, K.Theorem]
) -> K.Theorem:
    """``term[x := a] = term[x := b]`` from ``a = b`` for each variable."""

    if isinstance(term, Var):
        return equal.get(term) or K.refl(logic, term)
    assert isinstance(term, Fun)
    if not term.args:
        return K.refl(logic, term)
    return K.cong(logic, term.symbol, [_substitute_equals(logic, a, equal) for a in term.args])


def find_calls(clause: Clause, engine: Engine) -> List[Fun]:
    """Calls in the clause that :func:`call_induction` may apply to: goal
    first, functions defined by a measure before structural ones."""

    env = get_theorem_environment(engine)
    found: Dict[Fun, None] = {}

    def walk(term: Term) -> None:
        if not isinstance(term, Fun):
            return
        definition = engine.logic.definitions.get(term.symbol)
        if term.symbol in env.recursion_schemes or (
            definition is not None and definition.recursive_position is not None
        ):
            if any(isinstance(a, Var) for a in term.args):
                found[term] = None
        for arg in term.args:
            walk(arg)

    walk(clause.goal)
    for pair in clause.assumptions + clause.disequalities:
        for side in pair:
            walk(side)
    return sorted(found, key=lambda t: engine.logic.definitions[t.symbol].recursive_position is not None)


def prove_by_calls(clause: Clause, engine: Engine, call: Fun, **options: object) -> ProofResult:
    """Prove ``clause`` by induction along ``call``, each case automatically
    (``options`` are those of :func:`~fiddlehead.proof.prove`)."""

    goals, combine = call_induction(clause, call.args, scheme_for(engine, call.symbol), engine)
    options = {"auto_induction": False, **options}
    trace = ProofTrace()
    theorems = []
    for goal in goals:
        result = prove(goal, engine, **options)  # type: ignore[arg-type]
        trace.roots += result.trace.roots
        if result.clause_theorem is None:
            return replace(result, trace=trace)
        theorems.append(result.clause_theorem)
    whole = combine(theorems)
    return ProofResult(
        True, trace, theorem=statement_theorem(whole), clause_theorem=whole, engine=engine
    )


# ---------------------------------------------------------------------------
# Definitions
# ---------------------------------------------------------------------------


def define_by_measure(
    engine: Engine,
    symbol: str,
    signature: SortSignature,
    equations: Sequence[Tuple[Term, Term]],
    params: Sequence[Var],
    measure: Optional[Term] = None,
    precedence: Optional[int] = None,
    scope: str = "definitions",
) -> Tuple[K.Theorem, ...]:
    """Define ``symbol`` by equations whose recursion decreases ``measure``
    (a term in ``params``; without it, sizes of arguments and their sums are
    tried). Returns the equations as theorems and activates them as rewrite
    rules. Raises :class:`NotDecreasing` before anything is declared."""

    order = _Order(engine)
    scheme: Optional[RecursionScheme] = None
    failure: Optional[NotDecreasing] = None
    candidates = [measure] if measure is not None else candidate_measures(engine, params, signature)
    for candidate in candidates:
        try:
            scheme = recursion_scheme(engine, symbol, params, equations, candidate)
            break
        except NotDecreasing as exc:
            if failure is None or (failure.refuted and not exc.refuted):
                failure = exc
    if scheme is None:
        raise failure or RecursionFailed("no argument has a size that could decrease")

    env, logic = get_theorem_environment(engine), engine.logic
    fuel_symbol = f"{symbol}_fuel"
    while fuel_symbol in logic.sort_signatures:
        fuel_symbol += "_"
    nat = TypeConst("Nat")

    def with_fuel(term: Term, fuel: Term) -> Term:
        if not isinstance(term, Fun):
            return term
        args = tuple(with_fuel(a, fuel) for a in term.args)
        return Fun(fuel_symbol, (fuel, *args)) if term.symbol == symbol else Fun(term.symbol, args)

    rows = []
    for lhs, rhs in equations:
        assert isinstance(lhs, Fun)
        fuel = fresh_var("fuel", {v.name for v in term_vars(lhs)}, "Nat")
        rows.append((Fun(fuel_symbol, (S(fuel), *lhs.args)), with_fuel(rhs, fuel)))
    params = scheme.params
    env.define(
        fuel_symbol, SortSignature((nat, *signature.arg_sorts), signature.result_sort), rows,
        scope=_FUEL_SCOPE,
    )
    env.define(
        symbol, signature,
        [(Fun(symbol, params), Fun(fuel_symbol, (S(scheme.measure), *params)))],
        scope=_FUEL_SCOPE, precedence=precedence,
    )
    enough = _enough_fuel(engine, fuel_symbol, scheme, order)
    assert isinstance(enough.lhs, Fun)
    fuel_var = enough.lhs.args[0]
    assert isinstance(fuel_var, Var)

    def use_enough(fuel: Term, args: Sequence[Term], bound: K.Theorem) -> K.Theorem:
        """``f_fuel(fuel, args) = f(args)`` given ``measure(args) < fuel``."""

        out = K.inst(enough, {fuel_var: fuel, **dict(zip(params, args))})
        hyp = Hyp.plain(bound.concl)
        out = K.cut(out, hyp, bound) if hyp in out.hyps else out
        return K.trans(out, K.sym(_unfold(logic, Fun(symbol, tuple(args)))))

    theorems = []
    for (lhs, rhs), case in zip(equations, scheme.cases):
        assert isinstance(lhs, Fun)
        bound_here = scheme.measure_of(lhs.args)
        decreases = dict(zip(case.calls, case.decreases))
        first = _unfold(logic, lhs)
        second = _unfold(logic, first.rhs)
        third = _rebuild_calls(
            logic, rhs, symbol, lambda c: use_enough(bound_here, c.args, decreases[c])
        )
        theorem = K.trans(K.trans(first, second), third)
        assert theorem.concl == Eqn(lhs, rhs) and not theorem.hyps
        theorems.append(theorem)
    env.recursion_schemes[symbol] = scheme
    _activate(env, symbol, theorems, scope)
    return tuple(theorems)


def _enough_fuel(
    engine: Engine, fuel_symbol: str, scheme: RecursionScheme, order: _Order
) -> K.Theorem:
    """``S(m(xs)) <= k |- f_fuel(k, xs) = f_fuel(S(m(xs)), xs)``, by
    induction along the calls."""

    logic, params = engine.logic, scheme.params
    fuel = fresh_var("k", {p.name for p in params}, "Nat")

    def run(amount: Term, args: Sequence[Term]) -> Fun:
        return Fun(fuel_symbol, (amount, *args))

    statement = Clause(
        ((leq(S(scheme.measure), fuel), true),),
        eq(run(fuel, params), run(S(scheme.measure), params)),
    )
    goals, combine = call_induction(statement, params, scheme, engine, simplify=False)
    theorems = []
    for goal in goals:
        assert isinstance(goal.goal, Fun)
        left = goal.goal.args[0]
        assert isinstance(left, Fun) and isinstance(left.args[0], Var)
        args = left.args[1:]
        measure = scheme.measure_of(args)
        decreases = _decreases_at(scheme, args)
        analysis = case_analysis(goal, left.args[0], engine)
        assert analysis is not None
        (out_of_fuel, step), case_combine, (_, more) = analysis
        assert isinstance(more, Fun) and isinstance(step.goal, Fun)
        less = more.args[0]
        hyps = [h for ih in step.ihs if (h := _ih_hyp(ih)) is not None]
        # S(measure) <= S(less), so measure <= less
        within = order.drop_successors(K.assume(logic, order.holds(S(measure), more)))

        def settle(amount: Term, call: Call, bound: K.Theorem) -> K.Theorem:
            """``f_fuel(amount, args) = f_fuel(S(m(args)), args)``, from the
            induction hypothesis for this call."""

            given = {bound.concl: bound, **{c: K.assume(logic, c) for c in call.conditions}}
            for hyp in hyps:
                assert isinstance(hyp.concl.lhs, Fun)
                found = match(hyp.concl.lhs.args[0], run(amount, call.args[1:]))
                if found is None or any(v != t for v, t in found.items() if v not in hyp.bound):
                    continue
                values = {v: found[v] for v in hyp.bound}
                premises = hyp.instantiate(values)[0]
                if all(e in given for e in premises):
                    return K.eq_elim(K.use_hyp(logic, hyp, values, [given[e] for e in premises]))
            raise RecursionFailed("no induction hypothesis covers a recursive call")

        def same(call: Call) -> K.Theorem:
            smaller = decreases[Call(call.args[1:], call.conditions)]
            return K.trans(
                settle(less, call, order.trans(smaller, within)),
                K.sym(settle(measure, call, smaller)),
            )

        # Both sides unfold to the same equation, with fuel less and measure.
        one, two = (_unfold(logic, side) for side in step.goal.args)
        middle = _rebuild_calls(logic, one.rhs, fuel_symbol, same)
        absurd = order.absurd(order.holds(S(measure), zero), Eqn(out_of_fuel.goal, true))
        proof = K.eq_true(K.trans(K.trans(one, middle), K.sym(two)))
        theorems.append(case_combine([absurd, proof]))
    return statement_theorem(combine(theorems))


def _decreases_at(scheme: RecursionScheme, args: Sequence[Term]) -> Dict[Call, K.Theorem]:
    """The calls made for arguments that one case covers, and why the
    measure decreases in each."""

    for case in scheme.cases:
        values: Optional[Subst] = {}
        for pattern, arg in zip(case.patterns, args):
            values = None if values is None else match(pattern, arg, values)
        if values is None:
            continue
        out = {}
        for call, theorem in zip(case.calls, case.decreases):
            present = theorem.sequent.free_vars()
            out[
                Call(
                    tuple(apply_subst(a, values) for a in call.args),
                    tuple(c.subst(values) for c in call.conditions),
                )
            ] = K.inst(theorem, {v: t for v, t in values.items() if v in present})
        return out
    raise RecursionFailed(f"{scheme.symbol} has no case for these arguments")


def _activate(
    env: TheoremEnvironment, symbol: str, theorems: Sequence[K.Theorem], scope: str
) -> None:
    """Use the equations as rewrite rules."""

    rules: List[Rule] = []
    for theorem in theorems:
        rules += _rules(env.logic, theorem, symbol)
    for index, rule in enumerate(rules):
        name = f"def-{symbol}.{index}"
        env.named_rules[name] = NamedRuleInfo(
            rule=replace(rule, name=name),
            source=RuleSource.DEFINITION,
            rule_classes=(rewrite_rule_class(),),
        )
        env._add_rule_to_scope(scope, name)
    env.recursive_definitions[symbol] = tuple(rules)
    env.activate_scope(scope)


def _rules(logic: K.LogicEnv, theorem: K.Theorem, symbol: str) -> List[Rule]:
    """An equation as a rule; or, if its own result contains a call it
    applies to again, as one rule per outcome of its tests. Rewriting then
    stops where a test cannot be decided."""

    rule = Rule(
        theorem.lhs,
        theorem.rhs,
        tuple((h.concl.lhs, h.concl.rhs) for h in sorted(theorem.hyps, key=str)),
        skip_decrease_check=True,
        proof=TheoremProof(theorem),
    )
    rhs = theorem.rhs
    guard = _guard(rhs, symbol)
    if guard is None or not _loops(theorem.lhs, rhs, symbol):
        return [rule]
    return [
        r
        for value in (true, false)
        for r in _rules(
            logic,
            K.trans(theorem, _replace_equal(logic, rhs, _decide(logic, guard, value))),
            symbol,
        )
    ]


__all__ = [
    "Call",
    "Case",
    "NotDecreasing",
    "RecursionFailed",
    "RecursionScheme",
    "Tests",
    "call_induction",
    "candidate_measures",
    "define_by_measure",
    "find_calls",
    "prove_by_calls",
    "recursion_scheme",
    "recursive_calls",
    "scheme_for",
    "size_of",
]
