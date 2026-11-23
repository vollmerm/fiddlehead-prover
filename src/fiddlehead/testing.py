from __future__ import annotations

"""Counterexample search (untrusted, but it never claims a proof).

:func:`find_counterexample` evaluates a clause on small ground instances:
it enumerates values of each variable's datatype up to a depth bound,
normalizes, and reports an instance where every assumption holds and the
goal is false. This catches false conjectures (and false lemma ideas)
quickly, which is the cheapest way to understand a failed proof.

Only kernel datatypes (and sorts with an induction axiom) can be
enumerated; clauses with other variables, or whose goal does not evaluate
to a value, are inconclusive.
"""

from dataclasses import dataclass
import itertools
from typing import TYPE_CHECKING, Dict, Iterator, List, Optional, Sequence, Tuple

from .rewrite import Engine, NormalizationDiverged
from .syntax import Fun, Term, TypeConst, TypeTerm, TypeVar, Var, apply_subst
from .validation import _apply_type_subst, _infer_type_inner

if TYPE_CHECKING:
    from .proof import Clause

_NAT = TypeConst("Nat")


@dataclass(frozen=True)
class Counterexample:
    """Values for the clause's variables under which it is false."""

    assignment: Tuple[Tuple[Var, Term], ...]
    goal_value: Term

    def __str__(self) -> str:
        if not self.assignment:
            return f"the goal evaluates to {self.goal_value}"
        return ", ".join(f"{var} = {_show(term)}" for var, term in self.assignment)


def _show(term: Term) -> str:
    """Print S(S(0)) as 2."""

    count = 0
    current = term
    while isinstance(current, Fun) and current.symbol == "S" and len(current.args) == 1:
        count += 1
        current = current.args[0]
    if count and isinstance(current, Fun) and current.symbol == "0":
        return str(count)
    if isinstance(term, Fun) and term.args:
        return f"{term.symbol}({', '.join(_show(a) for a in term.args)})"
    return str(term)


def _var_types(clause: "Clause", engine: Engine) -> Optional[Dict[Var, TypeTerm]]:
    var_env: Dict[Var, TypeTerm] = {}
    subst: Dict[TypeVar, TypeTerm] = {}
    counter = [0]
    try:
        _infer_type_inner(clause.goal, engine, var_env, subst, counter)
        for left, right in clause.assumptions + clause.disequalities:
            from .validation import _unify_types

            lt = _infer_type_inner(left, engine, var_env, subst, counter)
            rt = _infer_type_inner(right, engine, var_env, subst, counter)
            _unify_types(lt, rt, subst, "counterexample search")
    except ValueError:
        return None
    return {v: _ground_type(_apply_type_subst(t, subst)) for v, t in var_env.items()}


def _ground_type(type_term: TypeTerm) -> TypeTerm:
    """Instantiate leftover type variables with Nat (a counterexample at one
    type refutes a statement about every type)."""

    if isinstance(type_term, TypeVar):
        return _NAT
    assert isinstance(type_term, TypeConst)
    return TypeConst(type_term.name, tuple(_ground_type(a) for a in type_term.args))


class _Generator:
    def __init__(self, engine: Engine, limit: int) -> None:
        self.logic = engine.logic
        self.limit = limit
        self.cache: Dict[Tuple[TypeTerm, int], List[Term]] = {}

    def cases(self, type_term: TypeTerm) -> Optional[List[Tuple[str, Tuple[TypeTerm, ...]]]]:
        if not isinstance(type_term, TypeConst):
            return None
        dt = self.logic.datatypes.get(type_term.name)
        if dt is not None:
            mapping: Dict[TypeVar, TypeTerm] = dict(zip(dt.params, type_term.args))
            return [
                (c.symbol, tuple(_apply_type_subst(t, mapping) for t in c.arg_types))
                for c in dt.constructors
            ]
        axiom = self.logic.induction_axioms.get(type_term.name)
        if axiom is not None:
            return [(c.symbol, c.arg_types) for c in axiom[1]]
        return None

    def values(self, type_term: TypeTerm, depth: int) -> Optional[List[Term]]:
        """Values of ``type_term`` with at most ``depth`` nested constructors."""

        key = (type_term, depth)
        if key in self.cache:
            return self.cache[key]
        cases = self.cases(type_term)
        if cases is None:
            return None
        out: List[Term] = []
        for symbol, arg_types in cases:
            if not arg_types:
                out.append(Fun(symbol, ()))
                continue
            if depth <= 0:
                continue
            arg_values = []
            for arg_type in arg_types:
                values = self.values(arg_type, depth - 1)
                if values is None:
                    return None
                arg_values.append(values)
            for combo in itertools.product(*arg_values):
                out.append(Fun(symbol, tuple(combo)))
                if len(out) >= self.limit:
                    break
        self.cache[key] = out[: self.limit]
        return self.cache[key]


def _is_value(term: Term, engine: Engine) -> bool:
    if not isinstance(term, Fun):
        return False
    if term.symbol not in engine.logic.constructors:
        return False
    return all(_is_value(a, engine) for a in term.args)


def _evaluate(term: Term, evaluator: Engine) -> Optional[Term]:
    try:
        return evaluator.normalize(term)
    except (NormalizationDiverged, RecursionError, ValueError):
        return None


def _truth(term: Term, evaluator: Engine) -> Optional[bool]:
    """``True``/``False`` if the ground Boolean ``term`` evaluates to a
    value, ``None`` if inconclusive."""

    if isinstance(term, Fun) and term.symbol == "eq" and len(term.args) == 2:
        return _equal(term.args[0], term.args[1], evaluator)
    value = _evaluate(term, evaluator)
    if value is None:
        return None
    if isinstance(value, Fun) and value.symbol in ("true", "false") and not value.args:
        return value.symbol == "true"
    if isinstance(value, Fun) and value.symbol == "eq" and len(value.args) == 2:
        return _equal(value.args[0], value.args[1], evaluator)
    return None


def _equal(left: Term, right: Term, evaluator: Engine) -> Optional[bool]:
    left_v = _evaluate(left, evaluator)
    right_v = _evaluate(right, evaluator)
    if left_v is None or right_v is None:
        return None
    if left_v == right_v:
        return True
    if _is_value(left_v, evaluator) and _is_value(right_v, evaluator):
        return False
    return None


def _assignments(
    variables: Sequence[Var], domains: Dict[Var, List[Term]], max_tests: int
) -> Iterator[Dict[Var, Term]]:
    if not variables:
        yield {}
        return
    count = 0
    for combo in itertools.product(*(domains[v] for v in variables)):
        yield dict(zip(variables, combo))
        count += 1
        if count >= max_tests:
            return


def find_counterexample(
    clause: "Clause",
    engine: Engine,
    max_depth: int = 3,
    max_tests: int = 500,
) -> Optional[Counterexample]:
    """Search small ground instances of ``clause`` for one that is false.

    Returns a :class:`Counterexample`, or ``None`` if none was found (which
    proves nothing).
    """

    types = _var_types(clause, engine)
    if types is None:
        return None
    variables = sorted(types, key=lambda v: v.name)
    generator = _Generator(engine, limit=40)
    evaluator = engine.derive()
    evaluator.fuel = 300
    tested: set[Tuple[Term, ...]] = set()
    for depth in range(max_depth + 1):
        domains: Dict[Var, List[Term]] = {}
        for var in variables:
            values = generator.values(types[var], depth)
            if not values:
                return None
            domains[var] = values
        for assignment in _assignments(variables, domains, max_tests):
            key = tuple(assignment[v] for v in variables)
            if key in tested:
                continue
            tested.add(key)
            found = _check(clause, assignment, evaluator)
            if found is not None:
                return Counterexample(tuple((v, assignment[v]) for v in variables), found)
    return None


def _check(clause: "Clause", assignment: Dict[Var, Term], evaluator: Engine) -> Optional[Term]:
    """The goal's value if ``assignment`` falsifies ``clause``."""

    subst: Dict[Var, Term] = dict(assignment)
    for left, right in clause.assumptions:
        if _equal(apply_subst(left, subst), apply_subst(right, subst), evaluator) is not True:
            return None
    for left, right in clause.disequalities:
        if _equal(apply_subst(left, subst), apply_subst(right, subst), evaluator) is not False:
            return None
    goal = apply_subst(clause.goal, subst)
    if _truth(goal, evaluator) is False:
        value = _evaluate(goal, evaluator)
        return value if value is not None else goal
    return None
