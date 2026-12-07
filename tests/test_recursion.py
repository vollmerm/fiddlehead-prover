"""Recursion justified by a measure, and induction along calls."""

import pytest

from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.recursion import NotDecreasing, call_induction, define_by_measure, scheme_for
from fiddlehead.syntax import Var
from fiddlehead.tactics import auto, induct_call

NATS = TypeConst("List", (TypeConst("Nat"),))


@pytest.fixture
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.arith", "lib.sort")
    return engine


def alternate(engine, measure=None):
    f = fn("alternate")
    h, t, ys = Var("h"), Var("t", "List"), Var("ys", "List")
    return define_by_measure(
        engine,
        "alternate",
        SortSignature((NATS, NATS), NATS),
        [(f(nil, ys), ys), (f(cons(h, t), ys), cons(h, f(ys, t)))],
        [Var("xs", "List"), Var("ys", "List")],
        measure,
    )


def test_the_equations_are_theorems_without_axioms(engine):
    theorems = alternate(engine)
    assert [str(t) for t in theorems] == [
        "|- alternate(nil, ys) = ys",
        "|- alternate(cons(h, t), ys) = cons(h, alternate(ys, t))",
    ]
    assert all(t.axioms == frozenset() for t in theorems)
    value = normalize(parse_term("alternate(1 :: 2 :: nil, 3 :: nil)", engine), engine)
    assert pretty(value, engine) == "1 :: 3 :: 2 :: nil"


def test_a_measure_that_does_not_decrease_declares_nothing(engine):
    with pytest.raises(NotDecreasing) as info:
        alternate(engine, length(Var("xs", "List")))
    assert info.value.refuted
    assert "alternate" not in engine.logic.sort_signatures
    alternate(engine)


def test_induction_along_calls(engine):
    alternate(engine)
    session = ProofSession(
        parse("length(alternate(xs, ys)) = length(xs) + length(ys)", engine), engine
    )
    session.induct_call("alternate(xs, ys)")
    assert len(session.goals) == 2
    ih = session.goals[1].ihs[0]
    assert str(ih.lhs) == "length(alternate(ys, t))"
    session.auto()
    session.auto()
    assert session.qed() and session.theorem.axioms == frozenset()
    assert "induct_call(" in session.script()


def test_structural_functions_have_schemes_too(engine):
    # Two steps at a time, which ordinary induction does not give.
    session = ProofSession(parse("leq(div2(n), n) = true", engine), engine)
    session.run(induct_call("div2(n)") >> auto(auto_induction=False))
    assert session.qed()


def test_hypotheses_and_other_variables(engine):
    # k is general in the induction hypothesis; the hypothesis is a premise.
    clause = parse("leq(length(xs), k) = true |- leq(length(isort(xs)), k) = true", engine)
    goals, combine = call_induction(clause, [V("xs", "List")], scheme_for(engine, "isort"), engine)
    assert len(goals) == 2
    (ih,) = goals[1].ihs
    assert len(ih.conditions) == 1
    theorems = [prove(g, engine).clause_theorem for g in goals]
    assert combine(theorems).axioms == frozenset()


@pytest.mark.parametrize(
    "call, message",
    [
        ("isort(nil)", "variable of its own"),
        ("cons(x, xs)", "not a recursive function"),
        ("xs", "not a call"),
    ],
)
def test_calls_that_do_not_work(engine, call, message):
    session = ProofSession(parse("length(isort(xs)) = length(x :: xs)", engine), engine)
    with pytest.raises(TacticError, match=message):
        session.induct_call(call)
    assert len(session.goals) == 1


def test_a_false_goal_stays_unprovable(engine):
    alternate(engine)
    session = ProofSession(parse("alternate(xs, ys) = xs ++ ys", engine), engine)
    session.induct_call("alternate(xs, ys)")
    session.auto()
    with pytest.raises(TacticError):
        session.auto()
