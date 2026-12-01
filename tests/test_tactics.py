"""Session tactics: naming, case analysis, auto, progress, and combinators."""

import pytest

from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.tactics import (
    all_goals,
    auto,
    cases,
    first,
    induct,
    repeat,
    simp,
    split,
    try_,
)

SKIP_LOOP = "halts(n, cwhile(b, skip), s) = true |- exec_s(n, cwhile(b, skip), s) = s"


@pytest.fixture(scope="module")
def double_engine():
    # A function no library lemma knows about, so proofs need induction.
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.nat")
    x = V("x", "Nat")
    double = fn("double")
    define(engine, "double", (["Nat"], "Nat"), [(double(zero), zero), (double(S(x)), S(S(double(x))))])
    return engine


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list", "lang.imp")
    return engine


def _var_names(session):
    from fiddlehead.proof import clause_vars

    return {v.name for v in clause_vars(session.goals[0])}


def test_induct_and_cases_take_names_and_variable_names(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.induct("xs", names=["h", "t"])
    session.simp()  # nil case
    assert {"h", "t"} <= _var_names(session)
    session.undo()
    session.undo()

    session.induct("xs", names={"cons": ["y", "ys"]})
    assert "y" not in _var_names(session)  # the nil case comes first
    session.simp()
    assert {"y", "ys"} <= _var_names(session)


def test_bad_names_are_reported(engine):
    session = ProofSession(parse("add(x, y) = add(y, x)", engine), engine)
    with pytest.raises(TacticError, match="already used"):
        session.induct("x", names=["y"])
    with pytest.raises(TacticError, match="no variable 'z'.*x, y"):
        session.induct("z")
    with pytest.raises(TacticError, match="introduce only 1"):
        session.induct("x", names=["a", "b"])
    assert len(session.goals) == 1


def test_cases_keeps_and_instantiates_outer_hypotheses(engine):
    session = ProofSession(parse(SKIP_LOOP, engine), engine)
    session.induct("n", names=["k"])
    session.simp()
    session.simp()
    session.cases("k", names=["m"])
    step = session.goals[1]
    ihs = [ih for ih in step.ihs if "S(m)" in str(ih.lhs)]
    assert ihs, "the induction hypothesis is instantiated at k = S(m)"
    session.run(all_goals(auto()))
    assert session.qed() and session.theorem.axioms == frozenset()


def test_auto_tactic(engine):
    session = ProofSession(parse(SKIP_LOOP, engine), engine)
    session.induct("n")
    session.auto()  # base case
    session.auto()  # step case: case analysis and the IH
    assert session.qed() and session.theorem.axioms == frozenset()

    wrong = ProofSession(parse("add(x, 1) = x", engine), engine)
    with pytest.raises(TacticError, match="(?s)auto failed.*Counterexample"):
        wrong.auto()
    assert len(wrong.goals) == 1


def test_no_progress_raises_and_leaves_the_session_unchanged(engine):
    session = ProofSession(parse("rev(xs) = xs", engine), engine)
    with pytest.raises(TacticError, match="simp failed: the goal is unchanged"):
        session.simp()
    with pytest.raises(TacticError, match="Nothing to undo|undo"):
        session.undo()
    session.run(try_(simp()))  # the non-raising form
    assert len(session.goals) == 1


def test_then_applies_to_every_produced_goal(double_engine):
    engine = double_engine
    session = ProofSession(parse("double(x) = add(x, x)", engine), engine)
    session.run(induct("x") >> auto())
    assert session.qed()
    assert str(induct("x") >> auto()) == "induct('x') >> auto()"


def test_failed_run_rolls_back_and_undo_reverts_a_whole_run(engine):
    session = ProofSession(parse("add(x, 1) = x", engine), engine)
    with pytest.raises(TacticError):
        session.run(induct("x") >> auto())
    assert len(session.goals) == 1 and session.goals[0].ihs == ()

    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.run(induct("xs"), all_goals(try_(simp())))
    session.undo()
    assert len(session.goals) == 1 and session.goals[0].ihs == ()


def test_first_and_repeat(engine):
    session = ProofSession(parse("add(x, 0) = x", engine), engine)
    session.run(first(split(), simp()))  # split does not apply; simp closes it
    assert session.qed()

    goal = parse("if(a, if(b, x, y), z) = w", engine)
    session = ProofSession(goal, engine)
    session.run(repeat(split()))
    assert len(session.goals) == 3
    with pytest.raises(TacticError, match="first failed: no tactic applies"):
        ProofSession(parse("rev(xs) = xs", engine), engine).run(first(split(), simp()))


def test_prove_tries_induction_when_there_is_a_candidate(double_engine):
    engine = double_engine
    goal = parse("double(x) = add(x, x)", engine)
    assert prove(goal, engine)
    assert not prove(goal, engine, auto_induction=False)


def test_cases_on_a_term(engine):
    session = ProofSession(parse("if(leq(x, y), x, y) = if(leq(x, y), x, y)", engine), engine)
    session.run(cases(App("leq", V("x", "Nat"), V("y", "Nat"))))
    assert len(session.goals) == 2
    session.run(all_goals(auto()))
    assert session.qed()
