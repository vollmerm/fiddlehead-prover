"""The arith, option, prod, sort, bag, set and map libraries and the list
additions; lemmas proved by tactics; case analysis on term text."""

import pytest

from fiddlehead import *
from fiddlehead.lib import _registry, install_library
from fiddlehead.lib.list import list_lib
from fiddlehead.tactics import all_goals, auto, cases, simp
from fiddlehead.theory import TheoryBuilder, get_theorem_environment, parse_statement, signature_engine

NEW = ("lib.arith", "lib.option", "lib.prod", "lib.sort", "lib.bag", "lib.set", "lib.map")


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, *_registry())
    return engine


def test_every_library_installs_together_without_axioms(engine):
    for name in NEW:
        assert name in engine.installed_theories
    lemmas = get_theorem_environment(engine).lemmas
    assert len(lemmas) > 100
    assert [name for name, lemma in lemmas.items() if lemma.theorem.axioms] == []


@pytest.mark.parametrize(
    "fact",
    [
        "isort(3 :: 1 :: 2 :: nil) = 1 :: 2 :: 3 :: nil",
        "2 ^ 3 = 8",
        "fact(4) = 24",
        "div2(7) = 3",
        "odd(5) = true",
        "max(2, 5) = 5",
        "count(1, 1 :: 2 :: 1 :: nil) = 2",
        "take(2, 1 :: 2 :: 3 :: nil) = 1 :: 2 :: nil",
        "sum(1 :: 2 :: 3 :: nil) = 6",
        "remove_one(1, 1 :: 2 :: 1 :: nil) = 2 :: 1 :: nil",
        "union(1 :: nil, 1 :: 2 :: nil) = 1 :: 2 :: nil",
        "zip(1 :: 2 :: nil, true :: nil) = pair(1, true) :: nil",
        "tget(tput(tempty(0), 1, 5), 2) = 0",
        "get_or(get(put(empty, 1, 7), 1), 0) = 7",
        "xor(true, false) = true",
    ],
)
def test_definitions_compute(engine, fact):
    assert prove(parse(fact, engine), engine)


@pytest.mark.parametrize(
    "goal",
    [
        "count(x, isort(rev(xs))) = count(x, xs)",
        "sorted(isort(rev(xs))) = true",
        "length(isort(xs ++ ys)) = length(ys) + length(xs)",
        "member(x, inter(s, s)) = member(x, s)",
        "subset(s, union(s, s)) = true",
        "tget(tput(tput(m, k, 1), k, 2), k) = 2",
        "x != k |- tget(tput(m, x, v), k) = tget(m, k)",
        "pow(x, S(S(0))) = mul(x, x)",
        "fst(swap(swap(p))) = fst(p)",
        "sum(xs ++ rev(ys)) = sum(ys) + sum(xs)",
    ],
)
def test_lemmas_prove_new_goals(engine, goal):
    assert prove(parse(goal, engine), engine)


def test_cases_on_term_text(engine):
    session = ProofSession(parse("member(y, set_add(x, s)) = or(eq(x, y), member(y, s))", engine), engine)
    session.cases("x = y")
    assert len(session.goals) == 2
    assert session.script() == "session.cases('x = y')"
    session.run(all_goals(auto()))
    assert session.qed()


def test_cases_on_term_text_rejects_unknown_variables(engine):
    session = ProofSession(parse("member(y, s) = member(y, s)", engine), engine)
    with pytest.raises(TacticError, match="no variable h in the goal"):
        session.cases("y = h")
    with pytest.raises(TacticError, match="no variable 'z' in the goal"):
        session.cases("z")


def test_theory_lemmas_can_be_proved_by_tactics():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list")
    tb = TheoryBuilder("test.tactic-lemma", depends_on=("lib.list",))
    signatures = signature_engine(list_lib(), tb)
    tb.lemma(
        "member-cons-self",
        parse_statement("member(x, cons(x, xs)) = true", signatures),
        proof=simp(),
    )
    install_theory(engine, tb.build())
    assert "member-cons-self" in get_theorem_environment(engine).lemmas


def test_a_tactic_that_leaves_goals_is_reported():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list")
    tb = TheoryBuilder("test.bad-tactic-lemma", depends_on=("lib.list",))
    signatures = signature_engine(list_lib(), tb)
    tb.lemma(
        "count-rev-again",
        parse_statement("count(x, rev(rev(xs))) = count(x, xs)", signatures),
        proof=cases("xs"),
    )
    with pytest.raises(ValueError, match="count-rev-again leaves goals open"):
        install_theory(engine, tb.build())
