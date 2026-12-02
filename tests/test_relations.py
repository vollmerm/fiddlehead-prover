"""Relations encoded as derivation trees: a datatype of derivations and a
checker defined by recursion on them. Determinism needs inversion (two
equations for one variable), induction hypotheses used forwards, and
induction hypotheses that must not rewrite as ``x -> y``."""

import pytest

from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.syntax import V, and_, eq, fn
from fiddlehead.tactics import auto, cases, induct
from fiddlehead.theory import TheoryBuilder

num, plus = fn("num"), fn("plus")
Ev_Num, Ev_Plus = fn("Ev_Num"), fn("Ev_Plus")
evals = fn("evals")


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.nat", "lib.bool")
    tb = TheoryBuilder("test.evals", depends_on=("lib.nat", "lib.bool"))
    tb.datatype("Exp", [("num", ["Nat"]), ("plus", ["Exp", "Exp"])])
    tb.datatype("Ev", [("Ev_Num", ["Nat"]), ("Ev_Plus", ["Exp", "Exp", "Nat", "Nat", "Ev", "Ev"])])
    e, e1, e2 = V("ev_e", "Exp"), V("ev_e1", "Exp"), V("ev_e2", "Exp")
    n, n1, n2, v = V("ev_n", "Nat"), V("ev_n1", "Nat"), V("ev_n2", "Nat"), V("ev_v", "Nat")
    d1, d2 = V("ev_d1", "Ev"), V("ev_d2", "Ev")
    # evals(d, e, v): d is a derivation of "e evaluates to v".
    tb.define("evals", (["Ev", "Exp", "Nat"], "Bool"), [
        (evals(Ev_Num(n), e, v), and_(eq(e, num(n)), eq(v, n)), "evals-num"),
        (
            evals(Ev_Plus(e1, e2, n1, n2, d1, d2), e, v),
            and_(eq(e, plus(e1, e2)), and_(evals(d1, e1, n1), and_(evals(d2, e2, n2), eq(v, fn("add")(n1, n2))))),
            "evals-plus",
        ),
    ])
    install_theory(engine, tb.build())
    return engine


def test_a_derivation_checks(engine):
    goal = "evals(Ev_Plus(num(1), num(2), 1, 2, Ev_Num(1), Ev_Num(2)), plus(num(1), num(2)), 3) = true"
    assert prove(parse(goal, engine), engine)
    wrong = "evals(Ev_Plus(num(1), num(2), 1, 2, Ev_Num(1), Ev_Num(2)), plus(num(1), num(2)), 4) = true"
    assert not prove(parse(wrong, engine), engine)


def test_inversion(engine):
    goal = "evals(d, num(n), v) = true |- v = n"
    assert prove(parse(goal, engine), engine)


def test_determinism_is_automatic(engine):
    goal = "evals(d1, e, v1) = true, evals(d2, e, v2) = true |- v1 = v2"
    result = prove(parse(goal, engine), engine)
    assert result and result.theorem.axioms == frozenset()


def test_determinism_by_induction_and_inversion(engine):
    goal = "evals(d1, e, v1) = true, evals(d2, e, v2) = true |- v1 = v2"
    session = ProofSession(parse(goal, engine), engine)
    session.run(induct("d1") >> cases("d2") >> auto())
    assert session.qed()


def test_numerals_in_calls_take_the_argument_sort(engine):
    reset_var_interner()
    imp = make_engine(rules=builtin_rules())
    install_library(imp, "lang.imp")
    assert str(parse_term("assign(1, 2)", imp)) == "assign(S(0), anum(S(S(0))))"
    assert str(parse_term("add(1, 2)", imp)) == "add(S(0), S(S(0)))"
