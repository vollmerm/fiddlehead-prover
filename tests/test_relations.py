"""Relations encoded as derivation trees: a datatype of derivations and a
checker defined by recursion on them. Determinism needs inversion (two
equations for one variable), induction hypotheses used forwards, and
induction hypotheses that must not rewrite as ``x -> y``."""

import pytest

from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.parse import parse_term
from fiddlehead.relation import DerivationError, derive
from fiddlehead.syntax import Fun, V, and_, eq, fn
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


# -- relations declared by inference rules -------------------------------------

BIGSTEP = [
    ("E_Skip", "ceval(skip, s, s)"),
    ("E_Assign", "ceval(assign(x, a), s, put(s, x, eval_a(a, s)))"),
    ("E_Seq", "ceval(c1, s, m), ceval(c2, m, t) |- ceval(c1; c2, s, t)"),
    ("E_IfTrue", "eval_b(b, s) = true, ceval(c1, s, t) |- ceval(if b then c1 else c2 end, s, t)"),
    ("E_IfFalse", "eval_b(b, s) = false, ceval(c2, s, t) |- ceval(if b then c1 else c2 end, s, t)"),
    ("E_WhileFalse", "eval_b(b, s) = false |- ceval(while b do c end, s, s)"),
    (
        "E_WhileTrue",
        "eval_b(b, s) = true, ceval(c, s, m), ceval(while b do c end, m, t) |- ceval(while b do c end, s, t)",
    ),
]


def bigstep_theory():
    from fiddlehead.lib.state import STATE

    tb = TheoryBuilder("test.bigstep", depends_on=("lang.imp", "lib.bool"))
    tb.relation("ceval", ["Com", STATE, STATE], BIGSTEP)
    return tb.build()


@pytest.fixture(scope="module")
def imp():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.imp", "lib.bool")
    install_theory(engine, bigstep_theory())
    return engine


def test_relation_declares_a_datatype_and_a_checker():
    theory = bigstep_theory()
    (datatype,) = theory.datatypes
    assert datatype.name == "CevalDeriv"
    assert [name for name, _ in datatype.constructors] == [name for name, _ in BIGSTEP]
    seq_fields = dict(datatype.constructors)["E_Seq"]
    assert [str(f) for f in seq_fields][-2:] == ["CevalDeriv", "CevalDeriv"]
    (checker,) = theory.definitions
    assert checker.symbol == "ceval" and len(checker.equations) == len(BIGSTEP)
    assert [r.name for r in theory.relations] == ["ceval"]


def test_relation_rules_are_checked():
    tb = TheoryBuilder("test.bad", depends_on=("lib.nat",))
    with pytest.raises(ValueError, match="conclusion must be a le"):
        tb.relation("le", ["Nat", "Nat"], [("le_bad", "le(n, m) |- n = m")])


def test_ceval_is_deterministic(imp):
    goal = "ceval(d1, c, s, t1) = true, ceval(d2, c, s, t2) = true |- t1 = t2"
    result = prove(parse(goal, imp), imp)
    assert result and result.theorem.axioms == frozenset()


def test_derive_runs_a_program(imp):
    program = "x := 3; y := 0; while x != 0 do y := y + x; x := x - 1 end"
    session = derive(f"ceval({program}, empty, t)", imp, find=["t"])
    session.auto()
    assert session.qed()
    state = session.found["t"]
    assert str(imp.normalize(Fun("lookup", (state, parse_term("1", imp, sort="Nat"))))) == "S(S(S(S(S(S(0))))))"
    assert session.theorem.concl.lhs.args[0] == session.derivation


def test_derive_refuses_a_wrong_result(imp):
    session = derive("ceval(x := 1, empty, empty)", imp)
    with pytest.raises(DerivationError):
        session.auto()


def test_derive_by_rules_with_holes_and_hypotheses(imp):
    session = derive("ceval(d, c, s, t) = true |- ceval(skip; c, s, t)", imp)
    with pytest.raises(DerivationError, match="E_Assign does not conclude"):
        session.rule("E_Assign")
    session.rule("E_Seq")
    assert session.goals[1].startswith("ceval(c, ?m_")
    session.rule("E_Skip")
    assert session.goals == ["ceval(c, s, t)"]
    session.assumption()
    assert session.qed()
    assert str(session.derivation) == "E_Seq(skip, c, s, t, s, E_Skip(s), d)"


def test_derive_proves_side_conditions_from_hypotheses(imp):
    session = derive("eval_b(b, s) = true |- ceval(if b then skip else c end, s, s)", imp)
    with pytest.raises(DerivationError, match="could not prove the condition"):
        session.rule("E_IfFalse")
    session.rule("E_IfTrue").rule("E_Skip")
    assert session.qed()
    session.undo()
    assert session.goals == ["ceval(skip, s, s)"]


def test_rule_variables_can_be_given(imp):
    session = derive("ceval(assign(0, anum(1)); assign(1, anum(2)), empty, t)", imp, find=["t"])
    session.rule("E_Seq", m="put(empty, 0, 1)")
    session.auto()
    assert session.qed()


def test_premises_may_use_earlier_relations():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.nat", "lib.bool")
    tb = TheoryBuilder("test.order", depends_on=("lib.nat", "lib.bool"))
    tb.relation("le", ["Nat", "Nat"], [("le_n", "le(n, n)"), ("le_S", "le(n, m) |- le(n, S(m))")])
    tb.relation("less", ["Nat", "Nat"], [("less_le", "le(S(n), m) |- less(n, m)")])
    install_theory(engine, tb.build())
    session = derive("less(1, 3)", engine).auto()
    assert session.qed()
    assert str(session.derivation) == "less_le(S(0), S(S(S(0))), le_S(S(S(0)), S(S(0)), le_n(S(S(0)))))"
