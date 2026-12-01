"""Notation: parsing and printing with theory-declared syntax."""

import pytest

from fiddlehead import *
from fiddlehead.hoare import HoareError, hoare_logic
from fiddlehead.lang.assertions import aeq, aleq
from fiddlehead.lang.imp import anum, aplus, assign, avar, seq
from fiddlehead.lib import install_library
from fiddlehead.notation import NotationTable, builtin_notations, infix, mixfix, numeral
from fiddlehead.rewrite import term_vars
from fiddlehead.vcg import verify


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list", "lang.assn", "lang.stack")
    declare_program_variables(engine, "x", "y")
    return engine


def roundtrip(text, engine, sort=None):
    term = parse_term(text, engine, sort=sort)
    printed = pretty(term, engine, sort)
    assert parse_term(printed, engine, sort=sort) == term, (text, printed)
    return term, printed


def test_imp_programs(engine):
    x, y = numeral(0), numeral(1)
    term, printed = roundtrip("x := x + 1; y := x", engine)
    assert term == seq(assign(x, aplus(avar(x), anum(numeral(1)))), assign(y, avar(x)))
    assert printed == "x := x + 1; y := x"

    term, printed = roundtrip("while x != a do x := x + 1 end", engine)
    assert term.symbol == "cwhile"
    assert printed == "while x != a do x := x + 1 end"

    _, printed = roundtrip("if (x <= 1) then x := 2 else skip end", engine)
    assert printed == "if x <= 1 then x := 2 else skip end"


def test_assigned_names_become_program_variables(engine):
    term = parse_term("counter := 0", engine)
    number = term.args[0]
    assert pretty(avar(number), engine, "AExp") == "counter"


def test_same_form_different_sorts(engine):
    x, a = numeral(0), V("a", "Nat")
    assert parse_term("x = a", engine, sort="Assn") == aeq(avar(x), anum(a))
    assert parse_term("x <= 1", engine, sort="Assn") == aleq(avar(x), anum(numeral(1)))
    assert parse_term("n + 1", engine) == App("add", V("n", "Nat"), numeral(1))
    assert parse_term("(e : AExp) + 1", engine) == aplus(V("e", "AExp"), anum(numeral(1)))
    assert parse_term("true", engine) == Const("true")
    assert parse_term("true", engine, sort="BExp") == Const("btrue")
    assert pretty(Const("btrue"), engine) == "(true : BExp)"


def test_precedence_and_associativity(engine):
    for text in ["(a ==> b) ==> c", "a ==> b ==> c", "x - y + z * 2", "~(a = b) /\\ c", "xs ++ ys = h :: t"]:
        _, printed = roundtrip(text, engine)
        assert printed == text
    assert pretty(parse_term("(x - y) - z", engine), engine) == "x - y - z"
    assert pretty(parse_term("x - (y - z)", engine), engine) == "x - (y - z)"


def test_every_library_term_round_trips(engine):
    env = get_theorem_environment(engine)
    terms = []
    for rule in engine.rules:
        terms += [rule.lhs, rule.rhs] + [t for pair in rule.conditions for t in pair]
    for lemma in env.lemmas.values():
        terms += [lemma.theorem.lhs, lemma.theorem.rhs]
    for term in terms:
        variables = {v.name: v for v in term_vars(term)}
        printed = pretty(term, engine)
        assert parse_term(printed, engine, vars=variables) == term, printed


def test_unicode(engine):
    ascii_term = parse_term("x = 0 /\\ y <= x ==> x != y", engine, sort="Assn")
    assert parse_term("x = 0 ∧ y ≤ x ⟹ x ≠ y", engine, sort="Assn") == ascii_term
    assert pretty(ascii_term, engine, "Assn", unicode=True) == "x = 0 ∧ y ≤ x ⟹ x ≠ y"
    assert parse("a ∧ b ⊢ a", engine) == parse("a /\\ b |- a", engine)


def test_clauses_print_and_parse_back(engine):
    clause = parse("leq(x, y) = true, x != y |- lt(x, y) = true", engine)
    text = pretty_clause(clause, engine)
    assert text == "x <= y, x != y |- (x < y) = true"
    assert parse(text, engine) == clause


def test_parse_errors(engine):
    with pytest.raises(ParseError, match="Expected 'end', found end of input"):
        parse_term("while x <= 1 do x := 1", engine)
    with pytest.raises(ParseError, match="is a Com, not a formula; use parse_term"):
        parse("x := 1", engine)
    with pytest.raises(ParseError, match="Unknown function symbol 'f'"):
        parse_term("f(x)", engine)


def test_a_theory_declares_its_own_notation():
    table = NotationTable(builtin_notations())
    table.add(infix("<+>", "merge", 60))
    table.add(mixfix("[ _ | _ ]", "pair"))
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    engine.notation = table
    declare_function(engine, "merge", (["Nat", "Nat"], "Nat"))
    declare_function(engine, "pair", (["Nat", "Nat"], "Nat"))
    term, printed = roundtrip("[ a <+> b | c ]", engine)
    assert term == App("pair", App("merge", V("a", "Nat"), V("b", "Nat")), V("c", "Nat"))
    assert printed == "[ a <+> b | c ]"


def test_session_and_failures_use_notation(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.induct("xs", names=["h", "t"])
    session.simp()
    assert "|- rev(rev(h :: t)) = h :: t" in session.show()
    result = prove(parse("add(x, 1) = x", engine), engine)
    assert "Counterexample: x = 0" in render_failure(result)


def test_verify_takes_text(engine):
    hl = hoare_logic(engine)
    triple = verify(engine, "{x = 0} while x <= 0 do x := x + 1 end {x = 1}", invariants=["x <= 1"])
    assert triple.theorem.axioms == frozenset()
    assert hl.show(triple) == "{x = 0} while x <= 0 do x := x + 1 end {x = 1}"

    program = "r := 0; i := 0; while i != b do r := r + a; i := i + 1 end"
    triple = verify(engine, "true", program, "r = a * b", invariants=["r = i * a"])
    assert triple.theorem.axioms == frozenset()

    with pytest.raises(HoareError, match="(?s)verification condition\n  true  ==>  y \\+ 1 = y.*false when y = 0"):
        verify(engine, "{true} x := y + 1 {x = y}")
    with pytest.raises(HoareError, match="1 loop\\(s\\) but 0 invariant"):
        verify(engine, "{true} while true do skip end {true}", invariants=[])
