"""Lemmas about functions that simplification always unfolds."""

import pytest

from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.syntax import Var
from fiddlehead.theory import Lemma, get_theorem_environment


@pytest.fixture
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "core.list", "lib.nat")
    return engine


def add_lemma(engine, name, text):
    env = get_theorem_environment(engine)
    theorem = prove(parse(text, engine), engine).theorem
    assert theorem is not None
    env.register_lemma(Lemma(name, theorem))
    env.register_lemma_rewrite(name)
    env.activate_scope("lemmas")
    return env.named_rules


LESS = "leq(i, n) = true, (i = n) = false |- lt(i, n) = true"


def test_a_lemma_about_less_than_is_used(engine):
    goal = "leq(a, b) = true, (a = b) = false, lt(a, b) = false |- (0 = S(k)) = true"
    assert not prove(parse(goal, engine), engine, auto_induction=False)
    rules = add_lemma(engine, "less", LESS)
    assert str(rules["lemma-less"].rule.lhs) == "lt(i, n)"
    assert str(rules["lemma-less-unfolded"].rule.lhs) == "leq(S(i), n)"
    result = prove(parse(goal, engine), engine, auto_induction=False)
    assert result.theorem is not None and result.theorem.axioms == frozenset()


def test_the_lemma_as_stated_still_rewrites(engine):
    add_lemma(engine, "less", LESS)
    session = ProofSession(
        parse("leq(a, b) = true, (a = b) = false |- lt(a, b) = true", engine), engine
    )
    session.rewrite_first("lemma-less")
    assert "a < b" not in session.show()


def test_definitions_inside_the_left_side(engine):
    env = get_theorem_environment(engine)
    n = Var("n", "Nat")
    twice = fn("twice")
    nat = TypeConst("Nat")
    env.define("twice", SortSignature((nat,), nat), [(twice(n), add(n, n))])
    env.activate_scope("definitions")
    rules = add_lemma(engine, "leq-twice", "leq(m, twice(m)) = true")
    assert str(rules["lemma-leq-twice-unfolded"].rule.lhs) == "leq(m, add(m, m))"


def test_other_lemmas_get_one_rule(engine):
    rules = add_lemma(engine, "again", "length(xs ++ ys) = length(xs) + length(ys)")
    assert "lemma-again" in rules and "lemma-again-unfolded" not in rules
