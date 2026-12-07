"""Disequality hypotheses between constructor terms."""

import pytest

from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.proof import simplify_clause


@pytest.fixture
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "core.list", "lib.nat")
    return engine


@pytest.mark.parametrize(
    "hypothesis, expected",
    [
        ("S(S(i)) = S(S(n))", {"i", "n"}),
        ("x :: xs = x :: ys", {"xs", "ys"}),
        ("S(i) :: xs = S(n) :: xs", {"i", "n"}),
        ("S(i) = 0", None),  # always different
        ("S(i) = S(0)", {"i", "0"}),
        ("x :: xs = y :: ys", {"cons(x, xs)", "cons(y, ys)"}),  # either may differ
    ],
)
def test_shared_constructors_are_removed(engine, hypothesis, expected):
    clause = parse(f"({hypothesis}) = false |- leq(i, k) = true", engine)
    disequalities = simplify_clause(clause, engine).disequalities
    assert [{str(a), str(b)} for a, b in disequalities] == ([expected] if expected else [])


def test_less_or_equal_but_different_is_less(engine):
    result = prove(parse("leq(i, n) = true, (i = n) = false |- lt(i, n) = true", engine), engine)
    assert result.theorem is not None and result.theorem.axioms == frozenset()


def test_equal_sides_are_still_a_contradiction(engine):
    assert prove(parse("(S(i) = S(n)) = false, i = n |- leq(S(k), k) = true", engine), engine)


def test_different_does_not_mean_less(engine):
    assert not prove(parse("(S(i) = S(n)) = false |- lt(i, n) = true", engine), engine)
