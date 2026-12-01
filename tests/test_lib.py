"""The kernel-checked library, IMP, assertions, and Hoare logic."""

import pytest

from fiddlehead import *
from fiddlehead.hoare import HoareError, Triple, hoare_logic, triple_sequent
from fiddlehead.lang.assertions import aand, aeq, aleq, atrue, holds
from fiddlehead.lang.imp import (
    anum,
    aplus,
    assign,
    avar,
    beq,
    ble,
    bnot,
    cif,
    cwhile,
    determinism,
    exec_,
    seq,
)
from fiddlehead.lib import install_library
from fiddlehead.vcg import verify


def num(k):
    term = zero
    for _ in range(k):
        term = S(term)
    return term


X, Y, T = num(0), num(1), num(2)


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list", "lang.assn")
    return engine


def test_library_lemmas_are_axiom_free(engine):
    env = get_theorem_environment(engine)
    for name in ("mul-comm", "leq-trans", "rev-rev", "lookup-put-other", "exec-mono", "holds-subst"):
        assert env.lemmas[name].theorem.axioms == frozenset(), name
    assert engine.logic.axioms == {}


def test_arithmetic_and_lists_normalize(engine):
    x, y = V("x", "Nat"), V("y", "Nat")
    square = parse("mul(add(x, y), add(x, y)) = add(add(mul(x, x), mul(y, y)), mul(2, mul(x, y)))", engine)
    assert prove(square, engine).theorem.axioms == frozenset()
    assert prove(parse("length(rev(append(xs, ys))) = add(length(ys), length(xs))", engine), engine)


def test_imp_semantics_runs_programs(engine):
    # x := 3; y := x + x
    program = seq(assign(X, anum(num(3))), assign(Y, aplus(avar(X), avar(X))))
    result = normalize(exec_(num(5), program, Const("empty")), engine)
    assert str(result) == "some(put(put(empty, 0, S(S(S(0)))), S(0), S(S(S(S(S(S(0))))))))"
    # Not enough fuel: none.
    assert normalize(exec_(num(1), program, Const("empty")), engine) == Const("none")


def test_determinism(engine):
    thm = determinism(engine)
    assert thm.axioms == frozenset()
    assert len(thm.hyps) == 2
    assert str(thm.concl) == "exec_s(n, c, s) = exec_s(m, c, s)"


def test_verify_swap_max_and_loop(engine):
    a, b = V("a", "Nat"), V("b", "Nat")
    swap = seq(assign(T, avar(X)), seq(assign(X, avar(Y)), assign(Y, avar(T))))
    triple = verify(
        engine,
        aand(aeq(avar(X), anum(a)), aeq(avar(Y), anum(b))),
        swap,
        aand(aeq(avar(X), anum(b)), aeq(avar(Y), anum(a))),
    )
    assert triple.theorem.axioms == frozenset()
    expected = triple_sequent(triple.pre, triple.cmd, triple.post)
    assert triple.theorem.concl == expected.concl and triple.theorem.hyps <= expected.hyps

    maximum = cif(ble(avar(X), avar(Y)), assign(T, avar(Y)), assign(T, avar(X)))
    triple = verify(engine, atrue, maximum, aand(aleq(avar(X), avar(T)), aleq(avar(Y), avar(T))))
    assert triple.theorem.axioms == frozenset()

    loop = cwhile(bnot(beq(avar(X), anum(a))), assign(X, aplus(avar(X), anum(num(1)))))
    count = seq(assign(X, anum(zero)), loop)
    triple = verify(engine, atrue, count, aeq(avar(X), anum(a)), {loop: atrue})
    assert triple.theorem.axioms == frozenset()


def test_wrong_specification_is_rejected(engine):
    maximum = cif(ble(avar(X), avar(Y)), assign(T, avar(Y)), assign(T, avar(X)))
    with pytest.raises(HoareError, match="verification condition"):
        verify(engine, atrue, maximum, aleq(avar(T), avar(X)))
    loop = cwhile(bnot(beq(avar(X), anum(num(3)))), assign(X, aplus(avar(X), anum(num(1)))))
    with pytest.raises(HoareError, match="No invariant"):
        verify(engine, atrue, loop, atrue)


def test_rules_check_their_premises(engine):
    hl = hoare_logic(engine)
    first = hl.assign(atrue, X, anum(zero))
    second = hl.assign(aeq(avar(X), anum(zero)), Y, anum(zero))
    with pytest.raises(HoareError, match="seq"):
        hl.seq(first, second)
    # A Triple must carry a theorem of exactly its statement.
    with pytest.raises(ValueError):
        Triple(atrue, assign(X, anum(zero)), aeq(avar(X), anum(num(1))), first.theorem)
