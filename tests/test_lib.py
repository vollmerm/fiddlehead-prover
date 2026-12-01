"""The kernel-checked library, IMP, assertions, and Hoare logic."""

import pytest

from fiddlehead import *
from fiddlehead.hoare import HoareError, Triple, hoare_logic, triple_sequent
from fiddlehead.lang.assertions import aand, aeq, aleq, anot, atrue, holds
from fiddlehead.lang.imp import (
    aminus,
    anum,
    aplus,
    assign,
    atimes,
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
from fiddlehead.rewrite import term_vars
from fiddlehead.vcg import verify


def num(k):
    term = zero
    for _ in range(k):
        term = S(term)
    return term


X, Y, T = num(0), num(1), num(2)
R, I, Q = num(2), num(3), num(4)
ONE = anum(num(1))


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


def _counting_loop(cond, body):
    """``r := 0; i := 0; while cond do body`` and the loop itself."""

    loop = cwhile(cond, body)
    return seq(assign(R, anum(zero)), seq(assign(I, anum(zero)), loop)), loop


def test_verify_multiplication_by_repeated_addition(engine):
    a, b = V("a", "Nat"), V("b", "Nat")
    body = seq(assign(R, aplus(avar(R), anum(a))), assign(I, aplus(avar(I), ONE)))
    program, loop = _counting_loop(bnot(beq(avar(I), anum(b))), body)
    invariant = aeq(avar(R), atimes(avar(I), anum(a)))
    triple = verify(engine, atrue, program, aeq(avar(R), atimes(anum(a), anum(b))), {loop: invariant})
    assert triple.theorem.axioms == frozenset()
    with pytest.raises(HoareError, match="verification condition"):
        verify(engine, atrue, program, aeq(avar(R), atimes(anum(a), aplus(anum(b), ONE))), {loop: invariant})


def test_verify_sum_of_first_n(engine):
    # i := i + 1; r := r + i   computes r = 1 + ... + b, i.e. 2r = b(b + 1).
    b = V("b", "Nat")
    body = seq(assign(I, aplus(avar(I), ONE)), assign(R, aplus(avar(R), avar(I))))
    program, loop = _counting_loop(bnot(beq(avar(I), anum(b))), body)
    invariant = aeq(aplus(avar(R), avar(R)), atimes(avar(I), aplus(avar(I), ONE)))
    post = aeq(aplus(avar(R), avar(R)), atimes(anum(b), aplus(anum(b), ONE)))
    triple = verify(engine, atrue, program, post, {loop: invariant})
    assert triple.theorem.axioms == frozenset()
    with pytest.raises(HoareError, match="verification condition"):
        verify(engine, atrue, program, aeq(avar(R), atimes(anum(b), aplus(anum(b), ONE))), {loop: invariant})


def test_verify_division_by_repeated_subtraction(engine):
    a, b = V("a", "Nat"), V("b", "Nat")
    body = seq(assign(R, aminus(avar(R), anum(b))), assign(Q, aplus(avar(Q), ONE)))
    loop = cwhile(ble(anum(b), avar(R)), body)
    program = seq(assign(Q, anum(zero)), seq(assign(R, anum(a)), loop))
    divides = aeq(anum(a), aplus(atimes(avar(Q), anum(b)), avar(R)))
    invariant = aand(aleq(ONE, anum(b)), divides)
    post = aand(divides, anot(aleq(anum(b), avar(R))))
    triple = verify(engine, aleq(ONE, anum(b)), program, post, {loop: invariant})
    assert triple.theorem.axioms == frozenset()
    with pytest.raises(HoareError, match="verification condition"):
        wrong = aand(divides, anot(aleq(avar(R), anum(b))))
        verify(engine, aleq(ONE, anum(b)), program, wrong, {loop: invariant})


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


def test_case_analysis_on_a_stuck_term(engine):
    # leq(t, 0) is stuck on t; for t = lookup(s, 0) the prover generalizes
    # the term, then splits on it.
    for text in (
        "leq(v, 1) = true, leq(v, 0) = false |- v = 1",
        "leq(lookup(s, 0), 1) = true, leq(lookup(s, 0), 0) = false |- lookup(s, 0) = 1",
    ):
        result = prove(parse(text, engine), engine)
        assert result and result.theorem.axioms == frozenset(), text


def test_loop_exit_needs_case_analysis(engine):
    # {x = 0} while x <= 0 do x := x + 1 {x = 1}, with invariant x <= 1.
    loop = cwhile(ble(avar(X), anum(zero)), assign(X, aplus(avar(X), ONE)))
    triple = verify(engine, aeq(avar(X), anum(zero)), loop, aeq(avar(X), ONE), {loop: aleq(avar(X), ONE)})
    assert triple.theorem.axioms == frozenset()


def test_library_lemmas_do_not_depend_on_declared_variables():
    from fiddlehead.lib.bool import bool_lib
    from fiddlehead.lib.list import list_lib

    V("h", "Nat"), V("x", "Nat")
    lemmas = {l.name: l for th in (list_lib(), bool_lib()) for l in th.lemmas}
    for name in ("snoc-append", "if-same-cond"):
        sorts = {v.sort for v in term_vars(lemmas[name].clause.goal)}
        assert "Nat" not in sorts, name


def test_semantics_by_induction_on_fuel(engine):
    # A loop whose body is skip never changes the state.
    n = V("n", "Nat")
    text = "halts(n, cwhile(b, skip), s) = true |- exec_s(n, cwhile(b, skip), s) = s"
    goal = parse(text, engine, vars={"n": n})
    assert prove(goal, engine, var=n).theorem.axioms == frozenset()

    session = ProofSession(goal, engine)
    session.induct("n", names=["k"])
    session.simp()  # base case: halts(0, ...) = false contradicts the assumption
    assert len(session.goals) == 1
    session.simp()
    session.cases("k", names=["m"])
    session.auto()
    session.auto()
    assert session.qed()
    assert session.theorem.axioms == frozenset()


def test_compiler_correctness():
    from fiddlehead.lang.stack import compile_a, run, stack_theory

    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.stack")
    env = get_theorem_environment(engine)
    thm = env.lemmas["compile-correct"].theorem
    assert str(thm) == "|- run(compile_a(a), stk, s) = cons(eval_a(a, s), stk)"
    assert thm.axioms == frozenset() and engine.logic.axioms == {}

    expr = aminus(atimes(avar(X), anum(num(3))), anum(num(2)))  # x * 3 - 2 at x = 4
    state = fn("put")(Const("empty"), X, num(4))
    assert normalize(run(compile_a(expr), nil, state), engine) == cons(num(10), nil)
    assert not prove(parse("run(compile_a(a), stk, s) = cons(eval_a(a, s), nil)", engine), engine)


def test_buggy_compiler_is_rejected():
    from dataclasses import replace

    from fiddlehead.lang import stack

    # Compile aminus(a1, a2) with its operands swapped.
    theory = stack.stack_theory()
    a1, a2 = V("stk_a1", "AExp"), V("stk_a2", "AExp")
    bad = append(stack.compile_a(a2), append(stack.compile_a(a1), cons(stack.isub, nil)))
    definitions = tuple(
        replace(
            decl,
            equations=tuple((lhs, bad, eq_name) if eq_name == "compile-aminus" else (lhs, rhs, eq_name)
                            for lhs, rhs, eq_name in decl.equations),
        )
        for decl in theory.definitions
    )
    assert definitions != theory.definitions
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.imp", "lib.list")
    with pytest.raises(ValueError, match="compile-correct"):
        install_theory(engine, replace(theory, definitions=definitions))
