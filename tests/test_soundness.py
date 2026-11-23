"""Soundness regressions: false conjectures must never be proved.

Every case here is a statement that is false in the standard model of the
installed theories. The prover may fail on true goals, but it must never
succeed on these, under any combination of waterfall features.
"""

import itertools

import pytest

from fiddlehead import *
from fiddlehead.prover import TypeVar


def _engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, list_theory())
    env = get_theorem_environment(engine)
    a = TypeVar("A")
    lst = TypeConst("List", (a,))
    rev = fn("rev")
    head = V("rev_h")
    tail = V("rev_t", "List")
    env.register_recursive_definition(
        "rev",
        (
            (rev(nil), nil),
            (rev(cons(head, tail)), append(rev(tail), cons(head, nil))),
        ),
        signature=SortSignature((lst,), lst),
    )
    env.activate_scope("definitions")
    return engine


def _false_goals():
    x = V("x", "Nat")
    y = V("y", "Nat")
    xs = V("xs", "List")
    ys = V("ys", "List")
    rev = fn("rev")
    return [
        ("length-zero", Clause((), eq(length(xs), zero)), xs),
        ("add-self", Clause((), eq(add(x, x), x)), x),
        ("rev-id", Clause((), eq(rev(xs), xs)), xs),
        ("append-comm", Clause((), eq(append(xs, ys), append(ys, xs))), xs),
        ("length-append-left", Clause((), eq(length(append(xs, ys)), length(xs))), xs),
        ("add-zero-is-one", Clause((), eq(add(x, zero), S(x))), x),
        # Assumption mentions the induction variable: d = x + x |- d = x.
        ("hyp-mentions-var", Clause(((V("d", "Nat"), add(x, x)),), eq(V("d", "Nat"), x)), x),
        ("hyp-other-var", Clause(((y, S(zero)),), eq(add(x, y), x)), x),
    ]


FEATURES = list(itertools.product([True, False], repeat=2))


@pytest.mark.parametrize("generalize,destructor_elim", FEATURES)
@pytest.mark.parametrize("index", range(len(_false_goals())))
def test_prove_rejects_false_goal(index, generalize, destructor_elim):
    engine = _engine()
    name, clause, var = _false_goals()[index]
    for kwargs in ({"var": var}, {"auto_induction": True}, {}):
        result = prove(
            clause,
            engine,
            generalize=generalize,
            destructor_elim=destructor_elim,
            induction_depth=2,
            **kwargs,
        )
        assert not result, f"{name} proved with {kwargs}"


def _true_goals():
    x = V("x", "Nat")
    y = V("y", "Nat")
    xs = V("xs", "List")
    ys = V("ys", "List")
    return [
        (Clause((), eq(add(x, zero), x)), x),
        (Clause((), eq(length(append(xs, ys)), add(length(xs), length(ys)))), xs),
        (Clause((), eq(add(x, y), add(y, x))), x),
        (Clause(((y, zero),), eq(add(x, y), x)), x),
    ]


@pytest.mark.parametrize("index", range(len(_true_goals())))
def test_proofs_are_axiom_free_kernel_theorems(index):
    engine = _engine()
    clause, var = _true_goals()[index]
    result = prove(clause, engine, var=var, induction_depth=2)
    assert result and result.theorem is not None
    assert result.theorem.axioms == frozenset()
    assert result.theorem.concl.lhs == clause.goal.args[0]
    assert result.theorem.concl.rhs == clause.goal.args[1]


def test_session_induction_ih_respects_assumptions():
    """The IH for H(x) |- G(x) must not be usable when H(x_ih) is unproven."""
    engine = _engine()
    x = V("x", "Nat")
    d = V("d", "Nat")
    session = ProofSession(Clause(((d, add(x, x)),), eq(d, x)), engine)
    try:
        session.induct(x)
    except ValueError:
        return  # refusing is acceptable
    # Base case 0+0 = 0 is genuinely true; the step case must not close.
    session.simp()
    with pytest.raises(ValueError):
        session.simp()
        session.exact()


def test_match_binds_vars_inside_identical_subterms():
    """f(x, x) must not match f(x, a): x is bound to itself at the first slot."""
    from fiddlehead.syntax import match

    x = V("mx")
    a = Const("ma")
    f = fn("mf")
    assert match(f(x, x), f(x, a)) is None
    assert match(f(x, x), f(a, a)) == {x: a}
    assert match(f(x, x), f(x, x)) == {x: x}


def test_assumption_with_free_vars_is_not_schematic():
    """An assumption f(y) = 0 is about the fixed y, not about every y."""
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, list_theory())
    xs = V("xs", "List")
    ys = V("ys", "List")
    clause = Clause(((length(ys), zero),), eq(length(xs), zero))
    assert not prove(clause, engine)
    session = ProofSession(clause, engine)
    with pytest.raises(ValueError):
        session.rewrite_first("H.0")
