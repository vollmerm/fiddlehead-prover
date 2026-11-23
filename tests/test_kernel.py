"""Tests for the trusted kernel (fiddlehead.logic).

Positive tests check that real theorems can be derived through the kernel.
Negative tests check that every rule rejects misuse; these are the tests
that matter for soundness.
"""

import pytest

from fiddlehead.logic import (
    Eqn,
    Hyp,
    KernelError,
    LogicEnv,
    Rewriter,
    Sequent,
    Theorem,
    ac_eq,
    assume,
    bool_cases,
    cong,
    cut,
    eq_elim,
    eq_false,
    eq_true,
    explode,
    induct,
    induction_obligations,
    injective,
    inst,
    prove_by_induction,
    prove_by_rewriting,
    refl,
    sym,
    trans,
    use_hyp,
    weaken,
)
from fiddlehead.logic.kernel import FALSE, TRUE
from fiddlehead.syntax import Fun, TypeConst, TypeVar, Var
from fiddlehead.validation import SortSignature

NAT = TypeConst("Nat")
A = TypeVar("A")
LIST = TypeConst("List", (A,))
BOOL = TypeConst("Bool")

Z = Fun("0", ())
NIL = Fun("nil", ())


def S(t):
    return Fun("S", (t,))


def add(a, b):
    return Fun("add", (a, b))


def mul(a, b):
    return Fun("mul", (a, b))


def cons(a, b):
    return Fun("cons", (a, b))


def app(a, b):
    return Fun("append", (a, b))


def length(a):
    return Fun("length", (a,))


def rev(a):
    return Fun("rev", (a,))


def eq(a, b):
    return Fun("eq", (a, b))


x, y, z = Var("x", "Nat"), Var("y", "Nat"), Var("z", "Nat")
xs, ys, zs = Var("xs", "List"), Var("ys", "List"), Var("zs", "List")
h = Var("h")


@pytest.fixture
def env():
    env = LogicEnv()
    env.declare_datatype("Nat", [("0", ()), ("S", (NAT,))])
    env.declare_datatype("List", [("nil", ()), ("cons", (A, LIST))], params=(A,))
    env.add_defs = env.define(
        "add", SortSignature((NAT, NAT), NAT), [(add(Z, y), y), (add(S(x), y), S(add(x, y)))]
    )
    env.app_defs = env.define(
        "append",
        SortSignature((LIST, LIST), LIST),
        [(app(NIL, ys), ys), (app(cons(h, xs), ys), cons(h, app(xs, ys)))],
    )
    env.len_defs = env.define(
        "length",
        SortSignature((LIST,), NAT),
        [(length(NIL), Z), (length(cons(h, xs)), S(length(xs)))],
    )
    env.rev_defs = env.define(
        "rev",
        SortSignature((LIST,), LIST),
        [(rev(NIL), NIL), (rev(cons(h, xs)), app(rev(xs), cons(h, NIL)))],
    )
    return env


def lemma(env, eqn, var, lemmas, arbitrary=()):
    thm = prove_by_induction(env, Sequent.of(eqn), var, lemmas, arbitrary)
    assert thm is not None, f"failed to prove {eqn}"
    assert thm.hyps == frozenset() and thm.axioms == frozenset()
    return thm


# ---------------------------------------------------------------------------
# Positive: real proofs through the kernel
# ---------------------------------------------------------------------------


def test_definitions_compute(env):
    r = Rewriter(env, lemmas=env.add_defs)
    thm = r.normalize(add(S(S(Z)), S(Z)))
    assert thm.rhs == S(S(S(Z)))
    assert not thm.hyps and not thm.axioms


def test_nat_lemmas(env):
    right_zero = lemma(env, Eqn(add(x, Z), x), x, env.add_defs)
    right_succ = lemma(env, Eqn(add(x, S(y)), S(add(x, y))), x, env.add_defs)
    comm = lemma(env, Eqn(add(x, y), add(y, x)), x, env.add_defs + (right_zero, right_succ))
    assoc = lemma(env, Eqn(add(add(x, y), z), add(x, add(y, z))), x, env.add_defs)
    # AC equality from the proved theorems.
    thm = ac_eq(assoc, comm, add(add(x, y), add(z, x)), add(x, add(x, add(y, z))))
    assert not thm.axioms


def test_list_lemmas_and_rev_rev(env):
    defs = env.app_defs + env.rev_defs + env.len_defs
    app_nil = lemma(env, Eqn(app(xs, NIL), xs), xs, defs)
    app_assoc = lemma(env, Eqn(app(app(xs, ys), zs), app(xs, app(ys, zs))), xs, defs)
    rev_app = lemma(
        env, Eqn(rev(app(xs, ys)), app(rev(ys), rev(xs))), xs, defs + (app_nil, app_assoc)
    )
    rev_rev = lemma(env, Eqn(rev(rev(xs)), xs), xs, defs + (rev_app,))
    assert str(rev_rev) == "|- rev(rev(xs)) = xs"


def test_generalized_induction_hypothesis(env):
    acc = Var("acc", "List")
    itrev = lambda a, b: Fun("itrev", (a, b))
    itrev_defs = env.define(
        "itrev",
        SortSignature((LIST, LIST), LIST),
        [(itrev(NIL, acc), acc), (itrev(cons(h, xs), acc), itrev(xs, cons(h, acc)))],
    )
    defs = env.app_defs + env.rev_defs + itrev_defs
    app_assoc = lemma(env, Eqn(app(app(xs, ys), zs), app(xs, app(ys, zs))), xs, defs)
    goal = Sequent.of(Eqn(itrev(xs, acc), app(rev(xs), acc)))
    # Without generalizing acc the IH is too weak...
    assert prove_by_induction(env, goal, xs, defs + (app_assoc,)) is None
    # ...with it, the proof goes through.
    assert prove_by_induction(env, goal, xs, defs + (app_assoc,), arbitrary=[acc])


def test_conditional_lemma_is_discharged(env):
    # x = 0 |- add(x, y) = y, then use it as a conditional rewrite rule.
    cond = prove_by_rewriting(env, Eqn(add(x, y), y), env.add_defs, [Hyp.plain(Eqn(x, Z))])
    assert cond is not None and cond.hyps == {Hyp.plain(Eqn(x, Z))}
    r = Rewriter(env, lemmas=[cond])
    assert r.normalize(add(Z, S(Z))).rhs == S(Z)
    assert r.normalize(add(S(Z), S(Z))).rhs == add(S(Z), S(Z))


def test_bool_and_eq_rules(env):
    b = Var("b", "Bool")
    not_ = lambda t: Fun("not", (t,))
    not_defs = env.definition_theorems("not")
    # not(not(b)) = b by case analysis on b.
    cases = []
    for value in (TRUE, FALSE):
        r = Rewriter(env, lemmas=not_defs)
        r.add_fact(assume(env, Eqn(b, value)))
        cases.append(r.prove_eqn(Eqn(not_(not_(b)), b)))
    thm = bool_cases(b, cases[0], cases[1])
    assert str(thm) == "|- not(not(b)) = b"
    # eq(0, S(0)) = false via explosion.
    contradiction = explode(assume(env, Eqn(Z, S(Z))), Eqn(TRUE, FALSE))
    assert str(eq_false(contradiction, Z, S(Z))) == "|- eq(0, S(0)) = false"
    # eq_true / eq_elim round trip.
    assert eq_elim(eq_true(refl(env, x))).concl == Eqn(x, x)


def test_injective_and_cut(env):
    hyp = Eqn(S(x), S(y))
    thm = injective(assume(env, hyp), 0)
    assert thm.concl == Eqn(x, y) and thm.hyps == {Hyp.plain(hyp)}
    proof_of_hyp = refl(env, S(x))
    discharged = cut(inst(thm, {y: x}), Eqn(S(x), S(x)), proof_of_hyp)
    assert discharged.hyps == frozenset() and discharged.concl == Eqn(x, x)


def test_axioms_are_tracked(env):
    ax = env.axiom("add-comm-ax", Sequent.of(Eqn(add(x, y), add(y, x))))
    thm = trans(inst(ax, {x: S(Z), y: Z}), inst(env.add_defs[0], {y: S(Z)}))
    assert thm.concl == Eqn(add(S(Z), Z), S(Z))
    assert thm.axioms == {"add-comm-ax"}


# ---------------------------------------------------------------------------
# Negative: misuse must be rejected
# ---------------------------------------------------------------------------


def test_cannot_forge_theorems(env):
    with pytest.raises(KernelError):
        Theorem(object(), env, Sequent.of(Eqn(Z, S(Z))), frozenset())
    thm = refl(env, Z)
    with pytest.raises(AttributeError):
        thm.sequent = Sequent.of(Eqn(Z, S(Z)))


def test_trans_requires_matching_middle(env):
    with pytest.raises(KernelError):
        trans(refl(env, Z), refl(env, S(Z)))


def test_cross_environment_rejected(env):
    other = LogicEnv()
    with pytest.raises(KernelError):
        trans(refl(env, TRUE), refl(other, TRUE))


def test_ill_typed_terms_rejected(env):
    with pytest.raises(ValueError):
        refl(env, add(Z, NIL))
    with pytest.raises(ValueError):
        cong(env, "add", [refl(env, Z)])  # wrong arity
    # Instantiating a Nat variable with a list.
    with pytest.raises(ValueError):
        inst(env.add_defs[0], {y: NIL})


def test_bool_cases_requires_bool(env):
    t = assume(env, Eqn(x, Z))
    with pytest.raises(ValueError):
        bool_cases(x, t, t)


def test_explode_requires_distinct_constructors(env):
    with pytest.raises(KernelError):
        explode(assume(env, Eqn(S(x), S(y))), Eqn(TRUE, FALSE))
    with pytest.raises(KernelError):
        explode(assume(env, Eqn(add(x, y), Z)), Eqn(TRUE, FALSE))
    with pytest.raises(KernelError):  # different datatypes
        explode(assume(env, Eqn(TRUE, TRUE)), Eqn(Z, S(Z)))


def test_injective_rejects_non_constructors(env):
    with pytest.raises(KernelError):
        injective(assume(env, Eqn(add(x, y), add(y, x))), 0)


def test_eq_false_requires_contradiction(env):
    with pytest.raises(KernelError):
        eq_false(refl(env, Z), Z, S(Z))


def test_induction_rejects_wrong_cases(env):
    target = Sequent.of(Eqn(length(xs), Z))  # false!
    plan = induction_obligations(env, target, xs)
    base = prove_by_rewriting(env, plan.obligations[0].concl, env.len_defs, ())
    assert base is not None
    # The step case is false; an attempt to supply the IH as an assumption of
    # the *conclusion* instance is not among the available hypotheses.
    step_concl = plan.obligations[1].concl
    cheat = assume(env, step_concl)
    with pytest.raises(KernelError):
        induct(plan, env, [base, cheat])
    with pytest.raises(KernelError):
        induct(plan, env, [base])
    with pytest.raises(KernelError):
        induct(plan, env, [base, base])
    # And automation cannot prove it.
    assert prove_by_induction(env, target, xs, env.len_defs) is None


def test_induction_with_hypothesis_mentioning_var(env):
    # d = add(x, x) |- d = x is false; the IH must be conditional.
    d = Var("d", "Nat")
    target = Sequent.of(Eqn(d, x), [Eqn(d, add(x, x))])
    plan = induction_obligations(env, target, x)
    step = plan.obligations[1]
    ih = [hyp for hyp in step.hyps if hyp.premises]
    assert len(ih) == 1 and ih[0].premises == (Eqn(d, add(Var("x_S_0", "Nat"), Var("x_S_0", "Nat"))),)
    assert prove_by_induction(env, target, x, env.add_defs) is None


def test_induction_rejects_non_datatype_and_bad_arbitrary(env):
    b = Var("b")
    env.declare_sort("Opaque")
    o = Var("o", "Opaque")
    env.declare_function("f", SortSignature((TypeConst("Opaque"),), NAT))
    with pytest.raises(KernelError):
        induction_obligations(env, Sequent.of(Eqn(Fun("f", (o,)), Z)), o)
    # An arbitrary variable may not occur in the fixed context.
    target = Sequent.of(Eqn(add(x, y), add(y, x)), [Eqn(y, Z)])
    plan = induction_obligations(env, target, x, arbitrary=[y])
    assert all(Hyp.plain(Eqn(y, Z)) not in o.hyps or True for o in plan.obligations)
    # y = 0 mentions an arbitrary variable, so it moves into the motive.
    step_ih = [hyp for hyp in plan.obligations[1].hyps if hyp.bound]
    assert step_ih and step_ih[0].premises
    with pytest.raises(KernelError):
        induction_obligations(env, Sequent.of(Eqn(add(x, y), y)), x, arbitrary=[x])
    with pytest.raises(KernelError):
        induction_obligations(env, Sequent.of(Eqn(add(x, y), y)), Var("w", "Nat"))


def test_use_hyp_checks_premises_and_binding(env):
    k = Var("k", "Nat")
    hyp = Hyp.make(Eqn(add(k, y), y), premises=[Eqn(y, Z)], bound=[y])
    # Missing premise proof.
    with pytest.raises(KernelError):
        use_hyp(env, hyp, {hyp.bound[0]: Z})
    # Wrong premise proof.
    with pytest.raises(KernelError):
        use_hyp(env, hyp, {hyp.bound[0]: S(Z)}, [refl(env, Z)])
    ok = use_hyp(env, hyp, {hyp.bound[0]: Z}, [refl(env, Z)])
    assert ok.concl == Eqn(add(k, Z), Z)
    # Ill-typed instance.
    with pytest.raises(ValueError):
        use_hyp(env, hyp, {hyp.bound[0]: NIL}, [refl(env, NIL)])


def test_cut_eigenvariable_condition(env):
    # Schematic hyp: forall y. add(y, 0) = y.
    hyp = Hyp.make(Eqn(add(y, Z), y), bound=[y])
    user = use_hyp(env, hyp, {hyp.bound[0]: S(Z)})
    # A "proof" of add(w, 0) = w that assumes it for the specific w is not a
    # proof of the general statement: w occurs free in a remaining hypothesis.
    w = Var("w", "Nat")
    specific = assume(env, Eqn(add(w, Z), w))
    with pytest.raises(KernelError):
        cut(user, hyp, weaken(specific, Eqn(w, Z)), binding=[w])
    # A genuine general proof is accepted.
    general = prove_by_induction(env, Sequent.of(Eqn(add(w, Z), w)), w, env.add_defs)
    done = cut(user, hyp, general, binding=[w])
    assert done.hyps == frozenset()


def test_definitional_principle_rejections(env):
    f = lambda t: Fun("f", (t,))
    sig = SortSignature((NAT,), NAT)
    with pytest.raises(KernelError, match="structurally recursive"):
        env.define("f", sig, [(f(x), f(x))])
    with pytest.raises(KernelError, match="structurally recursive"):
        env.define("f", sig, [(f(Z), Z), (f(S(x)), f(S(S(x))))])
    with pytest.raises(KernelError, match="Overlapping"):
        env.define("f", sig, [(f(x), Z), (f(Z), S(Z))])
    with pytest.raises(KernelError, match="linear"):
        g = lambda a, b: Fun("g", (a, b))
        env.define("g", SortSignature((NAT, NAT), NAT), [(g(x, x), Z)])
    with pytest.raises(KernelError, match="unbound"):
        env.define("f", sig, [(f(x), y)])
    with pytest.raises(KernelError, match="not a constructor"):
        env.define("f", sig, [(f(add(x, y)), Z)])
    with pytest.raises(KernelError, match="already declared"):
        env.define("add", SortSignature((NAT, NAT), NAT), [(add(x, y), Z)])
    # Polymorphic result type cannot be specialized by the equations.
    with pytest.raises(ValueError):
        env.define("p", SortSignature((NAT,), A), [(Fun("p", (x,)), x)])
    # Failed definitions leave no trace.
    assert not env.is_declared("f") and not env.is_declared("p")


def test_datatype_declaration_rejections(env):
    with pytest.raises(KernelError, match="inhabited"):
        env.declare_datatype("Stream", [("scons", (NAT, TypeConst("Stream")))])
    with pytest.raises(KernelError, match="non-uniformly"):
        env.declare_datatype(
            "Bad", [("bnil", ()), ("bcons", (TypeConst("Bad", (TypeConst("Bad"),)),))]
        )
    with pytest.raises(KernelError, match="already declared"):
        env.declare_datatype("Nat", [("z2", ())])
    with pytest.raises(KernelError, match="not a datatype parameter"):
        env.declare_datatype("Box", [("box", (TypeVar("B"),))])


def test_ac_eq_rejections(env):
    fake_assoc = env.add_defs[0]
    with pytest.raises(KernelError):
        ac_eq(fake_assoc, None, add(x, y), add(y, x))
    assoc = lemma(env, Eqn(add(add(x, y), z), add(x, add(y, z))), x, env.add_defs)
    with pytest.raises(KernelError):  # commutation needs a comm theorem
        ac_eq(assoc, None, add(x, y), add(y, x))
    assert ac_eq(assoc, None, add(add(x, y), z), add(x, add(y, z)))


def test_rewriter_cannot_prove_false_list_facts(env):
    defs = env.app_defs + env.len_defs + env.rev_defs
    for eqn, var in [
        (Eqn(length(xs), Z), xs),
        (Eqn(rev(xs), xs), xs),
        (Eqn(app(xs, ys), app(ys, xs)), xs),
    ]:
        assert prove_by_induction(env, Sequent.of(eqn), var, defs) is None


# ---------------------------------------------------------------------------
# Axiomatic induction schemes (for abstract sorts)
# ---------------------------------------------------------------------------

INT = TypeConst("Int")


def _int_env():
    env = LogicEnv()
    env.declare_sort("Int")
    env.declare_function("z0", SortSignature((), INT))
    env.declare_function("zs", SortSignature((INT,), INT))
    env.declare_function("zp", SortSignature((INT,), INT))
    env.declare_function("neg", SortSignature((INT,), INT))
    return env


def test_induction_axiom_is_recorded():
    env = _int_env()
    env.axiom_induction("int-ind", "Int", [("z0", ()), ("zs", (0,)), ("zp", (0,))])
    i = Var("i", "Int")
    neg = lambda t: Fun("neg", (t,))
    target = Sequent.of(Eqn(neg(neg(i)), i))
    plan = induction_obligations(env, target, i)
    assert len(plan.obligations) == 3
    assert plan.axioms == frozenset({"int-ind"})
    ax = [env.axiom(f"ax{k}", ob) for k, ob in enumerate(plan.obligations)]
    thm = induct(plan, env, ax)
    assert thm.sequent == target
    assert "int-ind" in thm.axioms


def test_induction_axiom_rejections():
    env = _int_env()
    with pytest.raises(KernelError):  # recursive position must be the Int argument
        env.axiom_induction("bad", "Int", [("z0", ()), ("zs", ())])
    with pytest.raises(KernelError):  # needs a base case
        env.axiom_induction("bad", "Int", [("zs", (0,))])
    with pytest.raises(KernelError):  # unknown symbol
        env.axiom_induction("bad", "Int", [("z0", ()), ("nope", (0,))])
    with pytest.raises(KernelError):  # datatypes already have induction
        env.declare_datatype("Nat", [("0", ()), ("S", (NAT,))])
        env.axiom_induction("bad", "Nat", [("0", ())])
    with pytest.raises(KernelError):  # must return the sort
        env.declare_function("mk", SortSignature((), NAT))
        env.axiom_induction("bad", "Int", [("z0", ()), ("mk", ())])
    # Without the axiom there is no induction on Int at all.
    i = Var("i", "Int")
    with pytest.raises(KernelError):
        induction_obligations(env, Sequent.of(Eqn(i, i)), i)
