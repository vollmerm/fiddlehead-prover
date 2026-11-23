"""The untrusted engine produces kernel theorems (fiddlehead.certify).

These tests check that the proof-producing pieces (rule justification,
congruence-closure explanations, AC, sessions) yield genuine kernel
theorems, and that a lying rule proof cannot make the prover succeed.
"""

from dataclasses import replace

import pytest

import fiddlehead.proof as proof_module
from fiddlehead import *
from fiddlehead.certify import TheoremProof, force
from fiddlehead.logic import Eqn, Sequent
from fiddlehead.prover import Fun, TypeVar


def _engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, list_theory())
    return engine


def _nat_fn(engine, name, arity=1):
    nat = TypeConst("Nat")
    register_sort_signature(engine, name, SortSignature((nat,) * arity, nat))
    engine.config.precedence[name] = 5
    return fn(name)


def test_builtin_rules_are_derived_not_assumed():
    engine = make_engine(rules=builtin_rules())
    b = V("b", "Bool")
    for term in (and_(b, b), or_(b, true), if_(b, zero, zero), neq(zero, zero)):
        nf, pf = engine.normalize_pf(term)
        thm = force(pf)
        assert thm.lhs == term and thm.rhs == nf
        assert thm.axioms == frozenset()


def test_bare_rule_for_uninterpreted_symbol_is_a_named_axiom():
    engine = _engine()
    f = _nat_fn(engine, "f")
    x = V("x", "Nat")
    env = get_theorem_environment(engine)
    env.register_rule(Rule(f(x), S(x), name="f-def"), scope="s")
    env.activate_scope("s")
    result = prove(Clause((), eq(f(zero), S(zero))), engine)
    assert result and result.theorem.axioms == frozenset({"f-def"})


def test_nat_theory_needs_no_axioms_and_ac_is_proved():
    engine = _engine()
    x, y, z = V("x", "Nat"), V("y", "Nat"), V("z", "Nat")
    # Solved by AC normalization alone, justified by proved assoc/comm lemmas.
    result = prove(Clause((), eq(add(add(x, y), z), add(z, add(y, x)))), engine)
    assert result and result.theorem.axioms == frozenset()
    assert engine.logic.axioms == {}


def test_congruence_closure_explanations():
    engine = _engine()
    f = _nat_fn(engine, "f")
    a, b, c = V("a", "Nat"), V("b", "Nat"), V("c", "Nat")
    # a = b and f(a) = c give f(b) = c by congruence and transitivity.
    clause = Clause(((a, b), (f(a), c)), eq(f(b), c))
    result = prove(clause, engine)
    assert result
    assert str(result.theorem) == "a = b, f(a) = c |- f(b) = c"
    assert result.theorem.axioms == frozenset()


def test_disequality_used_in_either_orientation():
    engine = _engine()
    a, b = V("a", "Nat"), V("b", "Nat")
    for diseq in ((a, b), (b, a)):
        clause = Clause((), eq(if_(eq(b, a), zero, S(zero)), S(zero)), (diseq,))
        result = prove(clause, engine)
        assert result, diseq
        assert result.theorem.axioms == frozenset()


def test_split_and_case_hypotheses():
    engine = _engine()
    x, y = V("x", "Nat"), V("y", "Nat")
    # if x = y then add(x, 0) = y else true
    goal = if_(eq(x, y), eq(add(x, zero), y), true)
    result = prove(Clause((), goal), engine)
    assert result and result.theorem.hyps == frozenset()
    assert result.theorem.concl == Eqn(goal, true)


def test_conditional_lemma_becomes_conditional_rule():
    engine = _engine()
    env = get_theorem_environment(engine)
    f = _nat_fn(engine, "g")
    x = V("x", "Nat")
    env.register_rule(Rule(f(zero), S(zero), name="g0"), scope="g")
    env.activate_scope("g")
    # x = 0 |- g(x) = S(0)
    lemma = prove(Clause(((x, zero),), eq(f(x), S(zero))), engine)
    assert lemma and len(lemma.theorem.hyps) == 1
    env.register_lemma(Lemma("g-at-zero", lemma.theorem))
    rule = env.register_lemma_rewrite("g-at-zero", scope="cond", orientation="lhs_to_rhs")
    assert rule.conditions == ((x, zero),)
    env.deactivate_scope("g")
    env.activate_scope("cond")
    y = V("y", "Nat")
    # The condition y = 0 is relieved from the clause's assumption.
    result = prove(Clause(((y, zero),), eq(f(y), S(zero))), engine)
    assert result
    assert result.theorem.axioms == frozenset({"g0"})


def test_lying_rule_proof_cannot_prove_anything(monkeypatch):
    """A rule whose attached theorem does not match it is untrusted input:
    the prover may fail, but must not produce a theorem."""

    monkeypatch.setattr(proof_module, "STRICT_REPLAY", False)
    engine = _engine()
    env = get_theorem_environment(engine)
    x = V("x", "Nat")
    h = _nat_fn(engine, "h")
    true_fact = prove(Clause((), eq(add(x, zero), x)), engine, var=x).theorem
    # Claim add(x, x) -> x, "justified" by add(x, 0) = x.
    liar = Rule(add(x, x), x, name="liar", proof=TheoremProof(true_fact))
    env.register_rule(liar, scope="lies")
    env.activate_scope("lies")
    y = V("y", "Nat")
    result = prove(Clause((), eq(add(h(y), h(y)), h(y))), engine)
    assert not result
    assert result.theorem is None
    assert "replay" in (result.reason or "")


def test_lemma_from_another_engine_is_rejected():
    first, second = _engine(), _engine()
    x = V("x", "Nat")
    thm = prove(Clause((), eq(add(x, zero), x)), first, var=x).theorem
    with pytest.raises(ValueError, match="different engine"):
        get_theorem_environment(second).register_lemma(Lemma("l", thm))


def test_session_split_and_induct_many_build_theorems():
    engine = _engine()
    x, y = V("x", "Nat"), V("y", "Nat")
    session = ProofSession(Clause((), if_(eq(x, y), eq(add(x, zero), y), true)), engine)
    session.split()
    while session.goals:
        session.simp()
    assert session.qed()
    assert session.theorem.axioms == frozenset()

    goal = Clause((), eq(add(add(x, y), zero), add(x, y)))
    session = ProofSession(goal, engine)
    session.induct_many([x, y])
    assert len(session.goals) == 4
    while session.goals:
        session.simp()
    assert session.qed()
    assert str(session.theorem) == "|- add(add(x, y), 0) = add(x, y)"


def test_non_structural_definition_needs_axiomatic_flag():
    engine = _engine()
    env = get_theorem_environment(engine)
    nat = TypeConst("Nat")
    loop = fn("loop")
    x = V("x", "Nat")
    with pytest.raises(ValueError, match="axiomatic=True"):
        env.register_recursive_definition(
            "loop", ((loop(x), loop(S(x))),), signature=SortSignature((nat,), nat)
        )
    rules = env.register_recursive_definition(
        "loop2",
        ((fn("loop2")(S(x)), S(fn("loop2")(x))),),
        signature=SortSignature((nat,), nat),
        axiomatic=False,
    )
    assert isinstance(rules[0].proof, TheoremProof)
    assert rules[0].proof.theorem.axioms == frozenset()


def test_int_theory_records_its_axioms():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, int_theory())
    i = V("i", "Int")
    zneg = fn("zneg")
    result = prove(Clause((), eq(zneg(zneg(i)), i)), engine, var=i)
    assert result
    assert "theory.core.int.induction" in result.theorem.axioms
    assert all(a.startswith("theory.core.int.") for a in result.theorem.axioms)
