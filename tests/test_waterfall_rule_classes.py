from __future__ import annotations

from fiddlehead.prover import (
    App,
    Clause,
    Const,
    ProofSession,
    Rule,
    RuleClass,
    SortSignature,
    TypeConst,
    V,
    append,
    builtin_rules,
    eq,
    forward_chaining_rule_class,
    get_induction_scheme,
    get_theorem_environment,
    install_theory,
    list_theory,
    make_engine,
    nat_theory,
    normalize,
    prove,
    register_sort_signature,
    render_proof_trace,
    render_waterfall_trace,
    reset_var_interner,
)


def test_forward_chaining_rules_are_not_implicit_rewrites() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory(), activate_scopes=True)
    theory = get_theorem_environment(engine)

    x = V("x", "Nat")
    zero = Const("0")
    register_sort_signature(engine, "id_nat", SortSignature((TypeConst("Nat"),), TypeConst("Nat")))

    fc_name = theory.register_rule(
        Rule(App("id_nat", x), x),
        scope="fc_scope",
        label="id-nat-fc",
        rule_classes=(forward_chaining_rule_class(),),
    )

    assert theory.get_named_rule_classes(fc_name) == (forward_chaining_rule_class(),)
    assert fc_name in theory.list_named_rules(rule_class=RuleClass.FORWARD_CHAINING)
    assert fc_name not in theory.list_named_rules(rule_class=RuleClass.REWRITE)

    theory.activate_scope("fc_scope")
    assert str(normalize(App("id_nat", zero), engine)) == "id_nat(0)"

    session = ProofSession(Clause((), App("eq", zero, zero)), engine)
    assert fc_name in session.list_rules(rule_class=RuleClass.FORWARD_CHAINING)
    assert fc_name not in session.list_rules(rule_class=RuleClass.REWRITE)


def test_waterfall_uses_forward_chaining_rules() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory(), activate_scopes=True)
    theory = get_theorem_environment(engine)

    x = V("x", "Nat")
    zero = Const("0")
    register_sort_signature(engine, "id_nat", SortSignature((TypeConst("Nat"),), TypeConst("Nat")))

    theory.register_rule(
        Rule(App("id_nat", x), x),
        scope="fc_scope",
        label="id-nat-fc",
        rule_classes=(forward_chaining_rule_class(),),
    )
    theory.activate_scope("fc_scope")

    goal = Clause((), eq(App("id_nat", zero), zero))

    assert prove(goal, engine, depth=4)

    ok = prove(goal, engine, depth=4)
    assert ok

    rendered = render_waterfall_trace(ok.trace)
    assert "forward-chain" in rendered
    assert "simplify" in rendered


def test_forward_chaining_proof_yields_theorem() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory(), activate_scopes=True)
    theory = get_theorem_environment(engine)

    x = V("x", "Nat")
    zero = Const("0")
    register_sort_signature(
        engine, "id_nat", SortSignature((TypeConst("Nat"),), TypeConst("Nat"))
    )

    theory.register_rule(
        Rule(App("id_nat", x), x),
        scope="fc_scope",
        label="id-nat-fc",
        rule_classes=(forward_chaining_rule_class(),),
    )
    theory.activate_scope("fc_scope")

    ok = prove(Clause((), eq(App("id_nat", zero), zero)), engine, depth=4)
    assert ok and ok.theorem is not None
    assert str(ok.theorem) == "|- id_nat(0) = 0"
    # id_nat is uninterpreted, so the forward-chaining rule is an axiom.
    assert ok.theorem.axioms == {"id-nat-fc"} or len(ok.theorem.axioms) == 1
    assert "forward-chain" in render_proof_trace(ok.trace)


def test_induction_proof_yields_axiom_free_theorem() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory(), activate_scopes=True)
    install_theory(engine, list_theory(), activate_scopes=True)

    xs = V("xs", "List")
    nil = Const("nil")

    list_scheme = get_induction_scheme(engine, "list")
    assert list_scheme is not None

    ok = prove(
        Clause((), eq(append(xs, nil), xs)),
        engine,
        depth=10,
        var=xs,
        scheme=list_scheme,
        induction_depth=1,
    )
    assert ok and ok.theorem is not None
    assert str(ok.theorem) == "|- append(xs, nil) = xs"
    assert ok.theorem.axioms == frozenset()
    assert "waterfall-induction" in render_proof_trace(ok.trace)
