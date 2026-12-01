"""Phase 3: diagnostics, declarations, parsing, connectives, and tactics."""

import pytest

from fiddlehead import *
from fiddlehead.prover import TypeVar


def _engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, list_theory())
    return engine


LIST = TypeConst("List", (TypeVar("A"),))
rev = fn("rev")


def _with_rev(engine):
    h, t = V("h"), V("t", "List")
    define(engine, "rev", ([LIST], LIST), [(rev(nil), nil), (rev(cons(h, t)), append(rev(t), cons(h, nil)))])
    return engine


# ---------------------------------------------------------------------------
# Rule linting and divergence
# ---------------------------------------------------------------------------


def test_non_decreasing_rule_is_rejected_with_a_fix():
    engine = _engine()
    nat = TypeConst("Nat")
    declare_function(engine, "dbl", ([nat], nat))
    x = V("x", "Nat")
    dbl = fn("dbl")
    env = get_theorem_environment(engine)
    with pytest.raises(RuleError, match=r"precedence\['dbl'\] = 3"):
        env.register_rule(Rule(dbl(S(x)), S(S(dbl(x)))), scope="d")
    engine.config.precedence["dbl"] = 3
    env.register_rule(Rule(dbl(S(x)), S(S(dbl(x)))), scope="d")


def test_looping_rule_raises_normalization_diverged():
    engine = _engine()
    nat = TypeConst("Nat")
    declare_function(engine, "f", ([nat], nat))
    f = fn("f")
    x = V("x", "Nat")
    env = get_theorem_environment(engine)
    env.register_rule(Rule(f(x), f(S(x)), skip_decrease_check=True, name="f-loop"), scope="loop")
    env.activate_scope("loop")
    with pytest.raises(NormalizationDiverged, match="f-loop"):
        normalize(f(zero), engine)
    result = prove(Clause((), eq(f(zero), zero)), engine)
    assert not result and "f-loop" in result.reason


# ---------------------------------------------------------------------------
# Counterexamples, stuck goals, lemma suggestions, speculation
# ---------------------------------------------------------------------------


def test_counterexample_for_false_goal():
    engine = _engine()
    result = prove(parse("length(xs) = 0", engine), engine, auto_induction=True)
    assert not result
    assert str(result.counterexample) == "xs = cons(0, nil)"
    assert result.reason == "the goal is false: xs = cons(0, nil)"
    assert "Counterexample" in render_failure(result)


def test_counterexample_respects_assumptions():
    engine = _engine()
    assert find_counterexample(parse("x = 0 |- add(x, y) = y", engine), engine) is None
    found = find_counterexample(parse("y != 0 |- add(x, y) = x", engine), engine)
    assert found is not None and "y = 1" in str(found)


def test_rev_rev_failure_names_stuck_step_and_suggests_lemma():
    engine = _with_rev(_engine())
    result = prove(parse("rev(rev(xs)) = xs", engine), engine, auto_induction=True)
    assert not result and result.counterexample is None
    report = render_failure(result)
    assert "Stuck goal" in report
    step = [g for g in result.stuck if g.clause.ihs]
    assert step and any("does not match the goal" in n for g in step for n in g.notes)
    assert any(g.blocking is not None and "rev(append(" in str(g.blocking) for g in step)
    texts = [str(c.goal) for c in result.suggestions]
    assert any(
        t.startswith("eq(rev(append(u0, cons(") and "cons(" in t and "rev(u0)" in t for t in texts
    ), texts


def test_speculation_proves_rev_rev_without_axioms():
    engine = _with_rev(_engine())
    result = prove(parse("rev(rev(xs)) = xs", engine), engine, auto_induction=True, speculate=1)
    assert result
    assert str(result.theorem) == "|- rev(rev(xs)) = xs"
    assert result.theorem.axioms == frozenset()
    assert len(result.lemmas) == 1


def test_speculation_does_not_prove_false_goals():
    engine = _with_rev(_engine())
    for text in ("rev(xs) = xs", "append(xs, ys) = append(ys, xs)"):
        assert not prove(parse(text, engine), engine, auto_induction=True, speculate=1)


# ---------------------------------------------------------------------------
# Parsing and declarations
# ---------------------------------------------------------------------------


def test_parser_infers_sorts_and_reports_errors():
    engine = _engine()
    clause = parse("x = 0, y != 2 |- add(x, y) = y", engine)
    assert clause.assumptions == ((V("x", "Nat"), zero),)
    assert clause.disequalities == ((V("y", "Nat"), S(S(zero))),)
    assert parse_term("append(xs, nil)", engine).args[0] == V("xs", "List")
    assert parse_term("a /\\ b ==> ~c", engine) == implies(and_(V("a", "Bool"), V("b", "Bool")), not_(V("c", "Bool")))
    for bad, message in [
        ("foo(x)", "Unknown function"),
        ("add(x)", "argument"),
        ("append(xs, 0) = xs", "Ill-typed"),
        ("x =", "end of input"),
    ]:
        with pytest.raises(ParseError, match=message):
            parse(bad, engine)


def test_declarations_and_lemma():
    engine = _engine()
    declare_datatype(engine, "Tree", [("leaf", []), ("node", ["Tree", "Nat", "Tree"])])
    leaf, node = Const("leaf"), fn("node")
    mirror = fn("mirror")
    left, right, v = V("l", "Tree"), V("r", "Tree"), V("v", "Nat")
    define(engine, "mirror", (["Tree"], "Tree"), [
        (mirror(leaf), leaf),
        (mirror(node(left, v, right)), node(mirror(right), v, mirror(left))),
    ])
    thm = lemma(engine, "mirror-mirror", "mirror(mirror(t)) = t")
    assert str(thm) == "|- mirror(mirror(t)) = t" and thm.axioms == frozenset()
    assert get_theorem_environment(engine).lemmas["mirror-mirror"].theorem is thm
    with pytest.raises(ProofFailed, match="Counterexample"):
        lemma(engine, "bad", "mirror(t) = leaf")


def test_lemma_orientation_error_names_the_fix():
    engine = _engine()
    x = V("x", "Nat")
    f, g = fn("f"), fn("g")
    define(engine, "f", (["Nat"], "Nat"), [(f(x), S(x))])
    define(engine, "g", (["Nat"], "Nat"), [(g(x), S(x))])
    with pytest.raises(ValueError, match=r"precedence\['f'\] = 4"):
        lemma(engine, "f-g", "f(x) = g(x)")


def test_theory_builder():
    reset_var_interner()
    xs, h, t = V("xs", "List"), V("h"), V("t", "List")
    tb = TheoryBuilder("my.rev", depends_on=("core.list",))
    tb.define("rev", ([LIST], LIST), [(rev(nil), nil), (rev(cons(h, t)), append(rev(t), cons(h, nil)))])
    tb.lemma("rev-nil", Clause((), eq(rev(nil), nil)))
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, list_theory())
    install_theory(engine, tb.build())
    assert engine.config.precedence["rev"] > engine.config.precedence["append"]
    assert str(normalize(rev(cons(zero, nil)), engine)) == "cons(0, nil)"


def test_make_engine_accepts_signatures_up_front():
    nat = TypeConst("Nat")
    x = V("x", "Nat")
    g = fn("g")
    engine = make_engine(
        rules=builtin_rules() + [Rule(g(x), x)],
        signatures={"g": SortSignature((nat,), nat)},
    )
    assert normalize(g(zero), engine) == zero


# ---------------------------------------------------------------------------
# Connectives, constructors, contradictions
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "text",
    [
        "x = 0 ==> add(x, y) = y",
        "add(x, 0) = x /\\ add(0, x) = x",
        "x = 0 \\/ ~(x = 0)",
        "length(xs) = 0 ==> xs = nil",
        "S(x) = S(y) ==> x = y",
        "cons(h, xs) = cons(h, ys) ==> xs = ys",
        "~(S(x) = 0)",
        "S(x) = 0 |- x = 5",
        "x = 0, x != 0 |- x = 1",
    ],
)
def test_connective_and_constructor_goals(text):
    engine = _engine()
    result = prove(parse(text, engine), engine, auto_induction=True)
    assert result, (text, result.reason)
    assert result.theorem.axioms == frozenset()


@pytest.mark.parametrize("text", ["x = 1 ==> x = 0", "S(x) = S(y) ==> x = 0", "x = 0 /\\ S(x) = x"])
def test_false_connective_goals_fail(text):
    engine = _engine()
    assert not prove(parse(text, engine), engine, auto_induction=True)


# ---------------------------------------------------------------------------
# Session tactics
# ---------------------------------------------------------------------------


def test_induct_with_arbitrary_accumulator():
    engine = _with_rev(_engine())
    acc, h, t = V("acc", "List"), V("h"), V("t", "List")
    itrev = fn("itrev")
    define(engine, "itrev", ([LIST, LIST], LIST), [
        (itrev(nil, acc), acc),
        (itrev(cons(h, t), acc), itrev(t, cons(h, acc))),
    ])
    lemma(engine, "app-assoc", "append(append(xs, ys), zs) = append(xs, append(ys, zs))")
    session = ProofSession(parse("itrev(xs, acc) = append(rev(xs), acc)", engine), engine)
    session.induct(V("xs", "List"), arbitrary=[acc])
    while session.goals:
        session.simp()
    assert session.qed() and session.theorem.axioms == frozenset()


def test_have_cases_apply_intro_undo_show():
    engine = _with_rev(_engine())
    xs = V("xs", "List")

    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.have("rev-snoc", "rev(append(u, cons(h, nil))) = cons(h, rev(u))")
    session.induct(V("u", "List"))
    session.simp()
    session.simp()
    assert "rev-snoc" in session.list_ihs()
    session.induct(xs)
    session.simp()
    session.simp()
    assert session.qed() and str(session.theorem) == "|- rev(rev(xs)) = xs"

    session = ProofSession(parse("append(xs, nil) = xs", engine), engine)
    session.cases(xs)
    assert len(session.goals) == 2 and "Goal 1 of 2" in session.show()
    session.simp()
    assert len(session.goals) == 1
    session.undo()
    assert len(session.goals) == 2

    session = ProofSession(parse("x = 0 ==> add(x, y) = y", engine), engine)
    session.intro()
    assert session.current_goal().assumptions
    session.simp()
    assert session.qed()

    lemma(engine, "app-nil", "append(xs, nil) = xs")
    thm = prove(parse("xs = nil |- append(xs, ys) = ys", engine), engine).theorem
    get_theorem_environment(engine).register_lemma(Lemma("nil-app", thm))
    session = ProofSession(parse("append(ws, zs) = zs", engine), engine)
    session.apply("nil-app")
    assert str(session.current_goal().goal) == "eq(ws, nil)"
    with pytest.raises(ValueError, match="rules that match the goal"):
        session.exact()


def test_cases_on_a_boolean_term():
    engine = _engine()
    session = ProofSession(parse("if(eq(x, y), x, y) = if(eq(y, x), y, x) \\/ true", engine), engine)
    session.cases(parse_term("eq(x, y)", engine))
    assert len(session.goals) == 2
    while session.goals:
        session.simp()
    assert session.qed()
