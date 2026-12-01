"""Rich (HTML) display for notebooks."""

import pytest

from fiddlehead import *
from fiddlehead.display import View, clause_html
from fiddlehead.hoare import hoare_logic
from fiddlehead.lib import install_library
from fiddlehead.vcg import verify


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list", "lang.assn")
    return engine


def test_clause_shows_named_hypotheses_and_goal(engine):
    html = parse("x <= y, x != y |- x < y", engine)._repr_html_()
    assert "H.0" in html and "x ≤ y" in html
    assert "D.0" in html and "x ≠ y" in html
    assert html.index("fh-rule") < html.index("x &lt; y")


def test_session_shows_current_and_remaining_goals(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.induct("xs", names=["h", "t"])
    html = session._repr_html_()
    assert "Goal 1 of 2" in html
    assert "rev(rev(nil)) = nil" in html
    assert "Remaining goals" in html and "rev(rev(h :: t)) = h :: t" in html
    session.simp()
    html = session._repr_html_()
    assert "1 goal" in html and "IH.0" in html


def test_finished_session_shows_its_theorem(engine):
    session = ProofSession(parse("xs ++ nil = xs", engine), engine)
    session.auto()
    assert "Call qed()" in session._repr_html_()
    session.qed()
    html = session._repr_html_()
    assert "No goals left" in html and "⊢ xs ++ nil = xs" in html
    assert "No axioms used" in html


def test_theorems_use_their_engines_notation(engine):
    result = prove(parse("rev(xs ++ ys) = rev(ys) ++ rev(xs)", engine), engine)
    html = result.theorem._repr_html_()
    assert "⊢ rev(xs ++ ys) = rev(ys) ++ rev(xs)" in html
    assert "No axioms used" in html


def test_results(engine):
    proved = prove(parse("xs ++ nil = xs", engine), engine)._repr_html_()
    assert "Proved" in proved and "<details" in proved and "Proof search" in proved

    failed = prove(parse("x + 1 = x", engine), engine)._repr_html_()
    assert "Not proved" in failed and "Counterexample: x = 0" in failed


def test_triples_show_as_decorated_programs(engine):
    hl = hoare_logic(engine)
    triple = verify(
        engine,
        "{true} r := 0; i := 0; while i != b do r := r + a; i := i + 1 end {r = a * b}",
        invariants=["r = i * a"],
    )
    assert hl.decorated(triple) == "\n".join(
        [
            "{true}",
            "r := 0;",
            "i := 0;",
            "{r = i * a}",
            "while i != b do",
            "  r := r + a;",
            "  i := i + 1",
            "end",
            "{r = a * b}",
        ]
    )
    assert str(triple) == "{true} r := 0; i := 0; while i != b do r := r + a; i := i + 1 end {r = a * b}"
    html = triple._repr_html_()
    assert "Verified" in html and "invariant" in html and "while i ≠ b do" in html


def test_decorated_conditionals(engine):
    hl = hoare_logic(engine)
    triple = verify(engine, "{true} if x <= y then t := y else t := x end; skip {x <= t}")
    assert hl.decorated(triple) == "\n".join(
        ["{true}", "if x <= y then", "  t := y", "else", "  t := x", "end;", "skip", "{x <= t}"]
    )


def test_view(engine):
    term = parse_term("x := x + 1; while x != a do x := x + 1 end", engine)
    shown = view(term, engine)
    assert isinstance(shown, View)
    assert str(shown) == "x := x + 1; while x ≠ a do x := x + 1 end"
    assert "while x ≠ a do" in shown._repr_html_()
    assert str(view(parse("x + 0 = x", engine))) == "x + 0 = x"
    with pytest.raises(TypeError):
        view(42)


def test_display_never_raises(engine):
    # A clause over symbols the engine does not know still displays.
    clause = Clause((), App("mystery", V("x", "Nat")))
    assert "mystery(x)" in clause_html(clause, engine)
