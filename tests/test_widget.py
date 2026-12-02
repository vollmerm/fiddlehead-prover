"""Session scripts, the proof tree, and the interactive widget."""

import pytest

import fiddlehead.tactics as tactics_module
from fiddlehead import *
from fiddlehead.lib import install_library
from fiddlehead.tactics import all_goals, auto, cases, induct, rewrite, simp, try_


@pytest.fixture(scope="module")
def engine():
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lib.list", "lib.nat", "lang.assn")
    return engine


def replay(script, goal, engine):
    """Run ``script`` on a fresh session for ``goal``; the session."""

    namespace = {"engine": engine, "parse": parse, "parse_term": parse_term}
    namespace.update({name: getattr(tactics_module, name) for name in tactics_module.__all__})
    namespace["session"] = ProofSession(parse(goal, engine), engine)
    exec(script, namespace)
    return namespace["session"]


def test_script_records_steps_and_forgets_undone_ones(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.induct("xs", names=["h", "t"])
    session.simp()
    with pytest.raises(TacticError):
        session.split()  # failed steps are not recorded
    session.run(all_goals(try_(auto())))
    assert session.script() == "\n".join(
        [
            "session.induct('xs', names=['h', 't'])",
            "session.simp()",
            "session.run(all_goals(try_(auto())))",
        ]
    )
    session.undo()
    assert session.script(name="s") == "s.induct('xs', names=['h', 't'])\ns.simp()"


def test_script_replays(engine):
    goal = "rev(rev(xs)) = xs"
    session = ProofSession(parse(goal, engine), engine)
    session.run(induct("xs", names=["h", "t"]))  # a basic tactic is recorded as its call
    session.run(simp())
    session.auto()
    assert session.qed()
    assert session.script().splitlines()[0] == "session.induct('xs', names=['h', 't'])"
    assert replay(session.script(), goal, engine).qed()


def test_script_writes_terms_in_notation(engine):
    goal = "rev(xs ++ ys) = rev(ys) ++ rev(xs)"
    session = ProofSession(parse(goal, engine), engine)
    session.cases(parse_term("xs ++ ys", engine))
    assert session.script() == "session.cases(parse_term('xs ++ ys', engine))"
    replayed = replay(session.script(), goal, engine)
    assert len(replayed.goals) == len(session.goals)


def test_tactic_text_is_replayable():
    assert str(rewrite("IH.0")) == "rewrite('IH.0')"
    assert str(cases("n", names=["k"])) == "cases('n', names=['k'])"


def test_tree_shows_steps_and_status(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    session.induct("xs", names=["h", "t"])
    session.simp()
    text = str(session.tree())
    assert text.splitlines() == [
        ". rev(rev(xs)) = xs   by induct('xs', names=['h', 't'])",
        "  + rev(rev(nil)) = nil   by simp()",
        "  > rev(rev(h :: t)) = h :: t",
    ]
    html = session.tree()._repr_html_()
    assert "Proof tree" in html and "by " in html and "▶" in html
    session.auto()
    assert str(session.tree()).startswith("+ rev(rev(xs)) = xs")
    session.undo()
    assert str(session.tree()).splitlines()[-1].startswith("  > ")


ipywidgets = pytest.importorskip("ipywidgets")


def message(widget):
    return widget.message.value.rsplit("<pre", 1)[-1]


def test_widget_buttons_drive_the_session(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    widget = session.widget()
    assert widget.variable.options == ("xs",) and widget.variable.value == "xs"
    assert widget.buttons["undo"].disabled

    widget.case_names.value = "h t"
    widget.buttons["induct"].click()
    assert len(session.goals) == 2 and "induct" in message(widget)
    assert "Goal 1 of 2" in widget.goals.value
    assert widget.script.value == "session.induct('xs', names=['h', 't'])"

    widget.buttons["split"].click()  # fails: shown, session unchanged
    assert "fh-bad" in message(widget) and "split failed" in message(widget)
    assert len(session.goals) == 2

    widget.buttons["simp"].click()
    widget.buttons["auto"].click()
    widget.buttons["qed"].click()
    assert session.theorem is not None and "kernel checked" in message(widget)
    assert widget.buttons["simp"].disabled and "No goals left" in widget.goals.value

    widget.buttons["undo"].click()
    assert len(session.goals) == 1 and "undid auto()" in message(widget)


def test_widget_command_box_and_rewrite(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    widget = session.widget()
    widget.command.value = "induct('xs') >> auto()"
    widget.buttons["run"].click()
    assert not session.goals and widget.command.value == ""
    assert widget.script.value == "session.run(induct('xs') >> auto())"

    widget.buttons["undo"].click()
    widget.command.value = "1 + 1"
    widget.buttons["run"].click()
    assert "is not a tactic" in message(widget)
    widget.command.value = "open('x')"  # no builtins
    widget.buttons["run"].click()
    assert "fh-bad" in message(widget)

    assert "theory.lib.list.rev-rev" in widget.rule.options
    widget.rule.value = "theory.lib.list.rev-rev"
    widget.buttons["rewrite"].click()
    assert widget.script.value == "session.rewrite_first('theory.lib.list.rev-rev')"


def test_widget_refresh_follows_changes_made_in_code(engine):
    session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
    widget = session.widget()
    session.induct("xs")
    widget.refresh()
    assert "Goal 1 of 2" in widget.goals.value
