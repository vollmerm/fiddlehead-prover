"""An interactive panel for a proof session, for Jupyter notebooks.

``session.widget()`` (or ``ProofWidget(session)``) shows the current goals,
buttons for the common tactics, undo and qed, choosers for induction or
case analysis on a variable of the goal and for rewriting with a rule, a
box for typing any tactic from :mod:`fiddlehead.tactics`, and, in tabs, the
proof tree and the script of the steps taken so far. The session itself is
updated, so the cell below can carry on with it in code, and
``session.script()`` replays the proof.

This module needs ``ipywidgets`` (``pip install ipywidgets``); nothing else
in fiddlehead does.
"""

from __future__ import annotations

from html import escape
from typing import Any, Callable, Dict, List, Optional

try:
    import ipywidgets as widgets  # type: ignore[import-untyped]
except ImportError as exc:  # pragma: no cover - depends on the environment
    raise ImportError(
        "The proof widget needs ipywidgets: pip install ipywidgets"
    ) from exc

from . import tactics as _tactics
from .display import _STYLE, session_html, tree_html
from .proof import clause_vars
from .session import ProofSession

# Tactics with no arguments, shown as buttons.
BUTTONS = ("simp", "split", "intro", "exact", "auto")


def _names(text: str) -> Optional[List[str]]:
    """Case names typed as ``h t`` or ``h, t`` (``None`` when empty)."""

    names = text.replace(",", " ").split()
    return names or None


def _choices(dropdown: "widgets.Dropdown", options: List[str]) -> None:
    """Set a dropdown's options, keeping its choice if it is still one."""

    keep = dropdown.value
    dropdown.options = options
    dropdown.value = keep if keep in options else (options[0] if options else None)


class ProofWidget(widgets.VBox):  # type: ignore[misc]
    """A panel that works on ``session``: see the module documentation."""

    def __init__(self, session: ProofSession) -> None:
        self.session = session

        self.goals = widgets.HTML()
        self.message = widgets.HTML()

        self.buttons: Dict[str, widgets.Button] = {}
        row: List[Any] = []
        for name in BUTTONS:
            row.append(self._button(name, self._method(name)))
        row.append(self._button("undo", self._undo, style="warning"))
        row.append(self._button("qed", self._qed, style="success"))

        self.variable = widgets.Dropdown(description="variable", layout=widgets.Layout(width="14em"))
        self.case_names = widgets.Text(
            placeholder="new names, e.g. h t", layout=widgets.Layout(width="14em")
        )
        induct = self._button("induct", lambda: self._on_variable("induct"))
        cases = self._button("cases", lambda: self._on_variable("cases"))

        self.rule = widgets.Dropdown(description="rule", layout=widgets.Layout(width="20em"))
        rewrite = self._button("rewrite", self._rewrite)

        self.command = widgets.Text(
            placeholder="a tactic, e.g. induct('n') >> auto()",
            layout=widgets.Layout(width="30em"),
        )
        run = self._button("run", self._run_command)

        self.tree = widgets.HTML()
        self.script = widgets.Textarea(layout=widgets.Layout(width="100%", height="10em"))
        self.tabs = widgets.Tab(children=[self.tree, self.script])
        self.tabs.set_title(0, "Proof tree")
        self.tabs.set_title(1, "Script")

        super().__init__(
            [
                self.goals,
                widgets.HBox(row),
                widgets.HBox([self.variable, self.case_names, induct, cases]),
                widgets.HBox([self.rule, rewrite]),
                widgets.HBox([self.command, run]),
                self.message,
                self.tabs,
            ]
        )
        self.refresh()

    # -- building --------------------------------------------------------------

    def _button(self, label: str, action: Callable[[], Any], style: str = "") -> widgets.Button:
        button = widgets.Button(
            description=label, button_style=style, layout=widgets.Layout(width="auto")
        )
        button.on_click(lambda _: self._act(action))
        self.buttons[label] = button
        return button

    def _method(self, name: str) -> Callable[[], Any]:
        return lambda: getattr(self.session, name)()

    # -- actions ---------------------------------------------------------------

    def _act(self, action: Callable[[], Any]) -> None:
        """Do ``action``; show what happened, or the error it raised (the
        session is unchanged when a tactic fails)."""

        before = len(self.session._history)
        try:
            note = action()
        except Exception as exc:  # noqa: BLE001 - show any error, keep working
            self._show_message(str(exc) or type(exc).__name__, ok=False)
        else:
            if isinstance(note, str):
                self._show_message(note, ok=True)
            elif len(self.session._history) > before:
                self._show_message(self.session._history[-1].text, ok=True)
            else:
                self._show_message("", ok=True)
        self.refresh()

    def _undo(self) -> str:
        text = self.session._history[-1].text if self.session._history else ""
        self.session.undo()
        return f"undid {text}"

    def _qed(self) -> str:
        if not self.session.qed():
            raise ValueError("Goals remain; prove them first.")
        return "qed: the kernel checked the proof."

    def _on_variable(self, tactic: str) -> None:
        if not self.variable.value:
            raise ValueError("The goal has no variables.")
        getattr(self.session, tactic)(self.variable.value, names=_names(self.case_names.value))
        self.case_names.value = ""

    def _rewrite(self) -> None:
        if not self.rule.value:
            raise ValueError("No rule applies to the goal.")
        self.session.rewrite_first(self.rule.value)

    def _run_command(self) -> None:
        text = self.command.value.strip()
        if not text:
            raise ValueError("Type a tactic first, e.g. simp() or induct('n') >> auto().")
        namespace: Dict[str, Any] = {name: getattr(_tactics, name) for name in _tactics.__all__}
        tactic = eval(text, {"__builtins__": {}}, namespace)  # noqa: S307 - the user's own input
        if not isinstance(tactic, _tactics.Tactic):
            raise ValueError(f"{text} is not a tactic; try e.g. simp() or rewrite('IH.0').")
        self.session.run(tactic)
        self.command.value = ""

    def _show_message(self, text: str, ok: bool) -> None:
        if not text:
            self.message.value = ""
            return
        cls = "fh-ok" if ok else "fh-bad"
        self.message.value = (
            _STYLE + f'<div class="fh-box"><pre class="{cls}">{escape(text)}</pre></div>'
        )

    # -- display ---------------------------------------------------------------

    def refresh(self) -> None:
        """Show the session as it is now (after changes made in code, too)."""

        session = self.session
        self.goals.value = session_html(session)
        self.tree.value = tree_html(session)
        self.script.value = session.script()
        goal = session.current_goal()
        names = sorted({v.name for v in clause_vars(goal)}) if goal is not None else []
        _choices(self.variable, names)
        _choices(self.rule, list(session.applicable_rules()) if goal is not None else [])
        for name in (*BUTTONS, "induct", "cases", "rewrite", "run"):
            self.buttons[name].disabled = goal is None
        self.buttons["undo"].disabled = not session._history


__all__ = ["BUTTONS", "ProofWidget"]
