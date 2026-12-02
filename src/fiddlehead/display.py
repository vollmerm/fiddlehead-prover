"""Rich display in Jupyter notebooks.

Proof sessions, clauses, kernel theorems, proof results and Hoare triples
have a ``_repr_html_`` method, so a notebook shows them formatted when they
are the value of a cell: goals with their named hypotheses above a line,
theorems with the axioms they depend on, failed proofs with their
counterexample and stuck goals, and triples as decorated programs. Terms
are shown in the engine's notation, with Unicode symbols.

Nothing here depends on IPython; the methods return HTML strings. For a
term, or for a clause or theorem shown with a particular engine, use
:func:`view`::

    view(parse_term("x := x + 1", engine), engine)
"""

from __future__ import annotations

from html import escape
from typing import TYPE_CHECKING, Any, Callable, List, Optional, Sequence, Tuple

if TYPE_CHECKING:
    from .hoare import Triple
    from .logic.kernel import Theorem
    from .notation import Formatter
    from .proof import Clause, ProofResult
    from .rewrite import Engine
    from .session import ProofSession
    from .trace import ProofNode, ProofTrace

# Colors are chosen to read on both light and dark notebook themes; other
# colors are inherited from the notebook.
_STYLE = """<style>
.fh-box { font-family: var(--jp-code-font-family, ui-monospace, SFMono-Regular, Menlo, Consolas, monospace);
  font-size: 0.95em; line-height: 1.5; border-left: 3px solid rgba(127, 127, 127, 0.45);
  padding: 0.3em 0.9em; margin: 0.3em 0; }
.fh-box .fh-title { font-family: var(--jp-ui-font-family, system-ui, sans-serif); font-weight: 600; }
.fh-box .fh-muted { opacity: 0.65; }
.fh-box .fh-name { display: inline-block; min-width: 3.5em; padding-right: 0.6em; opacity: 0.65; }
.fh-box .fh-rule { border: none; border-top: 1px solid currentColor; opacity: 0.45;
  margin: 0.25em 0; width: 100%; max-width: 30em; }
.fh-box .fh-ok { color: #2a9d55; }
.fh-box .fh-bad { color: #d0453a; }
.fh-box .fh-assert { color: #3d7fd1; }
.fh-box .fh-section { margin-top: 0.5em; }
.fh-box .fh-goal { margin: 0.3em 0 0.3em 0.2em; }
.fh-box pre { margin: 0; padding: 0; background: none; font: inherit; white-space: pre; }
.fh-box details summary { cursor: pointer; font-family: var(--jp-ui-font-family, system-ui, sans-serif); }
.fh-box ul.fh-tree { list-style: none; margin: 0; padding-left: 1.2em; }
.fh-box > ul.fh-tree { padding-left: 0; }
.fh-box .fh-current { font-weight: 600; }
.fh-box .fh-step { color: #3d7fd1; }
</style>"""

# Proof trees in a result can be large; only this many nodes are shown.
MAX_TREE_NODES = 300


def _box(*parts: str) -> str:
    return _STYLE + '<div class="fh-box">' + "".join(parts) + "</div>"


def _div(text: str, cls: str = "") -> str:
    attr = f' class="{cls}"' if cls else ""
    return f"<div{attr}>{text}</div>"


def _span(text: str, cls: str) -> str:
    return f'<span class="{cls}">{text}</span>'


def _safe(build: Callable[[], str], fallback: object) -> str:
    """``build()``, or the plain text of ``fallback`` if formatting fails:
    a notebook should always be able to show a value."""

    try:
        return build()
    except Exception:  # noqa: BLE001 - display must not raise
        try:
            text = str(fallback)
        except Exception:  # noqa: BLE001
            text = object.__repr__(fallback)
        return "<pre>" + escape(text) + "</pre>"


def _formatter(engine: Optional["Engine"]) -> "Formatter":
    from .notation import Formatter

    return Formatter(engine, unicode=True)


def _engine_of(thm: "Theorem") -> Optional["Engine"]:
    from .rewrite import engine_for

    return engine_for(thm.env)


def _axioms(thm: "Theorem") -> str:
    if not thm.axioms:
        return _div("No axioms used.", "fh-muted")
    names = ", ".join(escape(name) for name in sorted(thm.axioms))
    return _div(f"Depends on axioms: {names}", "fh-muted")


# ---------------------------------------------------------------------------
# Goals, clauses and theorems
# ---------------------------------------------------------------------------


def _sequent(hyps: Sequence[Tuple[str, str]], goal: str) -> str:
    """Hypotheses (named or not) above a line, the goal below it."""

    if not hyps:
        return _div(escape(goal), "fh-goal")
    rows = []
    for name, text in hyps:
        label = _span(escape(name), "fh-name") if name else ""
        rows.append(_div(label + escape(text)))
    return "".join(rows) + '<hr class="fh-rule">' + _div(escape(goal), "fh-goal")


def _clause_body(clause: "Clause", fmt: "Formatter") -> str:
    from .proof import clause_hypotheses

    return _sequent(clause_hypotheses(clause, fmt), fmt.formula(clause.goal))


def clause_html(clause: "Clause", engine: Optional["Engine"] = None) -> str:
    """A clause: its named hypotheses above a line, the goal below."""

    return _safe(lambda: _box(_clause_body(clause, _formatter(engine))), clause)


def _theorem_body(thm: "Theorem", fmt: "Formatter") -> str:
    concl = fmt.equation(thm.concl.lhs, thm.concl.rhs)
    hyps = [("", fmt.hypothesis(hyp)) for hyp in sorted(thm.hyps, key=str)]
    if not hyps:
        return _div(escape("⊢ " + concl), "fh-goal")
    return _sequent(hyps, concl)


def theorem_html(thm: "Theorem", engine: Optional["Engine"] = None) -> str:
    """A kernel theorem and the axioms it depends on (in the notation of
    the engine it was proved with, when that engine is still alive)."""

    def build() -> str:
        fmt = _formatter(engine or _engine_of(thm))
        return _box(_div("Theorem", "fh-title"), _theorem_body(thm, fmt), _axioms(thm))

    return _safe(build, thm)


# ---------------------------------------------------------------------------
# Proof sessions
# ---------------------------------------------------------------------------


def session_html(session: "ProofSession") -> str:
    """The current goal in full, the other open goals by their formula."""

    def build() -> str:
        fmt = _formatter(session.engine)
        goals = session.goals
        if not goals:
            parts = [_div(_span("✓", "fh-ok") + " No goals left.", "fh-title")]
            if session.theorem is not None:
                parts.append(_theorem_body(session.theorem, fmt))
                parts.append(_axioms(session.theorem))
            else:
                parts.append(_div("Call qed() to check the proof.", "fh-muted"))
            return _box(*parts)
        title = "1 goal" if len(goals) == 1 else f"Goal 1 of {len(goals)}"
        parts = [_div(title, "fh-title"), _clause_body(goals[0], fmt)]
        if len(goals) > 1:
            rest = [
                _div(_span(f"{index}.", "fh-name") + escape(fmt.formula(goal.goal)))
                for index, goal in enumerate(goals[1:], start=2)
            ]
            parts.append(_div(_div("Remaining goals", "fh-muted") + "".join(rest), "fh-section"))
        return _box(*parts)

    return _safe(build, session)


def _tree_status(session: "ProofSession", node: Any) -> str:
    """``done``, ``current`` (the goal tactics act on), ``open`` (another
    open goal) or ``partial`` (split into goals some of which are open)."""

    if session._node_done(node):
        return "done"
    if node.is_open:
        return "current" if session._open and session._open[0] is node else "open"
    return "partial"


_TREE_MARKS = {"done": "✓", "current": "▶", "open": "○", "partial": "…"}
_TREE_MARKS_ASCII = {"done": "+", "current": ">", "open": "o", "partial": "."}


def tree_text(session: "ProofSession") -> str:
    """The session's proof tree as indented text: each goal, then the
    tactic applied to it (``by simp()``). Marks: ``+`` proved, ``>`` the
    current goal, ``o`` another open goal, ``.`` partly proved."""

    from .notation import Formatter

    fmt = Formatter(session.engine)
    lines = []
    for depth, node in session._tree():
        mark = _TREE_MARKS_ASCII[_tree_status(session, node)]
        step = f"   by {node.step}" if node.step else ""
        lines.append(f"{'  ' * depth}{mark} {fmt.formula(node.clause.goal)}{step}")
    return "\n".join(lines)


def tree_html(session: "ProofSession") -> str:
    """The session's proof tree: each goal with the tactic applied to it,
    proved goals marked ✓ and the current goal marked ▶."""

    def build() -> str:
        fmt = _formatter(session.engine)

        def node_html(node: Any) -> str:
            status = _tree_status(session, node)
            mark = _TREE_MARKS[status]
            cls = {"done": "fh-ok", "current": "fh-current"}.get(status, "fh-muted")
            goal = escape(fmt.formula(node.clause.goal))
            line = _span(mark, cls) + " " + (_span(goal, "fh-current") if status == "current" else goal)
            if node.step:
                line += _span("   by ", "fh-muted") + _span(escape(node.step), "fh-step")
            inner = "".join(node_html(child) for child in node.children)
            inner = f"<ul class='fh-tree'>{inner}</ul>" if inner else ""
            return f"<li>{line}{inner}</li>"

        tree = f"<ul class='fh-tree'>{node_html(session._root)}</ul>"
        return _box(_div("Proof tree", "fh-title"), tree)

    return _safe(build, session)


# ---------------------------------------------------------------------------
# Proof results
# ---------------------------------------------------------------------------


def _trace_html(trace: "ProofTrace", fmt: "Formatter") -> str:
    """The proof tree as nested lists (at most ``MAX_TREE_NODES`` nodes)."""

    shown = 0

    def node_html(node: "ProofNode") -> str:
        nonlocal shown
        shown += 1
        status = ""
        if node.solved is True:
            status = " " + _span("✓", "fh-ok")
        elif node.solved is False:
            status = " " + _span("✗", "fh-bad")
        note = _span(f" ({escape(node.note)})", "fh-muted") if node.note else ""
        goal = escape(fmt.formula(node.clause.goal))
        line = f"{escape(node.kind)}{status}{note}: {goal}"
        children = []
        for child in node.children:
            if shown >= MAX_TREE_NODES:
                children.append("<li class='fh-muted'>…</li>")
                break
            children.append(node_html(child))
        inner = f"<ul class='fh-tree'>{''.join(children)}</ul>" if children else ""
        return f"<li>{line}{inner}</li>"

    roots = [node_html(root) for root in trace.roots]
    return f"<ul class='fh-tree'>{''.join(roots)}</ul>"


def _details(summary: str, body: str) -> str:
    return f'<details class="fh-section"><summary>{escape(summary)}</summary>{body}</details>'


def result_html(result: "ProofResult") -> str:
    """A proof result: the theorem and its axioms, or why the proof failed
    (counterexample, stuck goals, suggested lemmas). The search tree is
    folded away underneath."""

    def build() -> str:
        fmt = _formatter(result.engine)
        parts: List[str] = []
        if result.ok and result.theorem is not None:
            parts.append(_div(_span("✓", "fh-ok") + " Proved", "fh-title"))
            parts.append(_theorem_body(result.theorem, fmt))
            parts.append(_axioms(result.theorem))
            if result.lemmas:
                lemmas = "".join(_div(escape(fmt.theorem(lemma))) for lemma in result.lemmas)
                parts.append(_div(_div("Lemmas proved along the way", "fh-muted") + lemmas, "fh-section"))
        else:
            parts.append(_div(_span("✗", "fh-bad") + " Not proved", "fh-title"))
            if result.reason:
                parts.append(_div(escape(result.reason), "fh-muted"))
            parts.extend(_failure_sections(result, fmt))
        if result.trace.roots:
            parts.append(_details("Proof search", _trace_html(result.trace, fmt)))
        return _box(*parts)

    return _safe(build, repr(result))


def _failure_sections(result: "ProofResult", fmt: "Formatter") -> List[str]:
    parts: List[str] = []
    example = result.counterexample
    if example is not None:
        values = ", ".join(f"{var.name} = {fmt.term(value)}" for var, value in example.assignment)
        text = _div("Counterexample: " + escape(values or str(example)))
        text += _div(escape(f"(the goal evaluates to {fmt.term(example.goal_value)})"), "fh-muted")
        parts.append(_div(text, "fh-section"))
    for index, goal in enumerate(result.stuck[:3]):
        notes = "".join(_div("– " + escape(note), "fh-muted") for note in goal.notes)
        if goal.blocking is not None:
            notes += _div("– stuck at: " + escape(fmt.term(goal.blocking)), "fh-muted")
        title = _div(f"Stuck goal {index + 1}: {escape(goal.reason)}")
        parts.append(_div(title + _clause_body(goal.clause, fmt) + notes, "fh-section"))
    if len(result.stuck) > 3:
        parts.append(_div(f"(and {len(result.stuck) - 3} more stuck goals)", "fh-muted"))
    if result.suggestions:
        lemmas = "".join(_div(escape(fmt.formula(clause.goal))) for clause in result.suggestions)
        hint = _div("Prove one and register it as a rewrite rule, or pass speculate=1.", "fh-muted")
        title = _div("Lemmas that might help (not refuted by testing):")
        parts.append(_div(title + lemmas + hint, "fh-section"))
    return parts


# ---------------------------------------------------------------------------
# Hoare triples
# ---------------------------------------------------------------------------


def triple_html(triple: "Triple", engine: Optional["Engine"] = None) -> str:
    """A verified triple as a decorated program: the precondition, the
    program with each loop's invariant, and the postcondition."""

    from .hoare import decorated_lines

    def build() -> str:
        lines = []
        for kind, text in decorated_lines(triple, engine or _engine_of(triple.theorem), unicode=True):
            if kind == "code":
                lines.append(escape(text))
            else:
                note = _span("   invariant", "fh-muted") if kind == "invariant" else ""
                lines.append(_span(escape(text), "fh-assert") + note)
        title = _div(_span("✓", "fh-ok") + " Verified", "fh-title")
        return _box(title, "<pre>" + "\n".join(lines) + "</pre>", _axioms(triple.theorem))

    return _safe(build, triple)


# ---------------------------------------------------------------------------
# view
# ---------------------------------------------------------------------------


class View:
    """A value prepared for display: HTML in a notebook, text elsewhere."""

    def __init__(self, html: str, text: str) -> None:
        self.html = html
        self.text = text

    def _repr_html_(self) -> str:
        return self.html

    def __str__(self) -> str:
        return self.text

    def __repr__(self) -> str:
        return self.text


def view(value: Any, engine: Optional["Engine"] = None, sort: Optional[str] = None) -> View:
    """Show ``value`` (a term, clause, theorem, triple, proof result or
    session) in ``engine``'s notation. ``sort`` is the sort expected for a
    term (as for :func:`~fiddlehead.notation.pretty`)."""

    from .hoare import Triple, show_triple
    from .logic.kernel import Theorem
    from .notation import pretty_clause
    from .proof import Clause, ProofResult
    from .session import ProofSession
    from .syntax import Term

    if isinstance(value, Term):
        fmt = _formatter(engine)
        text = fmt.term(value, sort)
        return View(_box(_div(escape(text))), text)
    if isinstance(value, Clause):
        engine = engine or value.engine
        text = pretty_clause(value, engine) if engine is not None else str(value)
        return View(clause_html(value, engine), text)
    if isinstance(value, Theorem):
        engine = engine or _engine_of(value)
        return View(theorem_html(value, engine), _formatter(engine).theorem(value))
    if isinstance(value, Triple):
        engine = engine or _engine_of(value.theorem)
        return View(triple_html(value, engine), show_triple(value, engine, unicode=True))
    if isinstance(value, ProofResult):
        return View(result_html(value), repr(value))
    if isinstance(value, ProofSession):
        return View(session_html(value), value.show())
    raise TypeError(f"Cannot display a {type(value).__name__}.")


__all__ = [
    "MAX_TREE_NODES",
    "View",
    "clause_html",
    "result_html",
    "session_html",
    "theorem_html",
    "tree_html",
    "tree_text",
    "triple_html",
    "view",
]
