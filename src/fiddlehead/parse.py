"""Parsing terms, equations, and clauses.

Syntax::

    clause  := [hyps "|-"] formula
    hyps    := hyp ("," hyp)*
    hyp     := expr "=" expr | expr "!=" expr | expr
    expr    := NUMBER | IDENT ["(" expr ("," expr)* ")"] | "(" expr [":" SORT] ")"
             | a notation

Notations come from the engine's installed theories (see
:mod:`fiddlehead.notation`). Always available: ``a = b`` (``eq``),
``a != b``, ``~p``, ``p /\\ q``, ``p \\/ q`` and ``p ==> q`` (loosest to
tightest: ``==>``, ``\\/``, ``/\\``, ``~``, ``=``). With ``core.nat``:
``x + y`` and ``x * y``; with ``lang.imp``: ``x := x + 1; while ~(x = 0) do
... end``, and so on.

Identifiers with a registered signature are function symbols (constants need
no parentheses); every other identifier is a variable. Variable sorts are
inferred from the symbols' signatures, so ``xs`` in ``append(xs, nil)``
becomes a ``List`` variable; ``(x : Nat)`` states one. A number ``n`` is
``S(...S(0))``.

A hypothesis ``a = b`` is an assumption, ``a != b`` a disequality, and a
bare Boolean term ``p`` the assumption ``p = true``.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Dict, List, Mapping, Optional, Tuple

from .notation import ParseError as ParseError, _Elaborator, _Node, _Op, object_sort, parse_tree
from .syntax import Fun, Term, TypeConst, TypeVar, V, Var, apply_subst
from .validation import EngineLike, _apply_type_subst, _infer_type_inner

if TYPE_CHECKING:
    from .proof import Clause


def _sorted_vars(
    terms: List[Term], engine: EngineLike, fixed: Mapping[str, Var]
) -> Dict[Var, Term]:
    """Map each parsed (unsorted) variable to a sorted, interned variable."""

    var_env: Dict[Var, object] = {}
    subst: Dict[TypeVar, object] = {}
    counter = [0]
    for name, var in fixed.items():
        raw = Var(name)
        if var.sort is not None:
            from .validation import _type_from_sort_annotation

            var_env[raw] = _type_from_sort_annotation(var.sort, engine, counter)
    try:
        for term in terms:
            _infer_type_inner(term, engine, var_env, subst, counter)  # type: ignore[arg-type]
    except ValueError as exc:
        raise ParseError(str(exc)) from exc
    out: Dict[Var, Term] = {}
    for raw, type_term in var_env.items():
        if raw.name in fixed:
            out[raw] = fixed[raw.name]
            continue
        resolved = _apply_type_subst(type_term, subst)  # type: ignore[arg-type]
        sort = resolved.name if isinstance(resolved, TypeConst) else None
        out[raw] = V(raw.name, sort) if sort is not None else V(raw.name)
    return out


def _finish(
    terms: List[Term], engine: EngineLike, vars: Mapping[str, Var] | None, elaborator: _Elaborator
) -> Dict[Var, Term]:
    fixed = dict(vars or {})
    for name, sort in elaborator.ascribed.items():
        known = fixed.get(name)
        if known is not None and known.sort not in (None, sort):
            raise ParseError(f"{name} is given two sorts: {known.sort} and {sort}")
        fixed.setdefault(name, V(name, sort))
    return _sorted_vars(terms, engine, fixed)


def parse_term(
    text: str,
    engine: EngineLike,
    vars: Mapping[str, Var] | None = None,
    sort: Optional[str] = None,
) -> Term:
    """Parse a term or formula. ``sort`` is the sort expected (it decides
    between notations with the same written form, e.g. ``sort="Assn"``)."""

    parser, table = parse_tree(text, engine)
    tree = parser.expr()
    parser.done()
    elaborator = _Elaborator(engine, table)
    elaborator.declare(tree)
    term = elaborator.term(tree, sort, object_sort(table, sort))
    mapping = _finish([term], engine, vars, elaborator)
    return apply_subst(term, mapping)


def _hypothesis(node: _Node, elaborator: _Elaborator) -> Tuple[str, Term, Term]:
    if isinstance(node, _Op) and node.parts in (("_", "=", "_"), ("_", "!=", "_")):
        left = elaborator.term(node.args[0])
        right = elaborator.term(node.args[1], elaborator.sorts.of(left))
        return ("eq" if node.parts[1] == "=" else "neq", left, right)
    return ("eq", elaborator.term(node, "Bool"), Fun("true", ()))


def parse_clause(
    text: str, engine: EngineLike, vars: Mapping[str, Var] | None = None
) -> "Clause":
    """Parse ``hyp, ... |- goal`` (or just ``goal``) into a :class:`Clause`."""

    from .proof import Clause

    parser, table = parse_tree(text, engine)
    hyp_nodes: List[_Node] = []
    if "|-" in parser.tokens:
        if parser.peek() != "|-":
            hyp_nodes.append(parser.expr())
            while parser.peek() == ",":
                parser.take()
                hyp_nodes.append(parser.expr())
        parser.take("|-")
    goal_node = parser.expr()
    parser.done()
    elaborator = _Elaborator(engine, table)
    for node in (*hyp_nodes, goal_node):
        elaborator.declare(node)
    hyps = [_hypothesis(node, elaborator) for node in hyp_nodes]
    goal = elaborator.term(goal_node, "Bool")
    goal_sort = elaborator.sorts.of(goal)
    if goal_sort not in (None, "Bool"):
        raise ParseError(
            f"{text!r} is a {goal_sort}, not a formula; use parse_term to read a term."
        )
    all_terms: List[Term] = [goal] + [Fun("eq", (l, r)) for _, l, r in hyps]
    mapping = _finish(all_terms, engine, vars, elaborator)
    goal = apply_subst(goal, mapping)
    assumptions = tuple(
        (apply_subst(l, mapping), apply_subst(r, mapping)) for kind, l, r in hyps if kind == "eq"
    )
    disequalities = tuple(
        (apply_subst(l, mapping), apply_subst(r, mapping)) for kind, l, r in hyps if kind == "neq"
    )
    return Clause(assumptions, goal, disequalities, engine=engine)  # type: ignore[arg-type]


def parse(text: str, engine: EngineLike, vars: Mapping[str, Var] | None = None) -> "Clause":
    """Parse a clause (see :func:`parse_clause`)."""

    return parse_clause(text, engine, vars)
