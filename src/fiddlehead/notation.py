"""Notation: surface syntax for terms, declared by theories.

A :class:`Notation` gives a term shape a written form: ``_ + _`` for
``add(_, _)``, ``while _ do _ end`` for ``cwhile(_, _)``, ``_ != _`` for
``bnot(beq(_, _))``. Theories declare notations (see
:class:`~fiddlehead.theory.TheoryBuilder`), and installing a theory adds them
to the engine's :class:`NotationTable`. The same table drives the parser and
the printer, so printed terms can be read back.

Several notations may share a written form: ``+`` is ``add`` on numbers and
``aplus`` on IMP expressions. The parser picks the one whose result sort is
expected where the form appears, and the first declared one when nothing is
expected.

Inside a notation (an *object-language* position), two more conventions
apply:

* a :class:`Coercion` turns a number or a variable into the expected sort,
  so ``x + 1`` in an IMP expression is ``aplus(.., anum(1))``;
* a name declared as a *program variable* stands for its number, so with
  program variables ``x`` and ``y``, ``x`` in an IMP expression is
  ``avar(0)``. Assigning to a name (``x := ...``) declares it.

Outside notations (in function-call syntax ``f(a, b)``), names and numbers
mean exactly what they say. ``(e : Sort)`` gives the sort of ``e``
explicitly; the printer adds it where a form would otherwise be read
differently.

:func:`pretty` prints a term (``unicode=True`` uses symbols such as ``∧``).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import TYPE_CHECKING, Dict, Iterable, List, Optional, Sequence, Tuple, Union

from .syntax import Fun, Term, TypeConst, TypeVar, Var, apply_subst

if TYPE_CHECKING:
    from .logic.formula import Hyp
    from .logic.kernel import Theorem
    from .proof import Clause
    from .validation import EngineLike, SortSignature

HOLE = "_"


def hole(index: int) -> Var:
    """The ``index``-th hole of a notation template."""

    return Var(f"_{index}")


def _is_hole(term: Term) -> bool:
    return isinstance(term, Var) and term.sort is None and term.name.startswith("_") and term.name[1:].isdigit()


@dataclass(frozen=True)
class Notation:
    """A written form ``parts`` (keywords and ``_`` holes) for ``template``
    (a term over :func:`hole` variables, numbered left to right).

    ``prec`` is the binding power (higher binds tighter) and ``assoc`` is
    ``"left"``, ``"right"`` or ``"none"``. ``unicode`` optionally respells
    the keywords for display. ``program_variables`` lists holes that hold a
    program variable's name (written as a name, standing for its number).
    """

    parts: Tuple[str, ...]
    template: Term
    prec: int = 100
    assoc: str = "none"
    unicode: Tuple[str, ...] = ()
    program_variables: Tuple[int, ...] = ()

    def __post_init__(self) -> None:
        if self.assoc not in ("left", "right", "none"):
            raise ValueError(f"assoc must be left, right or none, not {self.assoc!r}")
        holes = sum(1 for p in self.parts if p == HOLE)
        found = {v.name for v in _template_vars(self.template)}
        if found != {f"_{i}" for i in range(holes)}:
            raise ValueError(f"Notation {' '.join(self.parts)}: the template must use holes _0.._{holes - 1}.")
        if self.unicode and len(self.unicode) != len(self.parts):
            raise ValueError("unicode must respell every part (use '_' for holes).")

    @property
    def head(self) -> str:
        assert isinstance(self.template, Fun)
        return self.template.symbol

    @property
    def holes(self) -> int:
        return sum(1 for p in self.parts if p == HOLE)

    def hole_power(self, position: int) -> int:
        """Binding power for the hole at ``parts[position]``: an operand there
        must bind at least this tightly (or be parenthesized)."""

        if position == 0:  # left operand
            return self.prec if self.assoc == "left" else self.prec + 1
        if position == len(self.parts) - 1:  # right operand
            return self.prec if self.assoc == "right" else self.prec + 1
        return 0  # between keywords

    @property
    def closed(self) -> bool:
        return self.parts[0] != HOLE and self.parts[-1] != HOLE


def _template_vars(term: Term) -> List[Var]:
    if isinstance(term, Var):
        return [term]
    assert isinstance(term, Fun)
    out: List[Var] = []
    for arg in term.args:
        out.extend(_template_vars(arg))
    return out


@dataclass(frozen=True)
class Coercion:
    """Inside notations, a number or name where ``target`` is expected is
    wrapped by the unary ``symbol`` (e.g. ``anum : Nat -> AExp``)."""

    symbol: str
    source: str
    target: str


@dataclass(frozen=True)
class ProgramVariables:
    """Inside notations, a program variable's name where ``sort`` is
    expected stands for ``symbol(number)`` (e.g. ``avar(0)``)."""

    symbol: str
    sort: str


NotationDecl = Union[Notation, Coercion, ProgramVariables]


def infix(op: str, symbol: str, prec: int, assoc: str = "left", unicode: Optional[str] = None) -> Notation:
    """``_ op _`` for ``symbol(_, _)``."""

    return Notation(
        (HOLE, op, HOLE),
        Fun(symbol, (hole(0), hole(1))),
        prec,
        assoc,
        (HOLE, unicode, HOLE) if unicode else (),
    )


def prefix(op: str, symbol: str, prec: int, unicode: Optional[str] = None) -> Notation:
    """``op _`` for ``symbol(_)``."""

    return Notation((op, HOLE), Fun(symbol, (hole(0),)), prec, "right", (unicode, HOLE) if unicode else ())


def mixfix(
    form: str,
    template: "Term | str",
    prec: int = 100,
    assoc: str = "none",
    unicode: Optional[str] = None,
    program_variables: Sequence[int] = (),
) -> Notation:
    """A notation written as space-separated parts, e.g.
    ``mixfix("while _ do _ end", "cwhile")``. A ``str`` template is a
    symbol applied to the holes in order."""

    parts = tuple(form.split())
    if isinstance(template, str):
        count = sum(1 for p in parts if p == HOLE)
        template = Fun(template, tuple(hole(i) for i in range(count)))
    spelled = tuple(unicode.split()) if unicode else ()
    return Notation(parts, template, prec, assoc, spelled, tuple(program_variables))


_STRUCTURAL = ("|-", "(", ")", ",", ":")
_UNICODE_STRUCTURAL = {"⊢": "|-"}


class NotationTable:
    """The notations, coercions and program variables of an engine."""

    def __init__(self, decls: Iterable[NotationDecl] = ()) -> None:
        self.notations: List[Notation] = []
        self.coercions: Dict[str, Coercion] = {}
        self.program_variable_kinds: Dict[str, ProgramVariables] = {}
        self.program_variables: Dict[str, int] = {}
        self._by_parts: Dict[Tuple[str, ...], List[Notation]] = {}
        self._by_head: Dict[str, List[Notation]] = {}
        self._unicode: Dict[str, str] = dict(_UNICODE_STRUCTURAL)
        for decl in decls:
            self.add(decl)

    # -- declarations -------------------------------------------------------------

    def add(self, decl: NotationDecl) -> None:
        if isinstance(decl, Coercion):
            self.coercions[decl.target] = decl
            return
        if isinstance(decl, ProgramVariables):
            self.program_variable_kinds[decl.sort] = decl
            return
        same = self._by_parts.setdefault(decl.parts, [])
        if decl in same:
            return
        if same and (same[0].prec, same[0].assoc, same[0].program_variables) != (
            decl.prec,
            decl.assoc,
            decl.program_variables,
        ):
            raise ValueError(
                f"Notation {' '.join(decl.parts)} is already declared with a different "
                "precedence, associativity, or program-variable holes."
            )
        same.append(decl)
        self.notations.append(decl)
        self._by_head.setdefault(decl.head, []).append(decl)
        self._by_head[decl.head].sort(key=lambda n: -_size(n.template))
        for ascii_part, uni in zip(decl.parts, decl.unicode):
            if uni != ascii_part and ascii_part != HOLE:
                self._unicode[uni] = ascii_part

    def copy(self) -> "NotationTable":
        out = NotationTable([*self.notations, *self.coercions.values(), *self.program_variable_kinds.values()])
        out.program_variables = dict(self.program_variables)
        return out

    def declare_program_variables(self, *names: str) -> List[int]:
        """Number the program variables ``names`` (new names get the next
        free numbers); returns their numbers."""

        out = []
        for name in names:
            if name not in self.program_variables:
                used = set(self.program_variables.values())
                number = 0
                while number in used:
                    number += 1
                self.program_variables[name] = number
            out.append(self.program_variables[name])
        return out

    def program_variable_name(self, number: int) -> Optional[str]:
        for name, value in self.program_variables.items():
            if value == number:
                return name
        return None

    # -- lookup -------------------------------------------------------------------

    def forms(self, parts: Tuple[str, ...]) -> List[Notation]:
        return self._by_parts.get(parts, [])

    def by_head(self, symbol: str) -> List[Notation]:
        return self._by_head.get(symbol, [])

    @property
    def all_parts(self) -> List[Tuple[str, ...]]:
        return list(self._by_parts)

    def keywords(self) -> set[str]:
        return {p for parts in self._by_parts for p in parts if p != HOLE}

    def ascii_of(self, token: str) -> str:
        return self._unicode.get(token, token)


def _size(term: Term) -> int:
    return 1 + (sum(_size(a) for a in term.args) if isinstance(term, Fun) else 0)


def builtin_notations() -> List[NotationDecl]:
    """Equality and the logical connectives (``Bool``)."""

    return [
        infix("=", "eq", 50, "none"),
        infix("!=", "neq", 50, "none", unicode="≠"),
        prefix("~", "not", 40, unicode="¬"),
        infix("/\\", "and", 35, "left", unicode="∧"),
        infix("\\/", "or", 30, "left", unicode="∨"),
        infix("==>", "implies", 25, "right", unicode="⟹"),
    ]


def notation_table(engine: "EngineLike") -> NotationTable:
    """The engine's notation table (only the builtin notations if it has
    none of its own)."""

    table = getattr(engine, "notation", None)
    if isinstance(table, NotationTable):
        return table
    return NotationTable(builtin_notations())


def declare_program_variables(engine: "EngineLike", *names: str) -> List[Term]:
    """Declare program variables (numbered in order) and return their
    numbers as terms: ``x, y = declare_program_variables(engine, "x", "y")``."""

    return [numeral(n) for n in notation_table(engine).declare_program_variables(*names)]


# ---------------------------------------------------------------------------
# Numerals and sorts
# ---------------------------------------------------------------------------


def numeral(value: int) -> Term:
    out: Term = Fun("0", ())
    for _ in range(value):
        out = Fun("S", (out,))
    return out


def numeral_value(term: Term) -> Optional[int]:
    count = 0
    while isinstance(term, Fun) and term.symbol == "S" and len(term.args) == 1:
        count += 1
        term = term.args[0]
    if isinstance(term, Fun) and term.symbol == "0" and not term.args:
        return count
    return None


def _type_name(type_term: object) -> Optional[str]:
    return type_term.name if isinstance(type_term, TypeConst) else None


class _Sorts:
    """Sort lookups shared by the parser and the printer."""

    def __init__(self, engine: "EngineLike", ascribed: Optional[Dict[str, str]] = None) -> None:
        self.signatures: Dict[str, "SortSignature"] = dict(engine.sort_signatures)
        self.ascribed = ascribed or {}

    def result(self, symbol: str) -> Optional[str]:
        signature = self.signatures.get(symbol)
        return _type_name(signature.result_sort) if signature is not None else None

    def of(self, term: Term) -> Optional[str]:
        """The sort of ``term`` when its head or variable shows it."""

        if isinstance(term, Var):
            if term.sort is not None:
                return term.sort.split("[", 1)[0]
            return self.ascribed.get(term.name)
        assert isinstance(term, Fun)
        signature = self.signatures.get(term.symbol)
        if signature is None:
            return None
        result = signature.result_sort
        if isinstance(result, TypeConst):
            return result.name
        for arg_type, arg in zip(signature.arg_sorts, term.args):
            if arg_type == result:
                found = self.of(arg)
                if found is not None:
                    return found
        return None

    def hole_sorts(self, template: Term, args: Sequence[Optional[Term]]) -> List[Optional[str]]:
        """The expected sort of each hole of ``template``, given the terms
        already chosen for earlier holes (for polymorphic symbols)."""

        out: Dict[int, Optional[str]] = {}
        bound: Dict[str, Optional[str]] = {}

        def walk(term: Term) -> None:
            if not isinstance(term, Fun):
                return
            signature = self.signatures.get(term.symbol)
            for index, arg in enumerate(term.args):
                expected: Optional[str] = None
                if signature is not None and index < len(signature.arg_sorts):
                    arg_type = signature.arg_sorts[index]
                    if isinstance(arg_type, TypeConst):
                        expected = arg_type.name
                    elif isinstance(arg_type, TypeVar):
                        expected = bound.get(arg_type.name)
                if isinstance(arg, Var) and _is_hole(arg):
                    i = int(arg.name[1:])
                    out[i] = expected
                    chosen = args[i] if i < len(args) else None
                    var_type = signature.arg_sorts[index] if signature is not None else None
                    if isinstance(var_type, TypeVar) and chosen is not None:
                        bound.setdefault(var_type.name, self.of(chosen))
                else:
                    walk(arg)

        walk(template)
        return [out.get(i) for i in range(len(_template_vars(template)))]


def choose(table: NotationTable, sorts: _Sorts, parts: Tuple[str, ...], expected: Optional[str]) -> Optional[Notation]:
    """The notation the parser reads ``parts`` as where ``expected`` is
    expected; ``None`` for a lone keyword that is a function symbol."""

    forms = table.forms(parts)
    matching = [n for n in forms if sorts.result(n.head) == expected]
    if len(parts) == 1 and parts[0] in sorts.signatures:
        return matching[0] if matching and expected is not None else None
    if matching:
        return matching[0]
    if expected is not None:
        polymorphic = [n for n in forms if sorts.result(n.head) is None]
        if polymorphic:
            return polymorphic[0]
    return forms[0] if forms else None


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------


class ParseError(ValueError):
    """The text could not be parsed (or typed)."""


@dataclass(frozen=True)
class _Num:
    value: int


@dataclass(frozen=True)
class _Name:
    name: str


@dataclass(frozen=True)
class _Call:
    name: str
    args: Tuple["_Node", ...]


@dataclass(frozen=True)
class _Op:
    parts: Tuple[str, ...]
    args: Tuple["_Node", ...]


@dataclass(frozen=True)
class _Ascribe:
    node: "_Node"
    sort: str


_Node = Union[_Num, _Name, _Call, _Op, _Ascribe]

_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
_NUMBER = re.compile(r"\d+")


def tokenize(text: str, table: NotationTable) -> List[str]:
    symbols = {p for parts in table.all_parts for p in parts if p != HOLE and not _IDENT.fullmatch(p)}
    symbols |= set(_STRUCTURAL)
    symbols |= set(table._unicode)
    ordered = sorted(symbols, key=len, reverse=True)
    tokens: List[str] = []
    pos = 0
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        match = _IDENT.match(text, pos) or _NUMBER.match(text, pos)
        if match is not None:
            tokens.append(match.group())
            pos = match.end()
            continue
        for symbol in ordered:
            if text.startswith(symbol, pos):
                tokens.append(table.ascii_of(symbol))
                pos += len(symbol)
                break
        else:
            raise ParseError(f"Unexpected character {text[pos]!r} at {pos}: {text}")
    return tokens


class _Parser:
    def __init__(self, text: str, engine: "EngineLike", table: NotationTable) -> None:
        self.text = text
        self.table = table
        self.signatures = engine.sort_signatures
        self.tokens = tokenize(text, table)
        self.pos = 0
        self.keywords = table.keywords()
        leading: Dict[str, List[Tuple[str, ...]]] = {}
        following: Dict[str, List[Tuple[str, ...]]] = {}
        for parts in table.all_parts:
            if parts[0] == HOLE:
                if len(parts) > 1:
                    following.setdefault(parts[1], []).append(parts)
            else:
                leading.setdefault(parts[0], []).append(parts)
        self.leading = leading
        self.following = following

    def peek(self) -> Optional[str]:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self, expected: Optional[str] = None) -> str:
        token = self.peek()
        if token is None:
            raise ParseError(f"Unexpected end of input{f', expected {expected!r}' if expected else ''}: {self.text}")
        if expected is not None and token != expected:
            raise ParseError(f"Expected {expected!r}, found {token!r}: {self.text}")
        self.pos += 1
        return token

    def done(self) -> None:
        if self.peek() is not None:
            raise ParseError(f"Unexpected {self.peek()!r}: {self.text}")

    def expr(self, power: int = 0) -> _Node:
        left = self.nud()
        while True:
            token = self.peek()
            candidates = self.following.get(token or "", [])
            if not candidates:
                return left
            prec = self.table.forms(candidates[0])[0].prec
            if prec < power:
                return left
            left = self.rest(candidates, 1, [left])

    def rest(self, candidates: List[Tuple[str, ...]], index: int, args: List[_Node]) -> _Node:
        """Parse the remaining parts of a form; ``candidates`` share the parts
        before ``index``."""

        while True:
            done = [c for c in candidates if len(c) == index]
            going = [c for c in candidates if len(c) > index]
            if not going:
                break
            if all(c[index] == HOLE for c in going):
                powers = [self.table.forms(c)[0].hole_power(index) for c in going]
                args.append(self.expr(min(powers)))
                candidates, index = going, index + 1
                continue
            token = self.peek()
            matching = [c for c in going if c[index] == token]
            if matching:
                self.take()
                candidates, index = matching, index + 1
                continue
            if done:
                break
            wanted = sorted({c[index] for c in going if c[index] != HOLE})
            found = repr(token) if token is not None else "end of input"
            raise ParseError(f"Expected {' or '.join(repr(w) for w in wanted)}, found {found}: {self.text}")
        done = [c for c in candidates if len(c) == index]
        return _Op(done[0], tuple(args))

    def nud(self) -> _Node:
        token = self.take()
        if token == "(":
            inner = self.expr()
            if self.peek() == ":":
                self.take()
                inner = _Ascribe(inner, self.take())
            self.take(")")
            return inner
        if _NUMBER.fullmatch(token):
            return _Num(int(token))
        forms = self.leading.get(token)
        if forms:
            if token in self.signatures and self.peek() == "(":
                call = self.call(token)
                # if (b) then ... end: a parenthesized operand of a form.
                follow = [f for f in forms if len(f) > 2 and f[1] == HOLE and f[2] == self.peek()]
                if follow and len(call.args) == 1:
                    return self.rest(follow, 2, [call.args[0]])
                return call
            return self.rest(forms, 1, [])
        if not _IDENT.fullmatch(token) or (token in self.keywords and token not in self.signatures):
            raise ParseError(f"Unexpected {token!r}: {self.text}")
        if self.peek() == "(":
            return self.call(token)
        return _Name(token)

    def call(self, name: str) -> _Call:
        self.take("(")
        args: List[_Node] = []
        if self.peek() != ")":
            args.append(self.expr())
            while self.peek() == ",":
                self.take()
                args.append(self.expr())
        self.take(")")
        return _Call(name, tuple(args))


class _Elaborator:
    """Turn a parsed tree into a term, choosing notations by expected sort."""

    def __init__(self, engine: "EngineLike", table: NotationTable) -> None:
        self.engine = engine
        self.table = table
        self.ascribed: Dict[str, str] = {}
        self.sorts = _Sorts(engine, self.ascribed)

    def declare(self, node: _Node) -> None:
        """Declare the names in program-variable holes (``x := ...``)."""

        if isinstance(node, _Op):
            forms = self.table.forms(node.parts)
            holes = forms[0].program_variables if forms else ()
            for index, arg in enumerate(node.args):
                if index in holes and isinstance(arg, _Name):
                    self.table.declare_program_variables(arg.name)
                self.declare(arg)
        elif isinstance(node, _Call):
            for arg in node.args:
                self.declare(arg)
        elif isinstance(node, _Ascribe):
            self.declare(node.node)

    def term(self, node: _Node, expected: Optional[str] = None, inside: bool = False) -> Term:
        if isinstance(node, _Num):
            return self._wrap(numeral(node.value), expected, inside)
        if isinstance(node, _Name):
            return self.name(node.name, expected, inside)
        if isinstance(node, _Ascribe):
            if isinstance(node.node, _Name) and node.node.name not in self.sorts.signatures:
                known = self.ascribed.setdefault(node.node.name, node.sort)
                if known != node.sort:
                    raise ParseError(f"{node.node.name} is given two sorts: {known} and {node.sort}")
                return Var(node.node.name)
            return self.term(node.node, node.sort, False)
        if isinstance(node, _Call):
            return self.call(node)
        return self.op(node, expected)

    def _wrap(self, term: Term, expected: Optional[str], inside: bool) -> Term:
        coercion = self.table.coercions.get(expected or "") if inside else None
        if coercion is not None:
            return Fun(coercion.symbol, (term,))
        return term

    def name(self, name: str, expected: Optional[str], inside: bool) -> Term:
        kind = self.table.program_variable_kinds.get(expected or "") if inside else None
        if kind is not None and name in self.table.program_variables:
            return Fun(kind.symbol, (numeral(self.table.program_variables[name]),))
        signature = self.sorts.signatures.get(name)
        if signature is not None:
            if signature.arg_sorts:
                raise ParseError(f"{name} takes {len(signature.arg_sorts)} argument(s).")
            return Fun(name, ())
        return self._wrap(Var(name), expected, inside)

    def call(self, node: _Call) -> Term:
        signature = self.sorts.signatures.get(node.name)
        if signature is None:
            raise ParseError(f"Unknown function symbol {node.name!r}; register its signature first.")
        if len(node.args) != len(signature.arg_sorts):
            raise ParseError(f"{node.name} takes {len(signature.arg_sorts)} argument(s), got {len(node.args)}.")
        template = Fun(node.name, tuple(hole(i) for i in range(len(node.args))))
        args: List[Term] = []
        for index, arg in enumerate(node.args):
            expected = self.sorts.hole_sorts(template, args)[index]
            # A numeral is coerced to the argument's sort (``assign(1, 2)``);
            # names stay variables of the logic.
            args.append(self.term(arg, expected, isinstance(arg, _Num)))
        return Fun(node.name, tuple(args))

    def op(self, node: _Op, expected: Optional[str]) -> Term:
        notation = choose(self.table, self.sorts, node.parts, expected)
        if notation is None:
            return Fun(node.parts[0], ())
        forms = self.table.forms(node.parts)
        if expected is None and len(forms) > 1:
            # Nothing expected: the first form whose operands fit.
            for candidate in [notation] + [f for f in forms if f is not notation]:
                try:
                    term = self.build(node, candidate)
                    self.check(term)
                    return term
                except ParseError:
                    continue
        return self.build(node, notation)

    def check(self, term: Term) -> None:
        from .parse import _sorted_vars
        from .syntax import V

        _sorted_vars([term], self.engine, {n: V(n, s) for n, s in self.ascribed.items()})

    def build(self, node: _Op, notation: Notation) -> Term:
        args: List[Term] = []
        for index, arg in enumerate(node.args):
            if index in notation.program_variables:
                args.append(self.program_variable(arg))
                continue
            sort = self.sorts.hole_sorts(notation.template, args)[index]
            args.append(self.term(arg, sort, True))
        return apply_subst(notation.template, {hole(i): a for i, a in enumerate(args)})

    def program_variable(self, node: _Node) -> Term:
        if isinstance(node, _Num):
            return numeral(node.value)
        if isinstance(node, _Name):
            return numeral(self.table.declare_program_variables(node.name)[0])
        raise ParseError("Expected a program variable name.")


def parse_tree(text: str, engine: "EngineLike") -> Tuple[_Parser, NotationTable]:
    table = notation_table(engine)
    return _Parser(text, engine, table), table


# ---------------------------------------------------------------------------
# Printing
# ---------------------------------------------------------------------------


class _Printer:
    def __init__(self, engine: "EngineLike", table: NotationTable, unicode: bool) -> None:
        self.table = table
        self.sorts = _Sorts(engine)
        self.unicode = unicode
        self.constants = {name for name, sig in self.sorts.signatures.items() if not sig.arg_sorts}
        self.keywords = table.keywords()

    def term(self, term: Term, expected: Optional[str], inside: bool, power: int) -> str:
        if isinstance(term, Var):
            return self.var(term, expected, inside)
        assert isinstance(term, Fun)
        value = numeral_value(term)
        if value is not None:
            return str(value)
        if inside:
            short = self.object_atom(term, expected)
            if short is not None:
                return short
        for notation in self.table.by_head(term.symbol):
            text = self.notation(term, notation, expected, power)
            if text is not None:
                return text
        return self.call(term)

    def var(self, var: Var, expected: Optional[str], inside: bool) -> str:
        if inside and expected is not None and (
            expected in self.table.coercions or expected in self.table.program_variable_kinds
        ):
            return f"({var.name} : {var.sort or expected})"
        return var.name

    def object_atom(self, term: Fun, expected: Optional[str]) -> Optional[str]:
        """A coerced number or name, or a named program variable."""

        coercion = self.table.coercions.get(expected or "")
        if coercion is not None and term.symbol == coercion.symbol and len(term.args) == 1:
            arg = term.args[0]
            value = numeral_value(arg)
            if value is not None:
                return str(value)
            if (
                isinstance(arg, Var)
                and arg.name not in self.table.program_variables
                and arg.name not in self.constants
                and arg.name not in self.keywords
            ):
                return arg.name
        kind = self.table.program_variable_kinds.get(expected or "")
        if kind is not None and term.symbol == kind.symbol and len(term.args) == 1:
            value = numeral_value(term.args[0])
            name = self.table.program_variable_name(value) if value is not None else None
            if name is not None:
                return name
        return None

    def notation(self, term: Fun, notation: Notation, expected: Optional[str], power: int) -> Optional[str]:
        from .syntax import match

        bindings = match(notation.template, term)
        if bindings is None:
            return None
        args = [bindings[hole(i)] for i in range(notation.holes)]
        for index in notation.program_variables:
            value = numeral_value(args[index])
            if value is None:
                return None
        chosen = choose(self.table, self.sorts, notation.parts, expected)
        ascribe = None
        if chosen is not notation:
            result = self.sorts.result(notation.head)
            if result is None or choose(self.table, self.sorts, notation.parts, result) is not notation:
                return None
            ascribe = result
        sorts = self.sorts.hole_sorts(notation.template, args)
        spelled = notation.unicode if self.unicode and notation.unicode else notation.parts
        pieces: List[str] = []
        hole_index = 0
        for position, part in enumerate(notation.parts):
            if part != HOLE:
                pieces.append(spelled[position])
                continue
            arg = args[hole_index]
            if hole_index in notation.program_variables:
                value = numeral_value(arg)
                name = self.table.program_variable_name(value) if value is not None else None
                pieces.append(name if name is not None else str(value))
            else:
                operand_power = notation.hole_power(position)
                if position == 1 and len(notation.parts) == 2 and notation.parts[0] != HOLE:
                    operand_power = 100  # ~(x = y), not ~x = y
                pieces.append(self.term(arg, sorts[hole_index], True, operand_power))
            hole_index += 1
        text = _join(pieces, notation)
        if ascribe is not None:
            return f"({text} : {ascribe})"
        if not notation.closed and notation.prec < power:
            return f"({text})"
        return text

    def call(self, term: Fun) -> str:
        if not term.args:
            return term.symbol
        template = Fun(term.symbol, tuple(hole(i) for i in range(len(term.args))))
        sorts = self.sorts.hole_sorts(template, term.args)
        inner = ", ".join(self.term(a, s, False, 0) for a, s in zip(term.args, sorts))
        return f"{term.symbol}({inner})"


def _join(pieces: Sequence[str], notation: Notation) -> str:
    if len(notation.parts) == 2 and notation.parts[0] != HOLE and not _IDENT.fullmatch(notation.parts[0]):
        return f"{pieces[0]}{pieces[1]}"  # ~p
    if len(notation.parts) == 3 and notation.parts[1] == ";":
        return f"{pieces[0]}; {pieces[2]}"
    return " ".join(pieces)


def object_sort(table: NotationTable, sort: Optional[str]) -> bool:
    """Whether ``sort`` is an object-language sort (it has a coercion or
    program variables), whose terms use object syntax even at the top."""

    return sort is not None and (sort in table.coercions or sort in table.program_variable_kinds)


class Formatter:
    """Formats terms for messages: in the engine's notation, or as raw
    terms when there is no engine."""

    def __init__(self, engine: "Optional[EngineLike]" = None, unicode: bool = False) -> None:
        self.unicode = unicode
        self._printer = _Printer(engine, notation_table(engine), unicode) if engine is not None else None

    def term(self, term: Term, sort: Optional[str] = None) -> str:
        if self._printer is None:
            return str(term)
        inside = object_sort(self._printer.table, sort)
        return self._printer.term(term, sort, inside, 0)

    def formula(self, term: Term) -> str:
        """A Boolean term (``eq(a, b)`` shows as ``a = b``)."""

        if self._printer is None:
            if isinstance(term, Fun) and term.symbol == "eq" and len(term.args) == 2:
                return f"{term.args[0]} = {term.args[1]}"
            return str(term)
        return self._printer.term(term, "Bool", False, 0)

    def equation(self, left: Term, right: Term) -> str:
        if self._printer is None:
            return f"{left} = {right}"
        if right == Fun("true", ()):
            return self.formula(left) if self._is_formula(left) else self.formula(Fun("eq", (left, right)))
        return self.formula(Fun("eq", (left, right)))

    def disequation(self, left: Term, right: Term) -> str:
        if self._printer is None:
            return f"{left} != {right}"
        return self.formula(Fun("neq", (left, right)))

    def hypothesis(self, hyp: "Hyp") -> str:
        """A kernel hypothesis; a schematic one is shown as a rule
        (``forall n s. l = r if p``)."""

        text = self.equation(hyp.concl.lhs, hyp.concl.rhs)
        if hyp.premises:
            text += " if " + ", ".join(self.equation(p.lhs, p.rhs) for p in hyp.premises)
        if hyp.bound:
            text = f"forall {' '.join(v.name for v in hyp.bound)}. {text}"
        return text

    def theorem(self, thm: "Theorem") -> str:
        """``hyps |- l = r``; schematic hypotheses are shown as rules."""

        turnstile = "⊢" if self.unicode else "|-"
        hyps = [self.hypothesis(hyp) for hyp in sorted(thm.hyps, key=str)]
        concl = self.equation(thm.concl.lhs, thm.concl.rhs)
        return f"{', '.join(hyps)} {turnstile} {concl}" if hyps else f"{turnstile} {concl}"

    def _is_formula(self, term: Term) -> bool:
        assert self._printer is not None
        return self._printer.sorts.of(term) == "Bool"


def pretty(term: Term, engine: "EngineLike", sort: Optional[str] = None, unicode: bool = False) -> str:
    """``term`` in the engine's notation; ``sort`` is the sort expected where
    it appears (it decides between notations with the same written form)."""

    table = notation_table(engine)
    printer = _Printer(engine, table, unicode)
    return printer.term(term, sort, object_sort(table, sort), 0)


def pretty_theorem(thm: "Theorem", engine: "EngineLike", unicode: bool = False) -> str:
    """A kernel theorem ``hyps |- l = r`` in the engine's notation."""

    return Formatter(engine, unicode).theorem(thm)


def pretty_equation(left: Term, right: Term, engine: "EngineLike", unicode: bool = False) -> str:
    """``left = right`` in the engine's notation."""

    return pretty(Fun("eq", (left, right)), engine, "Bool", unicode)


def pretty_clause(clause: "Clause", engine: "EngineLike", unicode: bool = False) -> str:
    """A clause as text that :func:`~fiddlehead.parse.parse` reads back:
    ``hyp, ... |- goal``."""

    printer = _Printer(engine, notation_table(engine), unicode)
    hyps: List[str] = []
    for left, right in clause.assumptions:
        if right == Fun("true", ()):
            hyps.append(printer.term(left, "Bool", False, 0))
        else:
            hyps.append(printer.term(Fun("eq", (left, right)), "Bool", False, 0))
    for left, right in clause.disequalities:
        hyps.append(printer.term(Fun("neq", (left, right)), "Bool", False, 0))
    goal = printer.term(clause.goal, "Bool", False, 0)
    turnstile = "⊢" if unicode else "|-"
    return f"{', '.join(hyps)} {turnstile} {goal}" if hyps else goal


__all__ = [
    "Coercion",
    "Formatter",
    "Notation",
    "NotationTable",
    "ParseError",
    "ProgramVariables",
    "builtin_notations",
    "declare_program_variables",
    "hole",
    "infix",
    "mixfix",
    "notation_table",
    "numeral",
    "prefix",
    "pretty",
    "pretty_clause",
    "pretty_equation",
    "pretty_theorem",
]
