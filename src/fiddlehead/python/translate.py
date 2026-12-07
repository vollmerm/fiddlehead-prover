"""From the source of a Python function to defining equations.

The body is run symbolically, with a variable for each argument. Where it
needs to know which constructor built a value (``match xs``, ``n == 0``,
``xs[1:]``), translation stops and starts again once per constructor, with
the variable replaced by that constructor. What is returned in each case is
the right-hand side of one equation, so the equations never overlap and the
first matching ``case`` wins, as in Python::

    def rev(xs: list[A]) -> list[A]:
        match xs:
            case []:         return []                 rev(nil) = nil
            case [x, *rest]: return rev(rest) + [x]    rev(cons(x, rest)) = ...

A case analysis on a computed value, such as ``match lookup(k, table)``,
becomes a helper function that takes the value as an argument. Conditions
that cases cannot decide, such as ``x <= y``, become ``if`` terms.

Nothing here is trusted by the kernel, which checks the equations as it
does any definition. A mistake here would mean that they describe a
different function, which is why definitions are also tested against Python.
"""

from __future__ import annotations

import ast
import builtins
import types
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from typing import Any, Callable, Dict, FrozenSet, Iterator, List, NoReturn, Optional, Protocol
from typing import Sequence, Tuple, Union

from ..rewrite import term_vars
from ..syntax import Fun, Term, TypeConst, TypeTerm, TypeVar, Var, add, append, apply_subst, cons
from ..syntax import eq, false, fn, if_, length, mul, nil, not_, true, zero
from ..validation import SortSignature, _apply_type_subst, _unify_types
from .types import BOOL, NAT, ClassInfo, TypeScope, constructors, is_tuple, list_of, numeral
from .types import option_of, show_type, strip_successors, tuple_names, tuple_type

#: Comparing a variable with a number up to this splits it into cases.
SPLIT_LIMIT = 4
MAX_EQUATIONS = 200
MAX_NUMBER = 100

leq, lt, sub = fn("leq"), fn("lt"), fn("sub")
none, some = Fun("none", ()), fn("some")


class TranslationError(ValueError):
    """A function uses something that cannot be translated."""


def monus(x: int, y: int) -> int:
    """Subtraction that stops at zero: ``monus(2, 5) == 0``."""

    return max(x - y, 0)


def implies(p: bool, q: bool) -> bool:
    """``q`` holds if ``p`` does."""

    return (not p) or q


@dataclass(frozen=True)
class FunctionInfo:
    """A function that can be called: its symbol and typed parameters."""

    key: str
    symbol: str
    params: Tuple[str, ...]
    signature: SortSignature


@dataclass(frozen=True)
class Definition:
    """Equations for one symbol, ready for the kernel."""

    symbol: str
    signature: SortSignature
    equations: Tuple[Tuple[Term, Term], ...]


class Scope(TypeScope, Protocol):
    """What the translator asks of its surroundings."""

    def resolve(self, name: str) -> Any:
        """The object a global name refers to (``KeyError`` if none)."""

    def function(self, obj: Any) -> Optional[FunctionInfo]: ...

    def class_info(self, cls: type) -> Optional[ClassInfo]: ...

    def fresh_symbol(self, name: str) -> str: ...


@dataclass(frozen=True)
class Source:
    """A function's parsed source and where it came from."""

    name: str
    node: ast.FunctionDef
    text: str
    first_line: int
    local_names: FrozenSet[str]

    def error(self, message: str, node: Optional[ast.AST] = None) -> TranslationError:
        line = getattr(node, "lineno", None)
        if line is None:
            return TranslationError(f"{self.name}: {message}")
        code = self.text.splitlines()[line - 1].strip()
        return TranslationError(
            f"{self.name}, line {self.first_line + line - 1}: {message}\n    {code}"
        )


@dataclass(frozen=True)
class Val:
    term: Term
    type: TypeTerm


class _NeedCases(Exception):
    """Translation cannot go on without knowing ``value``'s constructor."""

    def __init__(self, value: Val) -> None:
        super().__init__(str(value.term))
        self.value = value


Condition = Union[bool, Term]
Env = Dict[str, Optional[Val]]  # None: the name may be unassigned here


def rigid(type_term: TypeTerm) -> TypeTerm:
    """A function's own type variables, as fixed unknown types."""

    if isinstance(type_term, TypeVar):
        return TypeConst("'" + type_term.name)
    assert isinstance(type_term, TypeConst)
    return TypeConst(type_term.name, tuple(rigid(a) for a in type_term.args))


def flexible(type_term: TypeTerm) -> TypeTerm:
    """Undo :func:`rigid`."""

    if isinstance(type_term, TypeVar):
        return type_term
    assert isinstance(type_term, TypeConst)
    if type_term.name.startswith("'"):
        return TypeVar(type_term.name[1:])
    return TypeConst(type_term.name, tuple(flexible(a) for a in type_term.args))


def _negate(condition: Condition) -> Condition:
    if isinstance(condition, bool):
        return not condition
    if isinstance(condition, Fun) and condition.symbol == "not":
        return condition.args[0]
    return not_(condition)


def _as_term(condition: Condition) -> Term:
    if isinstance(condition, bool):
        return true if condition else false
    return condition


def _as_condition(term: Term) -> Condition:
    if term in (true, false):
        return term == true
    return term


def _both(left: Condition, right: Condition) -> Condition:
    if left is False or right is False:
        return False
    if left is True:
        return right
    return left if right is True else fn("and")(left, right)


def _either(left: Condition, right: Condition) -> Condition:
    if left is True or right is True:
        return True
    if left is False:
        return right
    return left if right is False else fn("or")(left, right)


_UNSUPPORTED = {
    ast.For: "loops are not supported; use recursion",
    ast.While: "loops are not supported; use recursion",
    ast.AugAssign: "updating a variable in place is not supported; write x = x + 1",
    ast.Raise: "raise is not supported; return None (and an Optional type) for a failure",
    ast.Assert: "assert is not supported",
    ast.FunctionDef: "functions inside functions are not supported",
    ast.Lambda: "lambda is not supported",
    ast.ListComp: "comprehensions are not supported; use recursion",
    ast.GeneratorExp: "comprehensions are not supported; use recursion",
}


class _Run:
    """One symbolic run of a function body."""

    def __init__(
        self,
        source: Source,
        scope: Scope,
        result: TypeTerm,
        abstracted: Dict[Term, Term],
        split: bool = True,
        self_info: Optional[FunctionInfo] = None,
    ) -> None:
        self.source = source
        self.scope = scope
        self.result = result
        self.abstracted = abstracted
        self.split = split
        self.self_info = self_info
        self.types: Dict[TypeVar, TypeTerm] = {}
        self.seen: List[Tuple[TypeTerm, ast.AST]] = []
        self.names: Dict[Var, str] = {}
        self.known: List[Tuple[Term, bool]] = []
        self.known_leq: List[Tuple[Term, Term]] = []
        self.uses: Dict[str, str] = {}
        self.counter = 0

    # -- types -----------------------------------------------------------------

    def fail(self, message: str, node: Optional[ast.AST] = None) -> NoReturn:
        raise self.source.error(message, node)

    def meta(self) -> TypeVar:
        self.counter += 1
        return TypeVar(f"?{self.counter}")

    def resolve(self, type_term: TypeTerm) -> TypeTerm:
        return _apply_type_subst(type_term, self.types)

    def head(self, value: Val) -> Optional[str]:
        resolved = self.resolve(value.type)
        return resolved.name if isinstance(resolved, TypeConst) else None

    def unify(self, actual: TypeTerm, expected: TypeTerm, node: ast.AST) -> None:
        try:
            _unify_types(actual, expected, self.types, "type")
        except ValueError:
            self.fail(
                f"expected {show_type(self.resolve(expected))}, "
                f"found {show_type(self.resolve(actual))}",
                node,
            )

    def val(self, term: Term, type_term: TypeTerm) -> Val:
        return Val(self.abstracted.get(term, term), type_term)

    def coerce(self, value: Val, expected: TypeTerm, node: ast.AST) -> Val:
        """``value`` as an ``expected``: an ``A`` is also an ``Optional[A]``,
        and an ``Optional[A]`` that cannot be ``None`` is an ``A``."""

        want = self.resolve(expected)
        if isinstance(want, TypeConst) and self.head(value) is not None:
            optional = self.head(value) == "Option"
            if want.name == "Option" and not optional:
                self.unify(value.type, want.args[0], node)
                return Val(some(value.term), want)
            if want.name != "Option" and optional:
                value = self.narrow(value, node)
        self.unify(value.type, want, node)
        return value

    def narrow(self, value: Val, node: ast.AST) -> Val:
        """The ``A`` in an ``Optional[A]`` that is not ``None`` here."""

        if self.head(value) != "Option":
            return value
        symbol, args = self.force(value, node)
        if symbol == "none":
            self.fail("this may be None here", node)
        return args[0]

    def join(self, left: Val, right: Val, node: ast.AST) -> Tuple[Val, Val]:
        """Two values at a common type."""

        if self.head(left) == "Option":
            return left, self.coerce(right, left.type, node)
        left = self.coerce(left, right.type, node)
        return left, self.coerce(right, left.type, node)

    def finish(self) -> None:
        """Reject Optional[Optional[A]]: in Python both ``None``s are the
        same, in the logic they are not."""

        def nested(t: TypeTerm) -> bool:
            if not isinstance(t, TypeConst):
                return False
            if t.name == "Option" and isinstance(t.args[0], TypeConst) and t.args[0].name == "Option":
                return True
            return any(nested(a) for a in t.args)

        for type_term, node in self.seen:
            if nested(self.resolve(type_term)):
                self.fail("this has type Optional[Optional[...]], which is not supported", node)

    # -- constructors ------------------------------------------------------------

    def force(self, value: Val, node: ast.AST) -> Tuple[str, List[Val]]:
        """The constructor that built ``value`` and its arguments."""

        resolved = self.resolve(value.type)
        cases = dict(constructors(resolved, self.scope.logic) or ())
        term = value.term
        if isinstance(term, Fun) and term.symbol in cases:
            return term.symbol, [self.val(a, t) for a, t in zip(term.args, cases[term.symbol])]
        if not cases:
            self.fail(f"cannot look inside a value of type {show_type(resolved)}", node)
        if not self.split:
            self.fail(
                "a theorem cannot look inside its variables; define a function that does, "
                "and use it here",
                node,
            )
        raise _NeedCases(Val(term, resolved))

    def components(self, value: Val, node: ast.AST) -> List[Val]:
        """The parts of a tuple."""

        resolved = self.resolve(value.type)
        assert isinstance(resolved, TypeConst)
        count, term = len(resolved.args), value.term
        symbol = tuple_names(count)[1]
        known = isinstance(term, Fun) and term.symbol == symbol
        if known or (isinstance(term, Var) and self.split):
            return self.force(value, node)[1]
        parts = ["fst", "snd"] if count == 2 else [f"{symbol}_{i + 1}" for i in range(count)]
        return [
            self.val(Fun(self.scope.feature(p), (term,)), t) for p, t in zip(parts, resolved.args)
        ]

    def is_tuple(self, value: Val) -> bool:
        return is_tuple(self.resolve(value.type))

    def tuple_length(self, value: Val) -> int:
        resolved = self.resolve(value.type)
        assert isinstance(resolved, TypeConst)
        return len(resolved.args)

    def uncons(self, value: Val, node: ast.AST) -> Optional[Tuple[Val, Val]]:
        symbol, args = self.force(value, node)
        return None if symbol == "nil" else (args[0], args[1])

    # -- what is known -------------------------------------------------------------

    @contextmanager
    def assuming(self, condition: Condition, holds: bool = True) -> Iterator[None]:
        mark, mark_leq = len(self.known), len(self.known_leq)
        self._learn(condition, holds)
        try:
            yield
        finally:
            del self.known[mark:], self.known_leq[mark_leq:]

    def decide(self, condition: Condition) -> Condition:
        """``condition``, or its value if an enclosing test settled it."""

        if isinstance(condition, bool):
            return condition
        if isinstance(condition, Fun) and condition.symbol == "not":
            return _negate(self.decide(condition.args[0]))
        for term, holds in self.known:
            if term == condition:
                return holds
            if isinstance(term, Fun) and isinstance(condition, Fun):
                if {term.symbol, condition.symbol} == {"leq", "lt"} and term.args == condition.args[::-1]:
                    return not holds  # x < y is the opposite of y <= x
        return condition

    def _learn(self, c: Condition, holds: bool) -> None:
        if isinstance(c, bool):
            return
        self.known.append((c, holds))
        if not isinstance(c, Fun):
            return
        if c.symbol == "not":
            self._learn(c.args[0], not holds)
        elif c.symbol == ("and" if holds else "or"):
            for arg in c.args:
                self._learn(arg, holds)
        elif c.symbol in ("leq", "lt"):
            a, b = c.args if holds else reversed(c.args)
            self.known_leq.append((a, b))
            if holds == (c.symbol == "lt"):
                self.known_leq.append((Fun("S", (a,)), b))
        elif c.symbol == "eq" and holds:
            self.known_leq += [(c.args[0], c.args[1]), (c.args[1], c.args[0])]
        elif c.symbol == "eq" and c.args[1] == zero:
            self.known_leq.append((numeral(1), c.args[0]))

    def is_known_leq(self, a: Term, b: Term) -> bool:
        if a == b or (a, b) in self.known_leq:
            return True
        count, base = strip_successors(a)
        if base != zero:
            return False
        return any(
            right == b and strip_successors(left)[1] == zero and strip_successors(left)[0] >= count
            for left, right in self.known_leq
        )

    # -- comparisons -----------------------------------------------------------------

    def _ask(self, term: Term, type_term: TypeTerm) -> None:
        """Split ``term`` into cases if it is a variable (or the length of
        one): its cases decide a comparison."""

        if not self.split:
            return
        if isinstance(term, Fun) and term.symbol == "length" and isinstance(term.args[0], Var):
            raise _NeedCases(Val(term.args[0], list_of(self.meta())))
        if isinstance(term, Var):
            raise _NeedCases(Val(term, self.resolve(type_term)))

    def equal(self, a: Term, b: Term, type_term: TypeTerm) -> Condition:
        if a == b:
            return True
        ctors = self.scope.logic.constructors
        a_ctor = isinstance(a, Fun) and a.symbol in ctors
        b_ctor = isinstance(b, Fun) and b.symbol in ctors
        resolved = self.resolve(type_term)
        if a_ctor and b_ctor:
            assert isinstance(a, Fun) and isinstance(b, Fun)
            if a.symbol != b.symbol:
                return False
            cases = dict(constructors(resolved, self.scope.logic) or ())
            if len(a.args) == 1:
                return self.equal(a.args[0], b.args[0], cases[a.symbol][0])
            if self._apart(a, b):
                return False
            return eq(a, b)
        if a_ctor:
            a, b = b, a
        if resolved == BOOL and b in (true, false):
            return a if b == true else _negate(a)
        if a_ctor or b_ctor:
            assert isinstance(b, Fun)
            count, base = strip_successors(b)
            if not b.args or (base == zero and count <= SPLIT_LIMIT):
                self._ask(a, resolved)
        return eq(a, b)

    def _apart(self, a: Term, b: Term) -> bool:
        ctors = self.scope.logic.constructors
        if not (isinstance(a, Fun) and isinstance(b, Fun)):
            return False
        if a.symbol not in ctors or b.symbol not in ctors:
            return False
        return a.symbol != b.symbol or any(self._apart(x, y) for x, y in zip(a.args, b.args))

    def at_most(self, a: Term, b: Term, strict: bool) -> Condition:
        """``a <= b``, or ``a < b`` if ``strict``."""

        (m, x), (n, y) = strip_successors(a), strip_successors(b)
        common = min(m, n)
        m, n = m - common, n - common
        low = m + strict  # low + x <= n + y
        if x == zero and low <= n:
            return True
        if x == y:
            return low <= n
        if y == zero and low > n:
            return False
        if y == zero and n <= SPLIT_LIMIT:
            self._ask(x, NAT)
        if x == zero and low <= SPLIT_LIMIT:
            self._ask(y, NAT)
        return (lt if strict else leq)(numeral(m, x), numeral(n, y))

    def minus(self, a: Term, b: Term, node: ast.AST) -> Term:
        known = self.is_known_leq(b, a)
        (m, x), (n, y) = strip_successors(a), strip_successors(b)
        common = min(m, n)
        a, b = numeral(m - common, x), numeral(n - common, y)
        if a == b:
            return zero
        if b == zero:
            return a
        if known or self.is_known_leq(b, a):
            return sub(a, b)
        if y == zero and n - common <= SPLIT_LIMIT:
            self._ask(a, NAT)
        self.fail(
            "this subtraction could go below zero; test for that first, "
            "or use monus(x, y), which stops at zero",
            node,
        )

    def compare(self, op: ast.cmpop, left: Val, right: Val, node: ast.AST) -> Condition:
        if isinstance(op, (ast.In, ast.NotIn)):
            right = self.narrow(right, node)
            self.unify(right.type, list_of(self.meta()), node)
            resolved = self.resolve(right.type)
            assert isinstance(resolved, TypeConst)
            left = self.coerce(left, resolved.args[0], node)
            found: Condition = False
            if right.term != nil:
                found = Fun(self.scope.feature("member"), (left.term, right.term))
            return _negate(found) if isinstance(op, ast.NotIn) else found
        if isinstance(op, (ast.Is, ast.IsNot)) and right.term != none:
            self.fail("`is` can only be used with None; use ==", node)
        if isinstance(op, (ast.Eq, ast.NotEq, ast.Is, ast.IsNot)):
            left, right = self.join(left, right, node)
            same = self.equal(left.term, right.term, left.type)
            return _negate(same) if isinstance(op, (ast.NotEq, ast.IsNot)) else same
        a, b = self.coerce(left, NAT, node).term, self.coerce(right, NAT, node).term
        if isinstance(op, (ast.Gt, ast.GtE)):
            a, b = b, a
        return self.at_most(a, b, isinstance(op, (ast.Lt, ast.Gt)))

    # -- conditions ------------------------------------------------------------------

    def condition(self, node: ast.expr, env: Env, strict: bool = False) -> Condition:
        """``node`` as a condition. Lists and numbers count as conditions
        unless ``strict`` (where ``xs and ys`` would return a list)."""

        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            return _negate(self.condition(node.operand, env))
        if isinstance(node, ast.BoolOp):
            conjunction = isinstance(node.op, ast.And)
            first = self.condition(node.values[0], env, strict)
            if first is (not conjunction):
                return first
            if len(node.values) == 1:
                return first
            rest = ast.copy_location(ast.BoolOp(node.op, node.values[1:]), node)
            with self.assuming(first, conjunction):
                second = self.condition(rest, env, strict)
            return (_both if conjunction else _either)(first, second)
        if isinstance(node, ast.Compare):
            out: Condition = True
            left = self.expr(node.left, env)
            for op, right_node in zip(node.ops, node.comparators):
                right = self.expr(right_node, env)
                out = _both(out, self.compare(op, left, right, node))
                left = right
            return self._abstract(out)
        if isinstance(node, ast.Call) and self._callee(node, env) is isinstance:
            return self._isinstance(node, env)
        value = self.expr(node, env)
        kind = self.head(value)
        if kind == "Bool":
            return _as_condition(value.term)
        if not strict and kind == "List":
            return _negate(self.equal(value.term, nil, value.type))
        if not strict and kind == "Nat":
            return _negate(self.equal(value.term, zero, NAT))
        if kind == "Option":
            self.fail("write `is not None` to test an Optional", node)
        self.fail(f"expected bool, found {show_type(self.resolve(value.type))}", node)

    def _abstract(self, condition: Condition) -> Condition:
        if isinstance(condition, bool):
            return condition
        return _as_condition(self.abstracted.get(condition, condition))

    def _isinstance(self, node: ast.Call, env: Env) -> Condition:
        if len(node.args) != 2 or node.keywords:
            self.fail("isinstance takes a value and a class", node)
        value = self.narrow_for_class(self.expr(node.args[0], env), node)
        if value is None:
            return False
        second = node.args[1]
        symbols = set()
        for item in second.elts if isinstance(second, ast.Tuple) else [second]:
            symbols.add(self._class(item, env, value, node).symbol)
        return self.force(value, node)[0] in symbols

    def narrow_for_class(self, value: Val, node: ast.AST) -> Optional[Val]:
        """Look through Optional; ``None`` if the value is ``None``."""

        if self.head(value) != "Option":
            return value
        symbol, args = self.force(value, node)
        return None if symbol == "none" else args[0]

    def _class(self, node: ast.expr, env: Env, value: Val, where: ast.AST) -> ClassInfo:
        cls = self._global(node, env)
        info = self.scope.class_info(cls) if isinstance(cls, type) else None
        if info is None or info.sort != self.head(value):
            self.fail(
                f"{ast.unparse(node)} is not a class of {show_type(self.resolve(value.type))}", where
            )
        return info

    # -- expressions -------------------------------------------------------------------

    def expr(self, node: ast.expr, env: Env, expected: Optional[TypeTerm] = None) -> Val:
        value = self._expr(node, env, expected)
        value = self.val(value.term, value.type)
        if expected is not None:
            value = self.coerce(value, expected, node)
        self.seen.append((value.type, node))
        return value

    def _expr(self, node: ast.expr, env: Env, expected: Optional[TypeTerm]) -> Val:
        match node:
            case ast.Constant(value=bool(b)):
                return Val(true if b else false, BOOL)
            case ast.Constant(value=int(n)):
                if n > MAX_NUMBER:
                    self.fail(f"numbers above {MAX_NUMBER} are not supported", node)
                return Val(numeral(n), NAT)
            case ast.Constant(value=None):
                self.scope.feature("none")
                return Val(none, option_of(self.meta()))
            case ast.Constant(value=value):
                self.fail(f"values of type {type(value).__name__} are not supported", node)
            case ast.UnaryOp(op=ast.USub()):
                self.fail("negative numbers are not supported", node)
            case ast.Name(id=name):
                if name in env or name in self.source.local_names:
                    bound = env.get(name)
                    if bound is None:
                        self.fail(f"{name} may not have a value here", node)
                    if isinstance(bound.term, Fun) and bound.term.symbol == "some":
                        return self.narrow(bound, node)
                    return bound
                self._global(node, env)
                self.fail(f"{name} is not an argument or local variable", node)
            case ast.List(elts=items):
                return self._list(items, env, expected, node)
            case ast.Tuple(elts=items):
                return self._tuple(items, env, expected, node)
            case ast.BinOp(left=left, op=op, right=right):
                return self._binary(left, op, right, env, expected, node)
            case ast.BoolOp() | ast.Compare() | ast.UnaryOp(op=ast.Not()):
                return Val(_as_term(self.condition(node, env, strict=True)), BOOL)
            case ast.IfExp(test=test, body=body, orelse=orelse):
                condition = self.condition(test, env)
                if isinstance(condition, bool):
                    return self.expr(body if condition else orelse, env, expected)
                with self.assuming(condition):
                    first = self.expr(body, env, expected)
                with self.assuming(condition, False):
                    second = self.expr(orelse, env, expected)
                first, second = self.join(first, second, node)
                return Val(if_(condition, first.term, second.term), first.type)
            case ast.Attribute(value=inner, attr=attr):
                return self._field(self.expr(inner, env), attr, node)
            case ast.Subscript(value=inner, slice=index):
                return self._index(self.narrow(self.expr(inner, env), node), index, node)
            case ast.Call():
                return self._call(node, env)
        self.fail(_UNSUPPORTED.get(type(node), f"`{ast.unparse(node)}` is not supported"), node)

    def _list(
        self, items: Sequence[ast.expr], env: Env, expected: Optional[TypeTerm], node: ast.AST
    ) -> Val:
        want = self.resolve(expected) if expected is not None else None
        if isinstance(want, TypeConst) and want.name == "Option":
            want = want.args[0]
        element: TypeTerm = self.meta()
        if isinstance(want, TypeConst) and want.name == "List":
            element = want.args[0]
        parts = [
            (True, self.expr(i.value, env, list_of(element)).term)
            if isinstance(i, ast.Starred)
            else (False, self.expr(i, env, element).term)
            for i in items
        ]
        out: Term = nil
        for index, (starred, term) in enumerate(reversed(parts)):
            if not starred:
                out = cons(term, out)
            else:
                out = term if index == 0 else self._append(term, out)
        return Val(out, list_of(element))

    @staticmethod
    def _append(left: Term, right: Term) -> Term:
        """``left + right``, worked out if ``left`` is a list display."""

        items, rest = [], left
        while isinstance(rest, Fun) and rest.symbol == "cons":
            items.append(rest.args[0])
            rest = rest.args[1]
        if rest != nil:
            return append(left, right)
        for item in reversed(items):
            right = cons(item, right)
        return right

    def _tuple(
        self, items: Sequence[ast.expr], env: Env, expected: Optional[TypeTerm], node: ast.AST
    ) -> Val:
        if len(items) < 2 or any(isinstance(i, ast.Starred) for i in items):
            self.fail("tuples must have a fixed length of at least two", node)
        self.scope.tuples(len(items))
        want = self.resolve(expected) if expected is not None else None
        if isinstance(want, TypeConst) and want.name == "Option":
            want = want.args[0]
        wants: Sequence[Optional[TypeTerm]] = [None] * len(items)
        if isinstance(want, TypeConst) and is_tuple(want) and len(want.args) == len(items):
            wants = want.args
        values = [self.expr(i, env, w) for i, w in zip(items, wants)]
        symbol = tuple_names(len(items))[1]
        return Val(Fun(symbol, tuple(v.term for v in values)), tuple_type([v.type for v in values]))

    def _binary(
        self, left_node: ast.expr, op: ast.operator, right_node: ast.expr, env: Env,
        expected: Optional[TypeTerm], node: ast.expr,
    ) -> Val:
        left = self.narrow(self.expr(left_node, env), node)
        right = self.narrow(self.expr(right_node, env), node)
        if isinstance(op, ast.Add) and "List" in (self.head(left), self.head(right)):
            self.unify(right.type, left.type, node)
            return Val(self._append(left.term, right.term), left.type)
        if not isinstance(op, (ast.Add, ast.Sub, ast.Mult)):
            self.fail("only +, - and * are supported", node)
        self.unify(left.type, NAT, node)
        self.unify(right.type, NAT, node)
        a, b = left.term, right.term
        if isinstance(op, ast.Mult):
            return Val(mul(a, b), NAT)
        if isinstance(op, ast.Sub):
            return Val(self.minus(a, b, node), NAT)
        for x, y in ((b, a), (a, b)):
            count, base = strip_successors(x)
            if base == zero:
                return Val(numeral(count, y), NAT)
        return Val(add(a, b), NAT)

    def _field(self, value: Val, attr: str, node: ast.AST) -> Val:
        value = self.narrow(value, node)
        symbol, args = self.force(value, node)
        info = next(
            (i for i in self._classes(value) if i.symbol == symbol), None
        )
        if info is None or attr not in info.fields:
            owner = info.cls.__name__ if info else show_type(self.resolve(value.type))
            self.fail(f"{owner} has no field {attr}", node)
        return args[info.fields.index(attr)]

    def _classes(self, value: Val) -> List[ClassInfo]:
        cases = constructors(self.resolve(value.type), self.scope.logic) or ()
        infos = (self.scope.class_of(symbol) for symbol, _ in cases)
        return [i for i in infos if i is not None]

    def _index(self, value: Val, index: ast.expr, node: ast.AST) -> Val:
        def constant(e: Optional[ast.expr]) -> Optional[int]:
            if isinstance(e, ast.Constant) and type(e.value) is int and e.value >= 0:
                return e.value
            return None

        kind = self.head(value)
        position = constant(index)
        if self.is_tuple(value) and position is not None:
            count = self.tuple_length(value)
            if position >= count:
                self.fail(f"the tuple has only {count} parts", node)
            return self.components(value, node)[position]
        if kind == "List" and position is not None:
            for _ in range(position + 1):
                step = self.uncons(value, node)
                if step is None:
                    self.fail("the list may be too short here", node)
                item, value = step
            return item
        if kind == "List" and isinstance(index, ast.Slice) and index.upper is None and index.step is None:
            start = constant(index.lower) if index.lower is not None else 0
            if start is not None:
                for _ in range(start):
                    step = self.uncons(value, node)
                    if step is None:
                        break
                    value = step[1]
                return value
        self.fail("only fixed positions are supported, such as xs[0] and xs[1:]", node)

    # -- calls -----------------------------------------------------------------------------

    def _global(self, node: ast.expr, env: Env) -> Any:
        """The object a name (or ``module.name``) refers to."""

        if isinstance(node, ast.Attribute):
            owner = self._global(node.value, env)
            if isinstance(owner, types.ModuleType) and hasattr(owner, node.attr):
                return getattr(owner, node.attr)
            self.fail(f"`{ast.unparse(node)}` is not supported", node)
        if not isinstance(node, ast.Name):
            self.fail(f"`{ast.unparse(node)}` is not supported", node)
        try:
            return self.scope.resolve(node.id)
        except KeyError:
            self.fail(
                f"{node.id} is not defined yet (functions that call each other are not supported)",
                node,
            )

    def _callee(self, node: ast.Call, env: Env) -> Any:
        func = node.func
        if isinstance(func, ast.Name) and (func.id in env or func.id in self.source.local_names):
            self.fail("functions as arguments are not supported", node)
        if isinstance(func, ast.Name) and self.self_info and func.id == self.source.name:
            return self.self_info
        if isinstance(func, ast.Attribute):
            base = func.value
            while isinstance(base, ast.Attribute):
                base = base.value
            if not isinstance(base, ast.Name) or base.id in env or base.id in self.source.local_names:
                return None
        return self._global(func, env)

    def _arguments(self, node: ast.Call, names: Sequence[str], env: Env, what: str) -> List[ast.expr]:
        if any(isinstance(a, ast.Starred) for a in node.args) or any(k.arg is None for k in node.keywords):
            self.fail("* and ** arguments are not supported", node)
        found = dict(zip(names, node.args))
        for keyword in node.keywords:
            assert keyword.arg is not None
            if keyword.arg not in names or keyword.arg in found:
                self.fail(f"unexpected argument {keyword.arg}", node)
            found[keyword.arg] = keyword.value
        if len(node.args) > len(names) or len(found) < len(names):
            self.fail(f"{what} takes {len(names)} arguments", node)
        return [found[n] for n in names]

    def _call(self, node: ast.Call, env: Env) -> Val:
        callee = self._callee(node, env)
        if callee is None:
            return self._method(node, env)
        if callee is isinstance:
            return Val(_as_term(self._isinstance(node, env)), BOOL)
        if callee is len:
            (arg,) = self._arguments(node, ["x"], env, "len")
            value = self.narrow(self.expr(arg, env), node)
            self.unify(value.type, list_of(self.meta()), node)
            count, rest = 0, value.term
            while isinstance(rest, Fun) and rest.symbol == "cons":
                count, rest = count + 1, rest.args[1]
            return Val(numeral(count, zero if rest == nil else length(rest)), NAT)
        if callee in (min, max, monus):
            args = self._arguments(node, ["x", "y"], env, callee.__name__)
            a, b = (self.expr(x, env, NAT).term for x in args)
            symbol = "sub" if callee is monus else self.scope.feature(callee.__name__)
            return Val(Fun(symbol, (a, b)), NAT)
        if callee is implies:
            p_node, q_node = self._arguments(node, ["p", "q"], env, "implies")
            # Python evaluates both arguments, so q may not assume p.
            p = _as_condition(self.expr(p_node, env, BOOL).term)
            q = _as_condition(self.expr(q_node, env, BOOL).term)
            return Val(_as_term(_either(_negate(p), q)), BOOL)
        info = callee if isinstance(callee, FunctionInfo) else None
        if info is None and isinstance(callee, type):
            found = self.scope.class_info(callee)
            if found is not None:
                signature = self.scope.logic.sort_signatures[found.symbol]
                info = FunctionInfo("", found.symbol, found.fields, signature)
        if info is None and not isinstance(callee, type):
            info = self.scope.function(callee)
        if info is None:
            name = ast.unparse(node.func)
            if getattr(builtins, name, None) is callee:
                self.fail(f"the built-in {name} is not supported", node)
            if isinstance(callee, type):
                self.fail(f"{name} is not a dataclass that belongs to the type of an argument or result", node)
            self.fail(f"{name} cannot be used here; define it with @define first", node)
        if info.key:
            self.uses[ast.unparse(node.func)] = info.key
        args = self._arguments(node, info.params, env, ast.unparse(node.func))
        own = info is self.self_info
        fresh: Dict[TypeVar, TypeTerm] = {}

        def instance(t: TypeTerm) -> TypeTerm:
            if own:
                return rigid(t)
            if isinstance(t, TypeVar):
                return fresh.setdefault(t, self.meta())
            assert isinstance(t, TypeConst)
            return TypeConst(t.name, tuple(instance(a) for a in t.args))

        terms = tuple(
            self.expr(a, env, instance(t)).term for a, t in zip(args, info.signature.arg_sorts)
        )
        return Val(Fun(info.symbol, terms), instance(info.signature.result_sort))

    def _method(self, node: ast.Call, env: Env) -> Val:
        assert isinstance(node.func, ast.Attribute)
        name = node.func.attr
        if name == "count":
            (arg,) = self._arguments(node, ["x"], env, "count")
            value = self.narrow(self.expr(node.func.value, env), node)
            element = self.meta()
            self.unify(value.type, list_of(element), node)
            item = self.expr(arg, env, element)
            return Val(Fun(self.scope.feature("count"), (item.term, value.term)), NAT)
        if name in ("append", "extend", "insert", "pop", "remove", "reverse", "sort", "clear"):
            self.fail(f".{name}() changes the list; build a new one instead, e.g. xs + [x]", node)
        self.fail(f"the method .{name}() is not supported", node)

    # -- statements --------------------------------------------------------------------------

    def bind(self, env: Env, name: str, value: Val) -> Env:
        if isinstance(value.term, Var):
            self.names.setdefault(value.term, name)
        elif isinstance(value.term, Fun) and value.term.symbol == "some":
            if isinstance(value.term.args[0], Var):
                self.names.setdefault(value.term.args[0], name)
        return {**env, name: value}

    def assign(self, env: Env, target: ast.expr, value: Val) -> Env:
        if isinstance(target, ast.Name):
            return self.bind(env, target.id, value)
        if isinstance(target, (ast.Tuple, ast.List)):
            value = self.narrow(value, target)
            if self.is_tuple(value) and not any(isinstance(t, ast.Starred) for t in target.elts):
                if len(target.elts) != self.tuple_length(value):
                    self.fail("wrong number of variables for this tuple", target)
                for item, part in zip(target.elts, self.components(value, target)):
                    env = self.assign(env, item, part)
                return env
            if self.head(value) == "List":
                for index, item in enumerate(target.elts):
                    if isinstance(item, ast.Starred):
                        if index != len(target.elts) - 1:
                            self.fail("a * must come last", target)
                        return self.assign(env, item.value, value)
                    step = self.uncons(value, target)
                    if step is None:
                        self.fail("the list may be too short here", target)
                    env, value = self.assign(env, item, step[0]), step[1]
                if self.uncons(value, target) is not None:
                    self.fail("the list may be too long here", target)
                return env
        self.fail("only variables can be assigned to", target)

    def block(self, stmts: Sequence[ast.stmt], env: Env) -> Term:
        """What running ``stmts`` returns."""

        if not stmts:
            self.fail("the function can end without returning a value")
        first, rest = stmts[0], stmts[1:]
        match first:
            case ast.Return(value=value):
                node = value or ast.copy_location(ast.Constant(None), first)
                return self.expr(node, env, self.result).term
            case ast.Pass() | ast.Expr(value=ast.Constant()):
                return self.block(rest, env)
            case ast.Expr(value=value):
                self.expr(value, env)
                self.fail("this computes a value but does not use it", first)
            case ast.Assign(targets=targets, value=value):
                result = self.expr(value, env)
                for target in targets:
                    env = self.assign(env, target, result)
                return self.block(rest, env)
            case ast.AnnAssign(target=target, value=ast.expr() as value):
                return self.block(rest, self.assign(env, target, self.expr(value, env)))
            case ast.If(test=test, body=body, orelse=orelse):
                return self.branch(
                    self.condition(test, env),
                    lambda: self.block([*body, *rest], env),
                    lambda: self.block([*orelse, *rest], env),
                )
            case ast.Match(subject=subject, cases=cases):
                return self.cases(self.expr(subject, env), cases, rest, env, first)
        text = ast.unparse(first).splitlines()[0]
        self.fail(_UNSUPPORTED.get(type(first), f"`{text}` is not supported"), first)

    def branch(
        self, condition: Condition, then: Callable[[], Term], otherwise: Callable[[], Term]
    ) -> Term:
        condition = self.decide(condition)
        if isinstance(condition, bool):
            return then() if condition else otherwise()
        with self.assuming(condition):
            first = then()
        with self.assuming(condition, False):
            second = otherwise()
        return first if first == second else if_(condition, first, second)

    # -- match -----------------------------------------------------------------------------------

    def cases(
        self, subject: Val, cases: Sequence[ast.match_case], rest: Sequence[ast.stmt], env: Env,
        node: ast.Match,
    ) -> Term:
        if not cases:
            if not rest:
                self.fail("no case matches", node)
            return self.block(rest, env)
        first, others = cases[0], cases[1:]
        matched, inner = self.pattern(first.pattern, subject, env)
        matched = self.decide(matched)
        if matched is False:
            return self.cases(subject, others, rest, env, node)
        guard: Condition = True
        if first.guard is not None:
            with self.assuming(matched):
                guard = self.condition(first.guard, inner)
        later = env
        if first.guard is not None:
            # Python keeps the variables a case bound when its guard fails.
            changed = [n for n in inner if inner[n] is not env.get(n)]
            later = inner if matched is True else {**env, **{n: None for n in changed}}
        return self.branch(
            _both(matched, guard),
            lambda: self.block([*first.body, *rest], inner),
            lambda: self.cases(subject, others, rest, later, node),
        )

    def pattern(self, pattern: ast.pattern, value: Val, env: Env) -> Tuple[Condition, Env]:
        """Whether ``value`` matches, and the environment if it does."""

        match pattern:
            case ast.MatchAs(pattern=inner, name=name):
                matched: Condition = True
                if inner is not None:
                    matched, env = self.pattern(inner, value, env)
                return matched, env if name is None else self.bind(env, name, value)
            case ast.MatchOr(patterns=options):
                found: Condition = False
                for option in options:
                    matched, inner_env = self.pattern(option, value, env)
                    if matched is True and found is False:
                        return True, inner_env
                    if matched is not False and inner_env is not env:
                        self.fail("this | pattern is not supported; write separate cases", pattern)
                    found = _either(found, matched)
                return found, env
            case ast.MatchSingleton(value=None):
                if self.head(value) not in ("Option", None):
                    return False, env
                self.scope.feature("none")
                self.unify(value.type, option_of(self.meta()), pattern)
                return self.force(value, pattern)[0] == "none", env
        inner_value = self.narrow_for_class(value, pattern)
        if inner_value is None:
            return False, env
        value = inner_value
        match pattern:
            case ast.MatchSingleton(value=flag):
                self.unify(value.type, BOOL, pattern)
                condition = _as_condition(value.term)
                return condition if flag else _negate(condition), env
            case ast.MatchValue(value=constant):
                wanted = self.expr(constant, env, value.type)
                return self._abstract(self.equal(value.term, wanted.term, value.type)), env
            case ast.MatchSequence(patterns=items):
                return self._sequence(items, value, env, pattern)
            case ast.MatchClass(cls=cls, patterns=items, kwd_attrs=names, kwd_patterns=named):
                info = self._class(cls, env, value, pattern)
                if len(items) > len(info.fields) or any(n not in info.fields for n in names):
                    self.fail(f"the fields of {info.cls.__name__} are {', '.join(info.fields)}", pattern)
                symbol, args = self.force(value, pattern)
                if symbol != info.symbol:
                    return False, env
                pairs = [*zip(items, args), *((p, args[info.fields.index(n)]) for n, p in zip(names, named))]
                return self._all(pairs, env)
        self.fail("this pattern is not supported", pattern)

    def _all(self, pairs: Sequence[Tuple[ast.pattern, Val]], env: Env) -> Tuple[Condition, Env]:
        out: Condition = True
        for pattern, value in pairs:
            matched, env = self.pattern(pattern, value, env)
            out = _both(out, matched)
            if out is False:
                break
        return out, env

    def _sequence(
        self, items: Sequence[ast.pattern], value: Val, env: Env, node: ast.pattern
    ) -> Tuple[Condition, Env]:
        star = next((i for i, p in enumerate(items) if isinstance(p, ast.MatchStar)), None)
        if self.is_tuple(value):
            if star is not None:
                self.fail("* is not supported in a tuple pattern", node)
            if len(items) != self.tuple_length(value):
                return False, env
            return self._all(list(zip(items, self.components(value, node))), env)
        self.unify(value.type, list_of(self.meta()), node)
        if star is not None and star != len(items) - 1:
            self.fail("a * must come last in a pattern", node)
        out: Condition = True
        pairs: List[Tuple[ast.pattern, Val]] = []
        for item in items:
            if isinstance(item, ast.MatchStar):
                break
            step = self.uncons(value, node)
            if step is None:
                return False, env
            pairs.append((item, step[0]))
            value = step[1]
        if star is None and self.uncons(value, node) is not None:
            return False, env
        out, env = self._all(pairs, env)
        last = items[star] if star is not None else None
        if isinstance(last, ast.MatchStar) and last.name is not None and out is not False:
            env = self.bind(env, last.name, value)
        return out, env


# ---------------------------------------------------------------------------
# Equations
# ---------------------------------------------------------------------------


@dataclass
class _Equation:
    patterns: Tuple[Term, ...]
    rhs: Term
    names: Dict[Var, str]


@dataclass
class _Case:
    """A case still to translate: the arguments' patterns, and what the
    function's variables and abstracted computations are in it."""

    patterns: Tuple[Term, ...]
    env: Env
    abstracted: Dict[Term, Term]
    types: Dict[Var, TypeTerm]

    def substitute(self, var: Var, term: Term, types: Dict[Var, TypeTerm]) -> "_Case":
        s = {var: term}
        return _Case(
            tuple(apply_subst(p, s) for p in self.patterns),
            {n: v and Val(apply_subst(v.term, s), v.type) for n, v in self.env.items()},
            {apply_subst(k, s): apply_subst(v, s) for k, v in self.abstracted.items()},
            {**{v: t for v, t in self.types.items() if v != var}, **types},
        )


@dataclass
class _Compiler:
    source: Source
    scope: Scope
    info: FunctionInfo
    definitions: List[Definition] = field(default_factory=list)
    uses: Dict[str, str] = field(default_factory=dict)
    count: int = 0
    equations: int = 0

    def fresh(self, hint: str, type_term: TypeTerm) -> Var:
        self.count += 1
        sort = type_term.name if isinstance(type_term, TypeConst) else None
        if sort is not None and sort.startswith("'"):
            sort = None
        return Var(f"{hint}%{self.count}", sort)

    def function(self) -> None:
        sorts = [rigid(t) for t in self.info.signature.arg_sorts]
        variables = [self.fresh(p, t) for p, t in zip(self.info.params, sorts)]
        case = _Case(
            tuple(variables),
            {p: Val(v, t) for p, v, t in zip(self.info.params, variables, sorts)},
            {},
            dict(zip(variables, sorts)),
        )
        self.emit(self.info.symbol, sorts, self.cover(self.info.symbol, case))

    def cover(self, symbol: str, case: _Case) -> List[_Equation]:
        """The equations of ``symbol`` for ``case``."""

        if self.equations >= MAX_EQUATIONS:
            raise self.source.error(f"this needs more than {MAX_EQUATIONS} cases")
        result = rigid(self.info.signature.result_sort)
        run = _Run(self.source, self.scope, result, case.abstracted, self_info=self.info)
        try:
            rhs = run.block(self.source.node.body, case.env)
            run.finish()
        except _NeedCases as need:
            if isinstance(need.value.term, Var):
                return self.split(symbol, case, need.value.term)
            return [self.helper(case, need.value, run.names)]
        except TranslationError as exc:
            where = self.describe(case, run.names)
            if where:
                raise TranslationError(f"{exc}\n  (when {where})") from None
            raise
        self.uses.update(run.uses)
        self.equations += 1
        return [_Equation(case.patterns, rhs, run.names)]

    def split(self, symbol: str, case: _Case, var: Var) -> List[_Equation]:
        out: List[_Equation] = []
        base = var.name.split("%")[0]
        for ctor, arg_types in constructors(case.types[var], self.scope.logic) or ():
            info = self.scope.class_of(ctor)
            hints = {"cons": (f"{base}_head", f"{base}_tail"), "some": (base,), "S": (base,)}.get(
                ctor, info.fields if info else tuple(f"{base}_{i + 1}" for i in range(len(arg_types)))
            )
            args = tuple(self.fresh(h, t) for h, t in zip(hints, arg_types))
            out += self.cover(symbol, case.substitute(var, Fun(ctor, args), dict(zip(args, arg_types))))
        return out

    def helper(self, case: _Case, value: Val, names: Dict[Var, str]) -> _Equation:
        """A function that does the rest of the work given ``value``."""

        symbol = self.scope.fresh_symbol(f"{self.info.symbol}_case")
        outer = [v for v in case.types if any(v in term_vars(p) for p in case.patterns)]
        value_type = _close(value.type)
        arg = self.fresh("value", value_type)
        inner = _Case(
            (arg, *outer),
            case.env,
            {**case.abstracted, value.term: arg},
            {**case.types, arg: value_type},
        )
        equations = self.cover(symbol, inner)
        actuals: List[Term] = [value.term, *outer]
        sorts = [value_type, *(case.types[v] for v in outer)]

        # The helper comes before the function, so it cannot call it: pass
        # it the results of recursive calls instead.
        calls: Dict[Term, Var] = {}
        for equation in equations:
            unsplit = {v for v, p in zip(outer, equation.patterns[1:]) if p == v}
            for call in _calls(equation.rhs, self.info.symbol):
                if not term_vars(call) <= unsplit:
                    raise self.source.error(
                        f"a recursive call to {self.source.name} depends on a "
                        "case analysis of a computed value, which is not supported; "
                        "move that part into its own function"
                    )
                if call not in calls:
                    calls[call] = self.fresh("result", rigid(self.info.signature.result_sort))
        for equation in equations:
            equation.patterns += tuple(calls.values())
            equation.rhs = _replace(equation.rhs, calls)
        actuals += calls
        sorts += [rigid(self.info.signature.result_sort)] * len(calls)

        keep = [
            i == 0
            or any(not isinstance(e.patterns[i], Var) or e.patterns[i] in term_vars(e.rhs) for e in equations)
            for i in range(len(actuals))
        ]
        for equation in equations:
            equation.patterns = tuple(p for p, k in zip(equation.patterns, keep) if k)
        self.emit(symbol, [s for s, k in zip(sorts, keep) if k], equations)
        return _Equation(case.patterns, Fun(symbol, tuple(a for a, k in zip(actuals, keep) if k)), names)

    def emit(self, symbol: str, sorts: Sequence[TypeTerm], equations: Sequence[_Equation]) -> None:
        self.definitions.append(
            Definition(
                symbol,
                SortSignature(tuple(flexible(s) for s in sorts), self.info.signature.result_sort),
                tuple(self.named(symbol, e) for e in equations),
            )
        )

    def named(self, symbol: str, equation: _Equation) -> Tuple[Term, Term]:
        """The equation with readable variable names."""

        lhs = Fun(symbol, equation.patterns)
        renaming = _renaming(_ordered_vars(lhs), equation.names)
        return apply_subst(lhs, renaming), apply_subst(equation.rhs, renaming)

    def describe(self, case: _Case, names: Dict[Var, str]) -> str:
        """The case in Python syntax, e.g. ``xs = [x, *rest]``."""

        shown = []
        everything = Fun("", tuple(v.term for v in case.env.values() if v is not None))
        renaming = _renaming(_ordered_vars(everything), names)
        for param in self.info.params:
            value = case.env.get(param)
            if value is not None and isinstance(value.term, Fun):
                shown.append(f"{param} = {show_term(apply_subst(value.term, renaming), self.scope)}")
        return ", ".join(shown)


def _close(type_term: TypeTerm) -> TypeTerm:
    """Replace undetermined types (as in ``[] == []``) by ``Nat``."""

    if isinstance(type_term, TypeVar):
        return NAT
    assert isinstance(type_term, TypeConst)
    return TypeConst(type_term.name, tuple(_close(a) for a in type_term.args))


def _ordered_vars(term: Term) -> List[Var]:
    if isinstance(term, Var):
        return [term]
    assert isinstance(term, Fun)
    return list(dict.fromkeys(v for a in term.args for v in _ordered_vars(a)))


def _renaming(variables: Sequence[Var], names: Dict[Var, str]) -> Dict[Var, Term]:
    out: Dict[Var, Term] = {}
    used: set[str] = set()
    for var in variables:
        base = name = names.get(var, var.name.split("%")[0])
        index = 1
        while name in used:
            index += 1
            name = f"{base}{index}"
        used.add(name)
        out[var] = Var(name, var.sort)
    return out


def _calls(term: Term, symbol: str) -> List[Term]:
    if not isinstance(term, Fun):
        return []
    if term.symbol == symbol:
        return [term]
    return [c for a in term.args for c in _calls(a, symbol)]


def _replace(term: Term, mapping: Dict[Term, Var]) -> Term:
    if term in mapping:
        return mapping[term]
    if isinstance(term, Fun):
        return Fun(term.symbol, tuple(_replace(a, mapping) for a in term.args))
    return term


def show_term(term: Term, scope: Any) -> str:
    """A constructor pattern in Python syntax."""

    if isinstance(term, Var):
        return term.name
    assert isinstance(term, Fun)
    if term.symbol in ("S", "0"):
        count, base = strip_successors(term)
        return str(count) if base == zero else f"{show_term(base, scope)} + {count}"
    if term.symbol in ("true", "false", "none"):
        return term.symbol.capitalize()
    if term.symbol == "some":
        return show_term(term.args[0], scope)
    if term.symbol in ("nil", "cons"):
        items = []
        rest: Term = term
        while isinstance(rest, Fun) and rest.symbol == "cons":
            items.append(show_term(rest.args[0], scope))
            rest = rest.args[1]
        if rest != nil:
            items.append("*" + show_term(rest, scope))
        return f"[{', '.join(items)}]"
    args = ", ".join(show_term(a, scope) for a in term.args)
    if len(term.args) >= 2 and term.symbol == tuple_names(len(term.args))[1]:
        return f"({args})"
    info = scope.class_of(term.symbol)
    return f"{info.cls.__name__ if info else term.symbol}({args})"


def translate_function(
    source: Source, scope: Scope, info: FunctionInfo
) -> Tuple[List[Definition], Dict[str, str]]:
    """The definitions for a function (helpers first) and the functions it
    calls, as a map from the name used to the function's key."""

    compiler = _Compiler(source, scope, info)
    compiler.function()
    return compiler.definitions, compiler.uses


def translate_expression(
    source: Source,
    scope: Scope,
    params: Sequence[Tuple[str, TypeTerm]],
    text: str,
    expected: Optional[TypeTerm] = None,
) -> Term:
    """Python text in the variables ``params`` as a term."""

    source = replace(source, text=text, first_line=1)
    try:
        node = ast.parse(text, mode="eval").body
    except SyntaxError:
        raise source.error(f"{text!r} is not a Python expression") from None
    run = _Run(source, scope, BOOL, {}, split=False)
    env: Env = {n: Val(Var(n, _sort_name(t)), rigid(t)) for n, t in params}
    return run.expr(node, env, expected).term


def _sort_name(type_term: TypeTerm) -> Optional[str]:
    return type_term.name if isinstance(type_term, TypeConst) else None


@dataclass(frozen=True)
class Statement:
    assumptions: Tuple[Tuple[Term, Term], ...]
    disequalities: Tuple[Tuple[Term, Term], ...]
    goal: Term
    uses: Dict[str, str]


def translate_statement(
    source: Source, scope: Scope, params: Sequence[Tuple[str, TypeTerm]]
) -> Statement:
    """A theorem's body as hypotheses and a goal. ``implies(p, q)`` makes
    ``p`` (each part of it, if it is an ``and``) a hypothesis."""

    env: Env = {n: Val(Var(n, _sort_name(t)), rigid(t)) for n, t in params}
    run = _Run(source, scope, BOOL, {}, split=False)
    hypotheses: List[Term] = []
    body = [
        s for s in source.node.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))
    ]
    last = body[-1] if body else None
    if len(body) == 1 and isinstance(last, ast.Return) and last.value is not None:
        node = last.value
        while isinstance(node, ast.Call) and run._callee(node, env) is implies:
            p, node = run._arguments(node, ["p", "q"], env, "implies")
            parts = p.values if isinstance(p, ast.BoolOp) and isinstance(p.op, ast.And) else [p]
            hypotheses += [run.expr(part, env, BOOL).term for part in parts]
        goal = run.expr(node, env, BOOL).term
    else:
        goal = run.block(body, env)
    run.finish()
    assumptions, disequalities = [], []
    for term in hypotheses:
        inner = term.args[0] if isinstance(term, Fun) and term.symbol == "not" else None
        if isinstance(term, Fun) and term.symbol == "eq":
            assumptions.append((term.args[0], term.args[1]))
        elif isinstance(inner, Fun) and inner.symbol == "eq":
            disequalities.append((inner.args[0], inner.args[1]))
        elif inner is not None:
            assumptions.append((inner, false))
        elif term != true:
            assumptions.append((term, true))
    if goal == true or not (isinstance(goal, Fun) and goal.symbol == "eq"):
        goal = eq(goal, true)
    return Statement(tuple(assumptions), tuple(disequalities), goal, run.uses)
