"""Python functions, datatypes and theorems that belong together.

A :class:`Module` keeps the source of everything defined in it and an
engine built from that source. The kernel only ever adds definitions, so
when a function changes (a notebook cell is edited and run again) the engine
is built anew: functions that call the changed one are translated again,
theorems about it have to be proved again, and other theorems are re-proved
the way they were proved before.
"""

from __future__ import annotations

import ast
import builtins
import dataclasses
import functools
import inspect
import sys
import textwrap
import time
import types
import typing
import warnings
from collections import ChainMap
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, Iterator, List, Mapping, Optional, Sequence, Tuple, TypeVar, overload

from .. import tactics as _tactics
from ..declare import ProofFailed, declare_datatype, define as _define, lemma as _lemma
from ..lib import install_library
from ..logic import kernel as K
from ..logic.formula import Eqn
from ..notation import pretty, pretty_clause
from ..parse import parse, parse_term
from ..proof import Clause, ProofResult, clause_vars, prove as _prove
from ..recursion import NotDecreasing, RecursionFailed, define_by_measure, find_calls, prove_by_calls
from ..rewrite import Engine, NormalizationDiverged, builtin_rules, make_engine
from ..session import ProofSession, TacticError
from ..syntax import Fun, S, Term, TypeConst, TypeTerm, TypeVar as SortVar, Var, cons, eq, false, fn, if_
from ..syntax import nil, or_, zero
from ..theory import Lemma, get_theorem_environment
from ..validation import SortSignature
from .translate import Definition, FunctionInfo, Source, Statement, TranslationError
from .translate import translate_expression, translate_function, translate_statement
from .types import BOOL, NAT, ClassInfo, UnsupportedType, Values, from_annotation, ground, list_of
from .types import to_python, tuple_names

_C = TypeVar("_C", bound=Callable[..., Any])

#: Facts about lists that every proof may use.
_LIST_LEMMAS = {
    "append-nil": "append(xs, nil) = xs",
    "append-assoc": "append(append(xs, ys), zs) = append(xs, append(ys, zs))",
    "length-append": "length(append(xs, ys)) = add(length(xs), length(ys))",
}

#: Facts about ``monus(n, i)``, which recursion that counts up needs.
_COUNTING_LEMMAS = {
    "sub-not-less": "lt(x, y) = false |- sub(y, x) = 0",
    "sub-step": "lt(x, y) = true |- S(sub(y, S(x))) = sub(y, x)",
}

#: The same for operations declared on first use (``{}`` is the symbol).
_FEATURE_LEMMAS = {
    "member": "{0}(x, append(xs, ys)) = or({0}(x, xs), {0}(x, ys))",
    "count": "{0}(x, append(xs, ys)) = add({0}(x, xs), {0}(x, ys))",
}

#: Sorts and constructors the translator relies on; functions and classes
#: with these names get another symbol.
_RESERVED = {"none", "some", "Option", "Map"}


class Refuted(ValueError):
    """A theorem is false: running it on ``arguments`` returned ``False``."""

    def __init__(self, name: str, arguments: Dict[str, Any]) -> None:
        shown = ", ".join(f"{k} = {v!r}" for k, v in arguments.items())
        super().__init__(f"{name} is false" + (f" for {shown}" if shown else ""))
        self.arguments = arguments


@dataclass
class _Function:
    """A function as written, with the names visible where it was defined."""

    function: types.FunctionType
    source: Source
    namespace: Mapping[str, Any]
    decreases: Optional[str] = None

    @property
    def name(self) -> str:
        return self.source.name

    @property
    def params(self) -> Tuple[str, ...]:
        args = self.source.node.args
        return tuple(a.arg for a in (*args.posonlyargs, *args.args))

    def same_source(self, other: "_Function") -> bool:
        return self.decreases == other.decreases and (
            ast.dump(self.source.node) == ast.dump(other.source.node)
        )


def _read(function: Any, namespace: Mapping[str, Any]) -> _Function:
    if not isinstance(function, types.FunctionType):
        raise TranslationError(f"{function!r} is not a function written with def")
    name = function.__name__
    try:
        text = textwrap.dedent(inspect.getsource(function))
        node = ast.parse(text).body[0]
    except (OSError, SyntaxError, IndexError) as exc:
        raise TranslationError(
            f"{name}: the source code is not available; define it in a file or a notebook"
        ) from exc
    code = function.__code__
    if not isinstance(node, ast.FunctionDef):
        raise TranslationError(f"{name} is not a function written with def")
    local = frozenset(code.co_varnames + code.co_cellvars)
    source = Source(name, node, text, code.co_firstlineno, local)
    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs or args.defaults or args.kw_defaults:
        raise source.error("only plain arguments (no defaults, *args or **kwargs) are supported", node)
    if len(node.decorator_list) > 1:
        raise source.error("other decorators are not supported", node)
    return _Function(function, source, namespace)


class _State:
    """An engine and what has been declared in it."""

    def __init__(self, libraries: Sequence[str]) -> None:
        self.engine: Engine = make_engine(rules=builtin_rules())
        install_library(self.engine, "core.list", "lib.bool", "lib.nat", *libraries)
        if "lib.list" not in self.engine.installed_theories:
            for name, text in _LIST_LEMMAS.items():
                _lemma(self.engine, name, text)
        for name, text in _COUNTING_LEMMAS.items():
            _lemma(self.engine, name, text)
        self.functions: Dict[str, FunctionInfo] = {}
        self.definitions: Dict[str, List[Definition]] = {}
        self.uses: Dict[str, Dict[str, str]] = {}
        self.classes: Dict[str, ClassInfo] = {}  # by symbol
        self.sorts: Dict[Tuple[str, ...], str] = {}  # datatype by its classes' names
        self.shapes: Dict[str, object] = {}
        self.features: Dict[str, str] = {
            name: name
            for name in ("member", "count", "min", "max", "fst", "snd")
            if name in self.engine.sort_signatures
        }
        self.symbols: set[str] = set()
        self.partial = False  # a definition failed half way
        self.precedence = max(self.engine.config.precedence.values(), default=0) + 10

    @property
    def logic(self) -> K.LogicEnv:
        return self.engine.logic

    def fresh_symbol(self, name: str) -> str:
        """``name``, or ``my_name`` if that is taken."""

        def taken(candidate: str) -> bool:
            return (
                candidate in _RESERVED
                or candidate in self.engine.sort_signatures
                or candidate in self.logic.sorts
                or candidate in self.logic.sort_signatures
                or candidate in self.symbols
                or candidate.lower() == "pair"
                or candidate.lower().startswith("tuple")
                or candidate == "Prod"
            )

        candidate, index = name, 0
        while taken(candidate):
            index += 1
            candidate = f"my_{name}" if index == 1 else f"my_{name}{index}"
        self.symbols.add(candidate)
        return candidate

    def next_precedence(self) -> int:
        """Functions rank above the built-in operations and the functions
        defined before them, so theorems such as ``size(xs + ys) ==
        size(xs) + size(ys)`` rewrite from left to right."""

        self.precedence += 1
        return self.precedence

    def class_of(self, symbol: str) -> Optional[ClassInfo]:
        return self.classes.get(symbol)

    # -- operations declared when first used -------------------------------------

    def tuples(self, count: int) -> None:
        sort, constructor = tuple_names(count)
        if sort not in self.logic.datatypes:
            params = [SortVar(f"T{i + 1}") for i in range(count)]
            declare_datatype(self.engine, sort, [(constructor, params)], params)

    def feature(self, name: str) -> str:
        if name in ("none", "some"):
            if "Option" not in self.logic.datatypes:
                a = SortVar("A")
                declare_datatype(self.engine, "Option", [("none", []), ("some", [a])], [a])
            return name
        if name not in self.features:
            symbol = self.fresh_symbol(name)
            signature, equations = self._feature_equations(name, fn(symbol))
            _define(self.engine, symbol, signature, equations, precedence=5)
            self.features[name] = symbol
            if name in _FEATURE_LEMMAS:
                _lemma(self.engine, f"{symbol}-append", _FEATURE_LEMMAS[name].format(symbol))
        return self.features[name]

    def _feature_equations(
        self, name: str, f: Callable[..., Fun]
    ) -> Tuple[SortSignature, List[Tuple[Term, Term]]]:
        a = SortVar("A")
        x, y = Var("x"), Var("y")
        xs = Var("xs", "List")
        m, n = Var("m", "Nat"), Var("n", "Nat")
        if name == "member":
            return SortSignature((a, list_of(a)), BOOL), [
                (f(x, nil), false),
                (f(x, cons(y, xs)), or_(eq(y, x), f(x, xs))),
            ]
        if name == "count":
            return SortSignature((a, list_of(a)), NAT), [
                (f(x, nil), zero),
                (f(x, cons(y, xs)), if_(eq(y, x), S(f(x, xs)), f(x, xs))),
            ]
        if name in ("min", "max"):
            low = name == "min"
            return SortSignature((NAT, NAT), NAT), [
                (f(zero, n), zero if low else n),
                (f(S(m), zero), zero if low else S(m)),
                (f(S(m), S(n)), S(f(m, n))),
            ]
        count, index = 2, ("fst", "snd").index(name) if name in ("fst", "snd") else -1
        if index < 0:  # tuple3_1, ...
            size, position = name.removeprefix("tuple").split("_")
            count, index = int(size), int(position) - 1
        self.tuples(count)
        sort, constructor = tuple_names(count)
        params = tuple(SortVar(f"T{i + 1}") for i in range(count))
        parts = tuple(Var(f"x{i + 1}") for i in range(count))
        return SortSignature((TypeConst(sort, params),), params[index]), [
            (f(Fun(constructor, parts)), parts[index])
        ]

    # -- datatypes -------------------------------------------------------------------

    def datatype(self, classes: Tuple[type, ...], namespace: Mapping[str, Any]) -> TypeTerm:
        """The datatype whose constructors are the dataclasses ``classes``."""

        key = tuple(sorted(c.__name__ for c in classes))
        known = self.sorts.get(key)
        if known is not None:
            if self.shapes[known] != _shape(classes):
                raise _Changed(known)
            for info in [i for i in self.classes.values() if i.sort == known]:
                cls = next(c for c in classes if c.__name__ == info.cls.__name__)
                self.classes[info.symbol] = dataclasses.replace(info, cls=cls)
            return TypeConst(known)
        for cls in classes:
            _check_dataclass(cls)
            if any(i.cls.__name__ == cls.__name__ for i in self.classes.values()):
                raise UnsupportedType(
                    f"{cls.__name__} already belongs to another type; "
                    "annotate with the whole union it is part of"
                )
        name = _union_name(classes, namespace)
        sort = self.fresh_symbol(name)
        self.sorts[key], self.shapes[sort] = sort, _shape(classes)
        rows: List[Tuple[str, List[object]]] = []
        infos: List[ClassInfo] = []
        try:
            for cls in classes:
                hints = typing.get_type_hints(
                    cls, None, ChainMap({name: typing.Union[classes]}, namespace),  # type: ignore[arg-type]
                    include_extras=True,
                )
                fields = tuple(f.name for f in dataclasses.fields(cls))
                # A nullary constructor and its sort may share a name.
                symbol = cls.__name__ if cls.__name__ == sort else self.fresh_symbol(cls.__name__)
                arg_types: List[object] = []
                for f in fields:
                    try:
                        arg_types.append(from_annotation(hints[f], self, namespace))
                    except UnsupportedType as exc:
                        raise UnsupportedType(f"{cls.__name__}.{f}: {exc}") from None
                rows.append((symbol, arg_types))
                infos.append(ClassInfo(cls, symbol, sort, fields))
            try:
                declare_datatype(self.engine, sort, rows)
            except ValueError as exc:
                raise UnsupportedType(
                    f"{name} cannot be declared as a datatype; a field may hold a {name} "
                    f"but not, for example, a list of them ({exc})"
                ) from exc
        except BaseException as exc:
            del self.sorts[key], self.shapes[sort]
            self.symbols -= {sort, *(symbol for symbol, _ in rows)}
            if isinstance(exc, NameError):
                raise UnsupportedType(f"{exc} (in the fields of {name})") from None
            raise
        for info in infos:
            self.classes[info.symbol] = info
        return TypeConst(sort)


class _Changed(Exception):
    """A datatype was declared before with different classes."""

    def __init__(self, sort: str) -> None:
        super().__init__(f"{sort} has changed; run this definition again")


def _shape(classes: Tuple[type, ...]) -> object:
    def row(cls: type) -> object:
        annotations = inspect.get_annotations(cls)
        return cls.__name__, tuple((f.name, _text(annotations.get(f.name))) for f in dataclasses.fields(cls))

    return tuple(sorted(map(row, classes), key=str))


def _text(annotation: Any) -> str:
    if isinstance(annotation, str):
        return annotation
    if isinstance(annotation, type) and not typing.get_args(annotation):
        return annotation.__name__
    return repr(annotation)


def _check_dataclass(cls: type) -> None:
    params = cls.__dataclass_params__  # type: ignore[attr-defined]
    if not params.frozen or not params.eq:
        raise UnsupportedType(f"{cls.__name__} must be a frozen dataclass: @dataclass(frozen=True)")
    if getattr(cls, "__parameters__", ()):
        raise UnsupportedType(f"{cls.__name__}: generic dataclasses are not supported")
    if hasattr(cls, "__post_init__"):
        raise UnsupportedType(f"{cls.__name__}: __post_init__ is not supported")
    if any(not f.init or not f.compare for f in dataclasses.fields(cls)):
        raise UnsupportedType(f"{cls.__name__}: fields with init=False or compare=False are not supported")


def _union_name(classes: Tuple[type, ...], namespace: Mapping[str, Any]) -> str:
    """The variable that names the union, e.g. ``Tree = Leaf | Node``."""

    if len(classes) == 1:
        return classes[0].__name__
    for scope in (namespace, vars(sys.modules.get(classes[0].__module__, types))):
        for name, value in list(scope.items()):
            value = getattr(value, "__value__", value)
            if not name.startswith("_") and set(typing.get_args(value)) == set(classes):
                return name
    return "Or".join(c.__name__ for c in classes)


class _Names:
    """A :class:`Scope` for one function: module state plus its names."""

    def __init__(self, module: "Module", state: _State, entry: _Function) -> None:
        self.module, self.state, self.entry = module, state, entry

    def __getattr__(self, name: str) -> Any:
        return getattr(self.state, name)

    def resolve(self, name: str) -> Any:
        return _lookup(self.entry, name)

    def class_of(self, symbol: str) -> Optional[ClassInfo]:
        """With the class the function sees under that name now: running a
        cell again makes new classes, and older ones are not equal to them."""

        info = self.state.class_of(symbol)
        if info is None:
            return None
        try:
            cls = self.resolve(info.cls.__name__)
        except KeyError:
            return info
        if isinstance(cls, type) and dataclasses.is_dataclass(cls) and _shape((cls,)) == _shape((info.cls,)):
            return dataclasses.replace(info, cls=cls)
        return info

    def function(self, obj: Any) -> Optional[FunctionInfo]:
        key = self.module._key(obj)
        return None if key is None else self.module._compiled(self.state, key)

    def class_info(self, cls: type) -> Optional[ClassInfo]:
        if not dataclasses.is_dataclass(cls):
            return None
        for info in self.state.classes.values():
            if info.cls.__name__ == cls.__name__:
                return info
        return None


def _lookup(entry: _Function, name: str) -> Any:
    function = entry.function
    cells = dict(zip(function.__code__.co_freevars, function.__closure__ or ()))
    if name in cells:
        try:
            return cells[name].cell_contents
        except ValueError:  # not assigned yet
            pass
    for scope in (entry.namespace, entry.function.__globals__, vars(builtins)):
        if name in scope:
            return scope[name]
    raise KeyError(name)


class Module:
    """A set of Python functions and the theorems about them.

    ``libraries`` names theories from :mod:`fiddlehead.lib` whose lemmas
    proofs may use, e.g. ``Module("lib.list")``.
    """

    def __init__(self, *libraries: str) -> None:
        self.libraries = libraries
        self._functions: Dict[str, _Function] = {}
        self._keys: Dict[Any, str] = {}
        self._theorems: Dict[str, "PyTheorem"] = {}
        self._current: Optional[_State] = None
        self._building: List[str] = []
        # Functions and proofs, oldest first. Showing that a function ends
        # may take theorems that were proved before it was defined.
        self._history: List[Tuple[str, str]] = []
        self._calls: Dict[str, Dict[str, str]] = {}  # by function, as in _State.uses

    @property
    def engine(self) -> Engine:
        """The engine with the module's definitions and proved theorems."""

        return self._state.engine

    @property
    def _state(self) -> _State:
        if self._current is None:
            self._rebuild()
        assert self._current is not None
        return self._current

    def _key(self, obj: Any) -> Optional[str]:
        try:
            return self._keys.get(obj)
        except TypeError:
            return None

    # -- definitions -----------------------------------------------------------------

    @overload
    def define(self, function: _C) -> _C: ...

    @overload
    def define(self, *, decreases: str) -> Callable[[_C], _C]: ...

    def define(self, function: Optional[_C] = None, *, decreases: Optional[str] = None) -> Any:
        """Translate ``function`` so that theorems can be proved about it.

        Returns the function unchanged. Raises :class:`TranslationError` if
        it uses something unsupported, is not total, or may not terminate.
        ``@define(decreases="len(xs) + len(ys)")`` gives a number that gets
        smaller in every recursive call, where that is not found
        automatically.
        """

        if function is None:
            return lambda f: self._add(f, _visible(2), decreases)
        return self._add(function, _visible(2))

    def _add(
        self, function: _C, namespace: Mapping[str, Any], decreases: Optional[str] = None
    ) -> _C:
        entry = _read(function, namespace)
        entry.decreases = decreases
        key, old = entry.name, self._functions.get(entry.name)
        state = self._state
        known = key in state.functions
        previous_keys, previous_history = dict(self._keys), list(self._history)
        previous_calls = dict(self._calls)
        theorems = [(t, dict(vars(t))) for t in self._theorems.values()]
        self._keys[function] = key
        self._functions[key] = entry
        try:
            rebuild = known and old is not None and not self._unchanged(old, entry, state)
            if not known:
                try:
                    self._compiled(state, key)
                except _Changed:
                    rebuild = True
            if rebuild:
                self._rebuild(key, lambda new: self._signature(entry, new))
            elif not known:
                self._record("function", key)
            self._compare_with_python(key)
        except BaseException:
            self._keys = previous_keys
            if old is None:
                del self._functions[key]
            else:
                self._functions[key] = old
            self._history, self._calls = previous_history, previous_calls
            for theorem, fields in theorems:
                vars(theorem).update(fields)
            spoiled = state.partial or (key in state.functions) != known
            self._current = None if spoiled else state
            raise
        return function

    def _unchanged(self, old: _Function, new: _Function, state: _State) -> bool:
        """Whether running the same definition again changes nothing."""

        if not old.same_source(new):
            return False
        try:
            signature = self._signature(new, state)[1]
        except _Changed:
            return False
        if signature != state.functions[new.name].signature:
            return False
        for name, key in state.uses[new.name].items():
            if name != new.name and "." not in name and self._key(_lookup(new, name)) != key:
                return False
        return True

    def _signature(self, entry: _Function, state: _State) -> Tuple[Tuple[str, ...], SortSignature]:
        params = entry.params
        hints = _hints(entry)
        sorts = []
        for name in (*params, "return"):
            what = "the result" if name == "return" else f"argument {name}"
            if name not in hints:
                raise entry.source.error(f"{what} needs a type annotation", entry.source.node)
            try:
                sorts.append(from_annotation(hints[name], state, entry.namespace))
            except UnsupportedType as exc:
                raise entry.source.error(f"the type of {what}: {exc}", entry.source.node) from None
        return params, SortSignature(tuple(sorts[:-1]), sorts[-1])

    def _compiled(self, state: _State, key: str) -> FunctionInfo:
        """The function's symbol in ``state``, translated if it is not yet."""

        if key in state.functions:
            return state.functions[key]
        entry = self._functions[key]
        if key in self._building:
            raise entry.source.error("functions that call each other are not supported")
        self._building.append(key)
        symbols = set(state.symbols)
        try:
            params, signature = self._signature(entry, state)
            info = FunctionInfo(key, state.fresh_symbol(key), params, signature)
            definitions, uses = translate_function(entry.source, _Names(self, state, entry), info)
            for definition in definitions:
                if definition.symbol == info.symbol and not self._is_structural(entry, definition, state):
                    self._define_by_measure(entry, definition, info, state)
                    continue
                state.partial = True
                try:
                    _define(
                        state.engine,
                        definition.symbol,
                        definition.signature,
                        definition.equations,
                        precedence=state.next_precedence(),
                    )
                except ValueError as exc:
                    raise entry.source.error(str(exc), entry.source.node) from exc
            state.functions[key] = info
            state.definitions[key], state.uses[key] = definitions, uses
            self._calls[key] = uses
            state.partial = False
            return info
        except BaseException:
            if not state.partial:  # the names can be used again
                declared = state.logic.sort_signatures.keys() | state.logic.sorts
                state.symbols = symbols | (state.symbols & declared)
            raise
        finally:
            self._building.pop()

    def _is_structural(self, entry: _Function, definition: Definition, state: _State) -> bool:
        """Whether one argument gets smaller by taking a part of it."""

        if entry.decreases is not None:
            return False
        equations = tuple(Eqn(left, right) for left, right in definition.equations)
        try:
            state.logic._recursion_position(
                definition.symbol, len(definition.signature.arg_sorts), equations
            )
        except K.KernelError:
            return False
        return True

    def _define_by_measure(
        self, entry: _Function, definition: Definition, info: FunctionInfo, state: _State
    ) -> None:
        params = list(zip(info.params, info.signature.arg_sorts))
        measure = None
        if entry.decreases is not None:
            scope = _Names(self, state, entry)
            measure = translate_expression(entry.source, scope, params, entry.decreases, NAT)
        try:
            define_by_measure(
                state.engine,
                definition.symbol,
                definition.signature,
                definition.equations,
                [Var(n, t.name if isinstance(t, TypeConst) else None) for n, t in params],
                measure,
                precedence=state.next_precedence(),
            )
        except NotDecreasing as exc:
            raise entry.source.error(self._explain(entry, exc, state), entry.source.node) from None
        except RecursionFailed as exc:
            state.partial = state.partial or definition.symbol in state.logic.sort_signatures
            raise entry.source.error(
                f"cannot see that the recursion ends: {exc}", entry.source.node
            ) from None
        except BaseException:
            state.partial = True
            raise

    def _explain(self, entry: _Function, failure: NotDecreasing, state: _State) -> str:
        engine = state.engine
        call = f"{entry.name}({', '.join(pretty(a, engine) for a in failure.call.args)})"
        if entry.decreases is None and failure.refuted:
            return (
                "cannot see that the recursion ends: neither the size of an argument nor a sum "
                f"of sizes gets smaller in every recursive call (such as {call}); "
                'if something else does, say what: @define(decreases="...")'
            )
        goal = failure.goal.goal
        assert isinstance(goal, Fun) and isinstance(goal.args[0], Fun)
        small, large = goal.args[0].args
        assert isinstance(small, Fun)
        text = pretty_clause(
            dataclasses.replace(failure.goal, goal=fn("lt")(small.args[0], large)), engine
        )
        if failure.refuted:
            return f"{entry.decreases} does not get smaller in the call {call}: this is false\n      {text}"
        return (
            f"cannot see that the recursion ends: the call {call} needs\n      {text}\n"
            "    If that is true, prove a theorem that implies it before this definition"
        )

    # -- rebuilding ------------------------------------------------------------------------

    def _record(self, kind: str, name: str) -> None:
        """Make ``name`` the newest function or proof."""

        self._history = [item for item in self._history if item != (kind, name)]
        self._history.append((kind, name))

    def _depending_on(self, changed: str) -> set[str]:
        """``changed`` and the functions that use it."""

        calls = self._calls
        found = {changed}
        while more := {k for k, u in calls.items() if k not in found and found & set(u.values())}:
            found |= more
        return found

    def _rebuild(
        self,
        changed: Optional[str] = None,
        first: Optional[Callable[[_State], object]] = None,
    ) -> None:
        """A new engine from the current sources, in the order they came.

        ``first`` runs before them, so its version of a datatype counts.
        ``changed`` and whatever depends on it come last. A function other
        than ``changed`` that does not translate any more is left out, with
        a warning."""

        affected = self._depending_on(changed) if changed is not None else set()

        def is_affected(item: Tuple[str, str]) -> bool:
            kind, name = item
            if kind == "function":
                return name in affected
            return bool(affected & self._theorems[name]._uses())

        items = [i for i in self._history if i[0] == "function" or i[1] in self._theorems]
        if changed is not None:
            items = [i for i in items if i != ("function", changed)]
            items = [
                *(i for i in items if not is_affected(i)),
                ("function", changed),
                *(i for i in items if is_affected(i)),
            ]
        self._history = items
        state = _State(self.libraries)
        building, self._building = self._building, []
        self._current = state
        finished = False
        try:
            if first is not None:
                first(state)
            for kind, name in list(items):
                if kind == "theorem":
                    self._theorems[name]._restate(state, affected)
                    continue
                try:
                    self._compiled(state, name)
                except (ValueError, _Changed) as exc:
                    if name == changed:
                        raise
                    if state.partial:
                        raise
                    warnings.warn(f"{name} no longer translates: {exc}", stacklevel=5)
            finished = True
        finally:
            self._building = building
            if not finished:
                self._current = None
        for name, theorem in self._theorems.items():
            if ("theorem", name) not in items:
                theorem._restate(state, affected)

    # -- running the Python functions ----------------------------------------------------------

    def _runnable(self, entry: _Function, uses: Mapping[str, str]) -> Callable[..., Any]:
        """A copy of ``entry.function`` that calls the functions registered
        now. (While a decorator runs, its function's own name is not bound
        yet, or is bound to the previous version.)"""

        copies: Dict[str, Callable[..., Any]] = {}

        def copy(entry: _Function, uses: Mapping[str, str], key: Optional[str]) -> Callable[..., Any]:
            original = entry.function
            scope = dict(original.__globals__)
            cells = tuple(
                types.CellType() if name in uses else cell
                for name, cell in zip(original.__code__.co_freevars, original.__closure__ or ())
            )
            made = types.FunctionType(original.__code__, scope, original.__name__, None, cells or None)
            if key is not None:
                copies[key] = made
            for name, used in uses.items():
                if used not in copies:
                    copy(self._functions[used], self._state.uses[used], used)
                scope[name] = copies[used]
                if name in original.__code__.co_freevars:
                    cells[original.__code__.co_freevars.index(name)].cell_contents = copies[used]
            return made

        return copy(entry, uses, self._key(entry.function))

    def _inputs(
        self, entry: _Function, sorts: Sequence[TypeTerm], limit: int, seconds: float
    ) -> Iterator[Tuple[Tuple[Term, ...], List[Any]]]:
        """Small arguments of the given types, as terms and as Python values."""

        state = self._state
        scope = _Names(self, state, entry)
        grounded = tuple(ground(s) for s in sorts)
        values, count, deadline = Values(state.logic), 0, time.monotonic() + seconds
        for size in range(12):
            for terms in values.tuples(grounded, size):
                yield terms, [to_python(t, s, scope) for t, s in zip(terms, grounded)]
                count += 1
                if count >= limit or time.monotonic() > deadline:
                    return

    def _compare_with_python(self, key: str, limit: int = 60, seconds: float = 1.0) -> int:
        """Check the translation against the function on small arguments.
        Returns how many could be compared."""

        state, entry = self._state, self._functions[key]
        info = state.functions[key]
        run = self._runnable(entry, state.uses[key])
        result, scope = ground(info.signature.result_sort), _Names(self, state, entry)
        evaluator, compared = state.engine.derive(), 0
        for terms, arguments in self._inputs(entry, info.signature.arg_sorts, limit, seconds):
            shown = f"{key}({', '.join(map(repr, arguments))})"
            try:
                actual = run(*arguments)
            except Exception as exc:
                raise entry.source.error(f"{shown} raises {type(exc).__name__}: {exc}") from exc
            try:
                expected = to_python(evaluator.normalize(Fun(info.symbol, terms)), result, scope)
            except (NormalizationDiverged, RecursionError, ValueError):
                continue
            if actual != expected or type(actual) is not type(expected):
                raise entry.source.error(
                    f"the translation is wrong: {shown} returns {actual!r}, but its equations "
                    f"give {expected!r}. Please report this."
                )
            compared += 1
        return compared

    def equations(self, function: Callable[..., Any]) -> "Equations":
        """The equations that define ``function`` in the logic."""

        key = self._key(function)
        if key is None:
            raise ValueError(f"{getattr(function, '__name__', function)} is not defined with @define")
        state = self._state
        self._compiled(state, key)
        return Equations(
            tuple(
                f"{pretty(left, state.engine)} = {pretty(right, state.engine)}"
                for definition in state.definitions[key]
                for left, right in definition.equations
            )
        )

    # -- theorems --------------------------------------------------------------------------------

    def theorem(self, function: Callable[..., bool]) -> "PyTheorem":
        """State that ``function`` returns ``True`` for all arguments.

        The statement is tested on small arguments first; :class:`Refuted`
        is raised if it is false for some. It is proved by calling
        :meth:`PyTheorem.prove` or with :meth:`PyTheorem.session`.
        """

        return self._state_theorem(function, _visible(2))

    def _state_theorem(
        self, function: Callable[..., bool], namespace: Mapping[str, Any]
    ) -> "PyTheorem":
        entry = _read(function, namespace)
        if entry.name in self._functions:
            raise entry.source.error(f"{entry.name} is already the name of a function", entry.source.node)
        new = PyTheorem(self, entry)
        try:
            new._translate(self._state)
        except _Changed:
            self._rebuild(None, new._signature)
            new._translate(self._state)
        old = self._theorems.get(entry.name)
        if old is not None and old._state is new._state and old._statement == new._statement:
            old.entry = entry
            return old
        new.test()
        if old is not None and old.proved:
            # The engine has the old statement as a lemma.
            del self._theorems[entry.name]
            self._rebuild()
            new._translate(self._state)
        self._theorems[entry.name] = new
        return new


def _visible(depth: int) -> Mapping[str, Any]:
    """The names visible to the caller ``depth`` frames up."""

    frame = sys._getframe(depth)
    if frame.f_locals is frame.f_globals:
        return frame.f_globals
    return ChainMap(dict(frame.f_locals), frame.f_globals)


def _hints(entry: _Function) -> Dict[str, Any]:
    try:
        return typing.get_type_hints(
            entry.function, None, entry.namespace, include_extras=True
        )
    except NameError as exc:
        raise entry.source.error(f"in a type annotation, {exc}", entry.source.node) from None


class Equations(Tuple[str, ...]):
    """Equations as text, one per line when shown."""

    def __new__(cls, lines: Tuple[str, ...]) -> "Equations":
        return super().__new__(cls, lines)

    def __str__(self) -> str:
        return "\n".join(self)

    __repr__ = __str__


@dataclass(eq=False)
class PyTheorem:
    """A statement about Python functions, and its proof once it has one.

    Calling it runs the statement: ``rev_rev([1, 2]) == True``.
    """

    module: Module
    entry: _Function
    result: Optional[ProofResult] = field(default=None, repr=False)
    _statement: Optional[Statement] = field(default=None, repr=False)
    _sorts: Tuple[TypeTerm, ...] = field(default=(), repr=False)
    _theorem: Optional[K.Theorem] = field(default=None, repr=False)
    _session: Optional[ProofSession] = field(default=None, repr=False)
    _state: Optional[_State] = field(default=None, repr=False)
    _replay: Optional[Callable[[], object]] = field(default=None, repr=False)
    _note: str = field(default="", repr=False)

    def __call__(self, *args: Any, **kwargs: Any) -> bool:
        return bool(self.entry.function(*args, **kwargs))

    @property
    def name(self) -> str:
        return self.entry.name

    def _signature(self, state: _State) -> Tuple[TypeTerm, ...]:
        source = self.entry.source
        hints = _hints(self.entry)
        sorts = []
        for name in self.entry.params:
            if name not in hints:
                raise source.error(f"argument {name} needs a type annotation", source.node)
            try:
                sorts.append(from_annotation(hints[name], state, self.entry.namespace))
            except UnsupportedType as exc:
                raise source.error(f"the type of argument {name}: {exc}", source.node) from None
        return tuple(sorts)

    def _translate(self, state: _State) -> None:
        self._sorts = self._signature(state)
        params = list(zip(self.entry.params, self._sorts))
        scope = _Names(self.module, state, self.entry)
        self._statement = translate_statement(self.entry.source, scope, params)
        self._state = state

    def _uses(self) -> set[str]:
        """The functions the statement mentioned when last translated."""

        return set(self._statement.uses.values()) if self._statement is not None else set()

    def _current(self) -> _State:
        state = self.module._state
        if self._state is not state or self._statement is None:
            self._translate(state)
        return state

    @property
    def clause(self) -> Clause:
        """The statement as a goal for the prover."""

        state = self._current()
        assert self._statement is not None
        s = self._statement
        return Clause(s.assumptions, s.goal, s.disequalities, engine=state.engine)

    @property
    def proved(self) -> bool:
        return self.theorem is not None

    @property
    def theorem(self) -> Optional[K.Theorem]:
        """The kernel theorem, or ``None`` if there is no proof (yet)."""

        self.module._state  # re-proves theorems if the engine is out of date
        return self._theorem

    def test(self, limit: int = 500, seconds: float = 1.0) -> int:
        """Run the statement on small arguments. Returns how many; raises
        :class:`Refuted` if it is false for one of them."""

        self._current()
        assert self._statement is not None
        run = self.module._runnable(self.entry, self._statement.uses)
        names = self.entry.params
        count = 0
        for _, arguments in self.module._inputs(self.entry, self._sorts, limit, seconds):
            if run(*arguments) is not True:
                raise Refuted(self.name, dict(zip(names, arguments)))
            count += 1
        return count

    def prove(
        self,
        induct: "str | Callable[..., Any] | None" = None,
        by: Any = None,
        rewrite: bool = True,
        **options: Any,
    ) -> ProofResult:
        """Prove the statement automatically, or with the tactic ``by``.
        Raises :class:`~fiddlehead.ProofFailed` if that fails.

        ``induct`` chooses the induction: an argument (``"xs"``), or a call
        whose recursion to follow, given as text (``"merge(xs, ys)"``) or
        as the function, for its first suitable call in the statement.

        Later proofs use the theorem to rewrite from left to right, where
        that simplifies; ``rewrite=False`` prevents this.
        """

        state, clause = self._current(), self.clause
        if by is not None:
            if induct is not None or options:
                raise ValueError("by= cannot be combined with other options")
            session = ProofSession(clause, state.engine)
            session.run(by)
            self._finish(session, rewrite)
            self._replay = lambda: self.prove(by=by, rewrite=rewrite)
            assert self.result is not None
            return self.result
        result = self._search(clause, state, induct, options)
        if not result or result.theorem is None:
            raise ProofFailed(self.name, result)
        for index, extra in enumerate(result.lemmas):
            self._register(f"{self.name}.speculated.{index}", extra, rewrite)
        self._accept(result, rewrite)
        self._replay = lambda: self.prove(induct=induct, rewrite=rewrite, **options)
        return result

    def _search(
        self, clause: Clause, state: _State, induct: Any, options: Dict[str, Any]
    ) -> ProofResult:
        engine = state.engine
        calls = find_calls(clause, engine)
        if isinstance(induct, str) and induct.isidentifier():
            variable = next((v for v in clause_vars(clause) if v.name == induct), None)
            if variable is None:
                raise ValueError(f"{self.name} has no argument {induct}")
            return _prove(clause, engine, **{**options, "var": variable})
        if isinstance(induct, str):
            params = list(zip(self.entry.params, self._sorts))
            scope = _Names(self.module, state, self.entry)
            call = translate_expression(self.entry.source, scope, params, induct)
            if not isinstance(call, Fun):
                raise ValueError(f"{induct} is not a call")
            return prove_by_calls(clause, engine, call, **options)
        attempts: List[Callable[[], ProofResult]] = [
            functools.partial(prove_by_calls, clause, engine, c, **options) for c in calls
        ]
        if induct is not None:
            key = self.module._key(induct)
            if key is None:
                raise ValueError(f"{getattr(induct, '__name__', induct)} is not defined with @define")
            symbol = self.module._compiled(state, key).symbol
            attempts = [a for a, c in zip(attempts, calls) if c.symbol == symbol]
            if not attempts:
                raise ValueError(f"{self.name} has no call to {key} with variables as arguments")
        else:
            # A function defined by a measure says best how to do induction;
            # otherwise start with ordinary induction.
            special = sum(engine.logic.definitions[c.symbol].recursive_position is None for c in calls)
            attempts = attempts[: special + 2]
            attempts.insert(special, lambda: _prove(clause, engine, **options))
        failure: Optional[ProofResult] = None
        problem: Optional[RecursionFailed] = None
        for attempt in attempts:
            try:
                result = attempt()
            except RecursionFailed as exc:
                problem = problem or exc
                continue
            if result:
                return result
            if failure is None:
                failure = result
        if failure is None:
            raise problem or ValueError(f"no induction applies to {self.name}")
        return failure

    def session(self) -> ProofSession:
        """Start an interactive proof; finish it with :meth:`qed`."""

        self._session = ProofSession(self.clause, self._current().engine)
        return self._session

    def qed(self, rewrite: bool = True) -> K.Theorem:
        """Finish the proof started with :meth:`session`."""

        session = self._session
        if session is None:
            raise ValueError(f"Start a proof of {self.name} with {self.name}.session() first")
        if session.engine is not self.module._state.engine:
            raise ValueError(
                f"A definition has changed since the proof of {self.name} was started; start again"
            )
        self._finish(session, rewrite)
        script = session.script()

        def replay() -> None:
            again = self.session()
            namespace: Dict[str, Any] = {n: getattr(_tactics, n) for n in _tactics.__all__}
            namespace.update(session=again, engine=again.engine, parse=parse, parse_term=parse_term)
            exec(script, namespace)  # noqa: S102 - written by session.script()
            self.qed(rewrite)

        self._replay = replay
        assert self._theorem is not None
        return self._theorem

    def _finish(self, session: ProofSession, rewrite: bool) -> None:
        if not session.qed() or session.theorem is None:
            raise TacticError("qed", "goals remain:\n" + session.show())
        self._accept(
            ProofResult(True, session.trace, theorem=session.theorem, engine=session.engine), rewrite
        )

    def _accept(self, result: ProofResult, rewrite: bool) -> None:
        assert result.theorem is not None
        self._register(self.name, result.theorem, rewrite)
        self.result, self._theorem, self._note = result, result.theorem, ""
        self.module._record("theorem", self.name)

    def _register(self, name: str, theorem: K.Theorem, rewrite: bool) -> None:
        engine = self._current().engine
        env = get_theorem_environment(engine)
        env.register_lemma(Lemma(name, theorem))
        if rewrite:
            try:
                env.register_lemma_rewrite(name)
            except ValueError:
                return  # neither side is simpler: usable by name only
            env.activate_scope("lemmas")

    def _restate(self, state: _State, changed: set[str]) -> None:
        """Move to a new engine, proving the theorem again unless it is
        about a function that changed."""

        had_proof, replay = self._theorem is not None, self._replay
        self.result = self._theorem = self._session = self._replay = None
        before = self._uses()
        self._statement = None
        try:
            self._translate(state)
        except (ValueError, _Changed) as exc:
            self._note = str(exc)
            return
        assert self._statement is not None
        about = changed & (before | self._uses())
        if not had_proof or replay is None:
            return
        if about:
            self._note = f"{', '.join(sorted(about))} changed since it was proved"
            return
        history = self.module._history
        try:
            replay()
        except ValueError as exc:
            self._note = f"its proof no longer works: {exc}"
        finally:
            self.module._history = history  # this is not a new proof

    def __str__(self) -> str:
        theorem = self.theorem
        if self._note and theorem is None:
            return f"{self.name}: not proved ({self._note})"
        text = pretty_clause(self.clause, self.module.engine)
        return f"{self.name}: {text}  [{'proved' if theorem is not None else 'not proved'}]"

    __repr__ = __str__

    def _repr_html_(self) -> str:
        from ..display import clause_html, theorem_html

        theorem = self.theorem
        if theorem is not None:
            return theorem_html(theorem)
        return clause_html(self.clause, self.module.engine)


__all__ = ["Equations", "Module", "PyTheorem", "Refuted"]
