"""Python types and values, and the sorts and terms that stand for them.

======================  ===========================================
``Nat``                 ``Nat`` (an ``int`` that is never negative)
``bool``                ``Bool``
``list[A]``             ``List[A]``
``tuple[A, B]``         ``Prod[A, B]`` (``Tuple3[A, B, C]``, ...)
``Optional[A]``         ``Option[A]``
union of dataclasses    a datatype, one constructor per class
``TypeVar``             a type variable
======================  ===========================================
"""

from __future__ import annotations

import dataclasses
import types
import typing
from dataclasses import dataclass
from typing import Annotated, Any, Dict, Iterator, List, Mapping, Optional, Protocol, Tuple, Union

from ..logic import kernel as K
from ..syntax import Fun, Term, TypeConst, TypeTerm, TypeVar, nil, zero
from ..validation import _apply_type_subst


class _NatMarker:
    def __repr__(self) -> str:
        return "Nat"


#: A natural number: an ``int`` that is never negative.
Nat = Annotated[int, _NatMarker()]

NAT = TypeConst("Nat")
BOOL = TypeConst("Bool")


def list_of(element: TypeTerm) -> TypeConst:
    return TypeConst("List", (element,))


def option_of(element: TypeTerm) -> TypeConst:
    return TypeConst("Option", (element,))


class UnsupportedType(ValueError):
    """An annotation with no counterpart in the logic."""


@dataclass(frozen=True)
class ClassInfo:
    """A dataclass as a constructor of the datatype ``sort``."""

    cls: type
    symbol: str
    sort: str
    fields: Tuple[str, ...]


class TypeScope(Protocol):
    """What types depend on: the datatypes declared so far."""

    @property
    def logic(self) -> K.LogicEnv: ...

    def datatype(self, classes: Tuple[type, ...], namespace: Mapping[str, Any]) -> TypeTerm: ...

    def class_of(self, symbol: str) -> Optional[ClassInfo]: ...

    def feature(self, name: str) -> str:
        """The symbol for a built-in operation, declared on first use."""

    def tuples(self, count: int) -> None:
        """Declare tuples of length ``count`` if needed."""


# -- annotations -----------------------------------------------------------


def from_annotation(annotation: Any, scope: TypeScope, namespace: Mapping[str, Any]) -> TypeTerm:
    """The sort for a (resolved) Python annotation."""

    def convert(ann: Any) -> TypeTerm:
        if typing.get_origin(ann) is Annotated:
            if any(isinstance(m, _NatMarker) for m in ann.__metadata__):
                return NAT
            return convert(ann.__origin__)
        if type(ann).__name__ == "TypeAliasType":  # type Tree = Leaf | Node
            return convert(ann.__value__)
        if isinstance(ann, typing.TypeVar):
            return TypeVar(ann.__name__)
        if ann is bool:
            return BOOL
        if ann is int:
            raise UnsupportedType(
                "int includes negative numbers, which are not supported; use Nat "
                "(from fiddlehead.python) for numbers that are never negative"
            )
        origin, args = typing.get_origin(ann), typing.get_args(ann)
        if ann in (list, typing.List) or ann in (tuple, typing.Tuple):
            raise UnsupportedType("say what is in it, e.g. list[Nat] or tuple[Nat, bool]")
        if origin is list:
            return list_of(convert(args[0]))
        if origin is tuple:
            if len(args) < 2 or Ellipsis in args:
                raise UnsupportedType("tuples must have a fixed length of at least two")
            scope.tuples(len(args))
            return tuple_type([convert(a) for a in args])
        if origin in (Union, types.UnionType):
            rest = tuple(a for a in args if a is not type(None))
            if len(rest) < len(args):
                inner = convert(rest[0] if len(rest) == 1 else Union[rest])
                if isinstance(inner, TypeConst) and inner.name == "Option":
                    raise UnsupportedType("Optional inside Optional is the same type in Python")
                scope.feature("none")
                return option_of(inner)
            if all(isinstance(a, type) and dataclasses.is_dataclass(a) for a in rest):
                return scope.datatype(rest, namespace)
        if isinstance(ann, type) and dataclasses.is_dataclass(ann):
            return scope.datatype((ann,), namespace)
        if isinstance(ann, type) and ann.__module__ != "builtins" and ann.__subclasses__():
            subclasses: List[type] = ann.__subclasses__()
            raise UnsupportedType(
                f"use a union of the dataclasses, e.g. {ann.__name__} = "
                + " | ".join(c.__name__ for c in subclasses)
            )
        name = ann.__name__ if isinstance(ann, type) else ann
        raise UnsupportedType(f"{name} is not a supported type")

    return convert(annotation)


def tuple_names(count: int) -> Tuple[str, str]:
    """The sort and the constructor of tuples of length ``count``."""

    return ("Prod", "pair") if count == 2 else (f"Tuple{count}", f"tuple{count}")


def tuple_type(items: List[TypeTerm]) -> TypeConst:
    return TypeConst(tuple_names(len(items))[0], tuple(items))


def is_tuple(type_term: TypeTerm) -> bool:
    return isinstance(type_term, TypeConst) and (
        len(type_term.args) >= 2 and type_term.name == tuple_names(len(type_term.args))[0]
    )


def show_type(type_term: TypeTerm) -> str:
    """A sort written as a Python annotation."""

    if isinstance(type_term, TypeVar):
        return "?" if type_term.name.startswith("?") else type_term.name
    assert isinstance(type_term, TypeConst)
    args = ", ".join(show_type(a) for a in type_term.args)
    name = {"Bool": "bool", "List": "list", "Option": "Optional"}.get(
        type_term.name, type_term.name.lstrip("'")
    )
    if is_tuple(type_term):
        name = "tuple"
    return f"{name}[{args}]" if args else name


# -- constructors ------------------------------------------------------------


def constructors(
    type_term: TypeTerm, logic: K.LogicEnv
) -> Optional[List[Tuple[str, Tuple[TypeTerm, ...]]]]:
    """The constructors of a datatype, with argument types instantiated."""

    if not isinstance(type_term, TypeConst):
        return None
    dt = logic.datatypes.get(type_term.name)
    if dt is None:
        return None
    subst: Dict[TypeVar, TypeTerm] = dict(zip(dt.params, type_term.args))
    return [(c.symbol, tuple(_apply_type_subst(t, subst) for t in c.arg_types)) for c in dt.constructors]


def numeral(n: int, base: Term = zero) -> Term:
    for _ in range(n):
        base = Fun("S", (base,))
    return base


def strip_successors(term: Term) -> Tuple[int, Term]:
    """``S(S(t))`` as ``(2, t)``."""

    count = 0
    while isinstance(term, Fun) and term.symbol == "S":
        term = term.args[0]
        count += 1
    return count, term


# -- values ------------------------------------------------------------------


def to_python(term: Term, type_term: TypeTerm, scope: TypeScope) -> Any:
    """The Python value of a constructor term. Raises ``ValueError`` for a
    term that is not a value."""

    assert isinstance(type_term, TypeConst)
    if not isinstance(term, Fun):
        raise ValueError(f"{term} is not a value")
    if type_term == NAT:
        count, rest = strip_successors(term)
        if rest != zero:
            raise ValueError(f"{term} is not a value")
        return count
    if type_term == BOOL and term.symbol in ("true", "false"):
        return term.symbol == "true"
    if type_term.name == "List":
        items = []
        while isinstance(term, Fun) and term.symbol == "cons":
            items.append(to_python(term.args[0], type_term.args[0], scope))
            term = term.args[1]
        if term != nil:
            raise ValueError(f"{term} is not a value")
        return items
    if is_tuple(type_term) and len(term.args) == len(type_term.args):
        return tuple(to_python(a, t, scope) for a, t in zip(term.args, type_term.args))
    if type_term.name == "Option" and term.symbol in ("none", "some"):
        return None if term.symbol == "none" else to_python(term.args[0], type_term.args[0], scope)
    info = scope.class_of(term.symbol)
    cases = dict(constructors(type_term, scope.logic) or ())
    if info is None or term.symbol not in cases:
        raise ValueError(f"{term} is not a value")
    return info.cls(*(to_python(a, t, scope) for a, t in zip(term.args, cases[term.symbol])))


class Values:
    """Enumerates the values of a type from small to large. A constructor
    with arguments has size 1 plus its arguments' sizes, others size 0."""

    def __init__(self, logic: K.LogicEnv) -> None:
        self.logic = logic
        self.cache: Dict[Tuple[Tuple[TypeTerm, ...], int], List[Tuple[Term, ...]]] = {}

    def of_size(self, type_term: TypeTerm, size: int) -> Iterator[Term]:
        cases = constructors(type_term, self.logic)
        if cases is None:
            raise ValueError(f"cannot enumerate {show_type(type_term)}")
        for symbol, args in cases:
            if not args:
                if size == 0:
                    yield Fun(symbol, ())
            elif size > 0:
                for combo in self.tuples(args, size - 1):
                    yield Fun(symbol, combo)

    def tuples(self, type_terms: Tuple[TypeTerm, ...], size: int) -> List[Tuple[Term, ...]]:
        """Tuples of values whose sizes add up to ``size``."""

        if not type_terms:
            return [()] if size == 0 else []
        key = (type_terms, size)
        if key not in self.cache:
            first, rest = type_terms[0], type_terms[1:]
            sizes = range(size + 1) if rest else (size,)
            self.cache[key] = [
                (head, *tail)
                for n in sizes
                for head in self.of_size(first, n)
                for tail in self.tuples(rest, size - n)
            ]
        return self.cache[key]


def ground(type_term: TypeTerm) -> TypeTerm:
    """Type variables as ``Nat``: testing at one type is enough to refute."""

    if isinstance(type_term, TypeVar):
        return NAT
    assert isinstance(type_term, TypeConst)
    return TypeConst(type_term.name, tuple(ground(a) for a in type_term.args))
