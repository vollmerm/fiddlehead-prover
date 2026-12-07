"""Prove theorems about ordinary Python functions.

::

    from typing import TypeVar
    from fiddlehead.python import Nat, define, theorem

    A = TypeVar("A")

    @define
    def rev(xs: list[A]) -> list[A]:
        match xs:
            case []:         return []
            case [x, *rest]: return rev(rest) + [x]

    rev([1, 2, 3])                      # an ordinary function: [3, 2, 1]

    @theorem
    def rev_append(xs: list[A], ys: list[A]):
        return rev(xs + ys) == rev(ys) + rev(xs)

    rev_append.prove()

``define`` and ``theorem`` use one shared :class:`Module`, ``default_module()``.
Make your own for a separate set of definitions, or to choose the libraries
proofs may use. See ``docs/python-functions.md``.
"""

from __future__ import annotations

from typing import Any, Callable, Optional, TypeVar, overload

from .module import Equations, Module, PyTheorem, Refuted, _visible
from .translate import TranslationError, implies, monus
from .types import Nat

_C = TypeVar("_C", bound=Callable[..., Any])
_default = Module()


def default_module() -> Module:
    """The module used by :func:`define`, :func:`theorem` and :func:`equations`."""

    return _default


def reset() -> None:
    """Forget everything in the default module."""

    global _default
    _default = Module()


@overload
def define(function: _C) -> _C: ...


@overload
def define(*, decreases: str) -> Callable[[_C], _C]: ...


def define(function: Optional[_C] = None, *, decreases: Optional[str] = None) -> Any:
    """:meth:`Module.define` in the default module."""

    if function is None:
        return lambda f: _default._add(f, _visible(2), decreases)
    return _default._add(function, _visible(2))


def theorem(function: Callable[..., bool]) -> PyTheorem:
    """:meth:`Module.theorem` in the default module."""

    return _default._state_theorem(function, _visible(2))


def equations(function: Callable[..., Any]) -> Equations:
    """:meth:`Module.equations` in the default module."""

    return _default.equations(function)


__all__ = [
    "Equations",
    "Module",
    "Nat",
    "PyTheorem",
    "Refuted",
    "TranslationError",
    "default_module",
    "define",
    "equations",
    "implies",
    "monus",
    "reset",
    "theorem",
]
