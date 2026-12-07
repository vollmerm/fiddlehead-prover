"""A small library of kernel-checked theories (``lib.*``) and languages.

Everything here is declared through kernel datatypes and structural
definitions, and every lemma is proved by the prover at install time: the
library introduces no axioms. Install by name; dependencies come first::

    from fiddlehead.lib import install_library
    install_library(engine, "lang.hoare")
"""

from typing import Callable, Dict, List, Optional, Tuple

from ..rewrite import Engine
from ..theory import Theory, install_theory, list_theory, map_theory, nat_theory


def _registry() -> Dict[str, Tuple[Tuple[str, ...], Callable[[], Optional[Theory]]]]:
    from .arith import arith_lib
    from .bag import bag_lib
    from .bool import bool_lib
    from .list import list_lib
    from .maps import map_lib
    from .nat import nat_lib
    from .option import option_lib
    from .prod import prod_lib
    from .sets import set_lib
    from .sort import sort_lib
    from .state import state_lib
    from ..lang.assertions import assertion_theory
    from ..lang.imp import imp_theory
    from ..lang.stack import stack_theory

    return {
        "core.nat": ((), nat_theory),
        "core.list": ((), list_theory),
        "core.map": ((), map_theory),
        "lib.bool": ((), bool_lib),
        "lib.nat": (("core.nat",), nat_lib),
        "lib.arith": (("lib.nat",), arith_lib),
        "lib.list": (("lib.nat", "lib.bool", "core.list"), list_lib),
        "lib.option": (("core.map",), option_lib),
        "lib.prod": (("lib.arith", "core.list"), prod_lib),
        "lib.sort": (("lib.list", "lib.bool"), sort_lib),
        "lib.bag": (("lib.list",), bag_lib),
        "lib.set": (("lib.list", "lib.bool"), set_lib),
        "lib.map": (("lib.option", "lib.nat"), map_lib),
        "lib.state": (("lib.nat", "core.map"), state_lib),
        "lang.imp": (("lib.nat", "lib.state", "lib.bool"), imp_theory),
        "lang.assn": (("lang.imp",), assertion_theory),
        "lang.stack": (("lang.imp", "lib.list"), stack_theory),
        "lang.hoare": (("lang.assn",), lambda: None),
    }


def library_theories(*names: str) -> List[Theory]:
    """The library theories ``names`` and those they depend on, dependencies
    first (names that are not libraries are skipped)."""

    registry = _registry()
    out: List[Theory] = []
    seen: set[str] = set()

    def visit(name: str) -> None:
        if name in seen or name not in registry:
            return
        seen.add(name)
        deps, make = registry[name]
        for dep in deps:
            visit(dep)
        theory = make()
        if theory is not None:
            out.append(theory)

    for name in names:
        visit(name)
    return out


def install_library(engine: Engine, *names: str) -> None:
    """Install library theories (and their dependencies) into ``engine``."""

    registry = _registry()
    done = set(engine.installed_theories)

    def install(name: str) -> None:
        if name in done:
            return
        if name not in registry:
            raise ValueError(f"Unknown library {name!r}; known: {sorted(registry)}")
        deps, make = registry[name]
        for dep in deps:
            install(dep)
        theory = make()
        if theory is not None:
            install_theory(engine, theory)
        done.add(name)

    for name in names:
        install(name)


__all__ = ["install_library", "library_theories"]
