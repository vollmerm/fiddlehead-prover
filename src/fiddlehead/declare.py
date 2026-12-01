from __future__ import annotations

"""Declarations on a live engine: datatypes, functions, definitions, lemmas.

These are the one-call versions of the theory machinery, for scripts and
notebooks::

    declare_datatype(engine, "Tree", [("leaf", []), ("node", ["Tree", "Nat", "Tree"])])
    define(engine, "size", (["Tree"], "Nat"), [(size(leaf), zero), ...])
    thm = lemma(engine, "size-mirror", "size(mirror(t)) = size(t)")

Each declaration goes through the kernel (datatypes and definitions are
conservative extensions; ``axiomatic=True`` asserts instead). Precedences
are chosen automatically so definitions rewrite left to right, signatures
are registered at declaration time, and datatypes get an induction scheme.
"""

from typing import Any, Optional, Sequence, Tuple, Union

from .logic import kernel as K
from .parse import parse_clause
from .proof import Clause, ProofResult, prove, render_failure
from .rewrite import Engine, Rule, SortSignature, register_sort_signature
from .syntax import Term, TypeVar, Var
from .theory import (
    Lemma,
    _signature,
    datatype_scheme,
    get_theorem_environment,
    make_datatype,
)


class ProofFailed(ValueError):
    """A lemma could not be proved; ``result`` has the diagnostics."""

    def __init__(self, name: str, result: ProofResult) -> None:
        super().__init__(f"Could not prove {name}.\n{render_failure(result)}")
        self.result = result


def declare_datatype(
    engine: Engine,
    name: str,
    constructors: Sequence[Tuple[str, Sequence[object]]],
    params: Sequence[TypeVar] = (),
) -> K.Datatype:
    """Declare a free datatype (constructor argument types may be sort names;
    the datatype's own name means itself). Registers signatures, constructor
    precedences, and an induction scheme."""

    decl = make_datatype(name, constructors, params)
    dt = engine.logic.declare_datatype(decl.name, decl.constructors, decl.params)
    engine.sort_arities.setdefault(name, len(decl.params))
    for symbol, args in decl.constructors:
        register_sort_signature(engine, symbol, SortSignature(args, dt.type))
        engine.config.precedence.setdefault(symbol, 1 if args else 0)
        engine.bridge.mark_synced(symbol)
    scheme = datatype_scheme(decl)
    if scheme.name not in engine.schemes:
        engine.register_scheme(scheme)
    return dt


def declare_function(
    engine: Engine, name: str, signature: object, precedence: Optional[int] = None
) -> None:
    """Declare an uninterpreted function symbol (``signature`` may be
    ``(arg_sorts, result_sort)`` with sort names)."""

    register_sort_signature(engine, name, _signature(signature))
    if precedence is not None:
        engine.config.precedence[name] = precedence


def define(
    engine: Engine,
    name: str,
    signature: object,
    equations: Sequence[Tuple[Any, ...]],
    axiomatic: bool = False,
    precedence: Optional[int] = None,
    scope: str = "definitions",
) -> Tuple[Rule, ...]:
    """Define ``name`` by pattern-matching equations and activate them.

    The kernel checks the definition (constructor patterns, structural
    recursion) unless ``axiomatic=True``.
    """

    env = get_theorem_environment(engine)
    rules = env.define(
        name,
        _signature(signature),
        [(e[0], e[1], str(e[2]) if len(e) > 2 else f"{name}.{i}") for i, e in enumerate(equations)],
        scope=scope,
        axiomatic=axiomatic,
        precedence=precedence,
    )
    env.activate_scope(scope)
    return rules


def lemma(
    engine: Engine,
    name: str,
    statement: Union[Clause, str],
    var: Optional[Var] = None,
    rewrite: bool = True,
    orientation: str = "auto",
    scope: str = "lemmas",
    **prove_options: object,
) -> K.Theorem:
    """Prove ``statement`` (a :class:`Clause` or text for :func:`parse_clause`),
    register it as lemma ``name`` and, with ``rewrite``, as an active rewrite
    rule. Without ``var=``, the induction variable is chosen automatically.

    Raises :class:`ProofFailed` (with counterexample, stuck goals and lemma
    suggestions in the message) when the proof fails.
    """

    clause = parse_clause(statement, engine) if isinstance(statement, str) else statement
    options = dict(prove_options)
    if var is not None:
        options["var"] = var
    else:
        options.setdefault("auto_induction", True)
    result = prove(clause, engine, **options)  # type: ignore[arg-type]
    if not result or result.theorem is None:
        raise ProofFailed(name, result)
    env = get_theorem_environment(engine)
    for index, extra in enumerate(result.lemmas):
        helper = f"{name}.speculated.{index}"
        env.register_lemma(Lemma(helper, extra))
        try:
            env.register_lemma_rewrite(helper, scope=scope)
        except ValueError:
            pass
    env.register_lemma(Lemma(name, result.theorem))
    if rewrite:
        env.register_lemma_rewrite(name, scope=scope, orientation=orientation)
        env.activate_scope(scope)
    return result.theorem
