from __future__ import annotations

"""The trusted kernel.

Everything Fiddlehead proves is ultimately a :class:`Theorem`, and the only
way to obtain a ``Theorem`` is through the functions in this module. Proof
search, tactics, and the rewriting engine are untrusted: they may only build
theorems by calling these rules, so a bug in them can make a proof fail but
cannot make a false statement provable.

Trusted base: this module, :mod:`.formula`, term representation and matching
in :mod:`fiddlehead.syntax`, and type inference in
:mod:`fiddlehead.validation`.

The logic (see :mod:`.formula`) is many-sorted, polymorphic equational Horn
logic over free datatypes, with:

* equality rules (refl, sym, trans, congruence, instantiation);
* hypothesis rules (assume, use of schematic hypotheses, cut, weakening);
* Boolean case analysis, and the ``eq`` function's characterization;
* datatypes: distinctness and injectivity of constructors, and structural
  induction with generalized (schematic) induction hypotheses;
* conservative extensions: datatype declarations, uninterpreted function
  declarations, and a definitional principle for pattern-matching,
  structurally recursive functions;
* AC equality, justified by user-proved associativity/commutativity theorems;
* explicit axioms, which are tracked: every theorem records the names of the
  axioms it depends on.
"""

from dataclasses import dataclass, field
from typing import Dict, FrozenSet, Iterable, Mapping, Optional, Sequence, Tuple

from ..syntax import Fun, Term, TypeConst, TypeTerm, TypeVar, Var, apply_subst
from ..validation import (
    SortSignature,
    _apply_type_subst,
    _infer_type_inner,
    _unify_types,
)
from .formula import Eqn, Hyp, Sequent, is_bound_name, term_vars

TRUE = Fun("true", ())
FALSE = Fun("false", ())


class KernelError(ValueError):
    """Raised when a primitive inference rule is applied incorrectly."""


# ---------------------------------------------------------------------------
# Environment (signature + declarations)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Constructor:
    symbol: str
    arg_types: Tuple[TypeTerm, ...]
    recursive_positions: Tuple[int, ...]


@dataclass(frozen=True)
class Datatype:
    name: str
    params: Tuple[TypeVar, ...]
    constructors: Tuple[Constructor, ...]

    @property
    def type(self) -> TypeConst:
        return TypeConst(self.name, self.params)


@dataclass(frozen=True)
class Definition:
    symbol: str
    signature: SortSignature
    equations: Tuple[Eqn, ...]
    recursive_position: Optional[int]


class LogicEnv:
    """An append-only logical environment: signature and declarations.

    Theorems remember the environment they were proved in; rules refuse to
    combine theorems from different environments. Declarations are only ever
    added, never removed or changed, so a theorem stays valid as the
    environment grows.
    """

    def __init__(self) -> None:
        self.sort_signatures: Dict[str, SortSignature] = {}
        self.sort_arities: Dict[str, int] = {}
        self.sorts: set[str] = set()
        self.datatypes: Dict[str, Datatype] = {}
        self.constructors: Dict[str, Datatype] = {}
        self.definitions: Dict[str, Definition] = {}
        self.axioms: Dict[str, Sequent] = {}
        self.induction_axioms: Dict[str, Tuple[str, Tuple[Constructor, ...]]] = {}
        self.primitives: set[str] = set()
        _bootstrap(self)

    def is_declared(self, symbol: str) -> bool:
        return symbol in self.sort_signatures

    def constructor_info(self, symbol: str) -> Optional[Tuple[Datatype, Constructor]]:
        dt = self.constructors.get(symbol)
        if dt is None:
            return None
        for ctor in dt.constructors:
            if ctor.symbol == symbol:
                return dt, ctor
        return None

    # -- declarations -----------------------------------------------------

    def declare_sort(self, name: str, arity: int = 0) -> None:
        """Declare an abstract (uninterpreted, non-empty) sort."""

        if name in self.sorts:
            raise KernelError(f"Sort {name!r} already declared.")
        self.sorts.add(name)
        self.sort_arities[name] = arity

    def declare_function(self, symbol: str, signature: SortSignature) -> None:
        """Declare an uninterpreted function symbol (no axioms)."""

        self._check_fresh_symbol(symbol)
        self._check_signature_sorts(signature, extra=())
        self.sort_signatures[symbol] = signature

    def declare_datatype(
        self,
        name: str,
        constructors: Sequence[Tuple[str, Sequence[TypeTerm]]],
        params: Sequence[TypeVar] = (),
    ) -> Datatype:
        """Declare a free datatype ``name(params)`` with the given constructors.

        Recursive arguments must have exactly the type ``name(params)``.
        At least one constructor must be non-recursive, so the type is
        inhabited.
        """

        if name in self.sorts:
            raise KernelError(f"Sort {name!r} already declared.")
        params = tuple(params)
        if len(set(params)) != len(params):
            raise KernelError("Datatype parameters must be distinct.")
        self_type = TypeConst(name, params)
        ctors: list[Constructor] = []
        seen: set[str] = set()
        for symbol, arg_types in constructors:
            if symbol in seen:
                raise KernelError(f"Duplicate constructor {symbol!r}.")
            seen.add(symbol)
            self._check_fresh_symbol(symbol)
            arg_types = tuple(arg_types)
            recursive: list[int] = []
            for index, arg_type in enumerate(arg_types):
                if _mentions_type(arg_type, name):
                    if arg_type != self_type:
                        raise KernelError(
                            f"Constructor {symbol!r} argument {index} uses {name} "
                            f"non-uniformly ({arg_type}); only {self_type} is allowed."
                        )
                    recursive.append(index)
                else:
                    self._check_type(arg_type, params, closed=True)
            ctors.append(Constructor(symbol, arg_types, tuple(recursive)))
        if not any(not c.recursive_positions for c in ctors):
            raise KernelError(
                f"Datatype {name!r} needs a non-recursive constructor to be inhabited."
            )
        dt = Datatype(name, params, tuple(ctors))
        self.sorts.add(name)
        self.sort_arities[name] = len(params)
        self.datatypes[name] = dt
        for ctor in ctors:
            self.sort_signatures[ctor.symbol] = SortSignature(ctor.arg_types, self_type)
            self.constructors[ctor.symbol] = dt
        return dt

    def define(
        self,
        symbol: str,
        signature: SortSignature,
        equations: Sequence[Tuple[Term, Term]],
    ) -> Tuple["Theorem", ...]:
        """Definitional principle: introduce ``symbol`` by pattern equations.

        Accepted only if the definition is a conservative extension:

        * every left-hand side is ``symbol(p1, ..., pn)`` where the ``pi`` are
          linear constructor patterns;
        * no two left-hand sides overlap;
        * right-hand side variables occur on the left; other symbols in the
          right-hand side are already declared;
        * if ``symbol`` is recursive, there is one argument position on which
          every recursive call's argument is a proper subterm of the pattern
          (structural recursion).

        Missing cases are allowed: the function is then unspecified there.
        Returns one theorem ``|- lhs = rhs`` per equation.
        """

        self._check_fresh_symbol(symbol)
        self._check_signature_sorts(signature, extra=())
        arity = len(signature.arg_sorts)
        eqns = tuple(Eqn(lhs, rhs) for lhs, rhs in equations)
        if not eqns:
            raise KernelError("A definition needs at least one equation.")
        for eqn in eqns:
            lhs = eqn.lhs
            if not (isinstance(lhs, Fun) and lhs.symbol == symbol):
                raise KernelError(f"Equation lhs {lhs} must be an application of {symbol}.")
            if len(lhs.args) != arity:
                raise KernelError(f"Equation lhs {lhs} has the wrong arity.")
            seen_vars: list[Var] = []
            for pattern in lhs.args:
                self._check_pattern(pattern, seen_vars)
            if len(set(seen_vars)) != len(seen_vars):
                raise KernelError(f"Equation lhs {lhs} is not linear.")
            if any(is_bound_name(v) for v in seen_vars):
                raise KernelError("Reserved variable name in definition.")
            extra = term_vars(eqn.rhs) - set(seen_vars)
            if extra:
                names = ", ".join(sorted(v.name for v in extra))
                raise KernelError(f"Right-hand side of {lhs} has unbound variables: {names}.")
            for sym in _symbols(eqn.rhs):
                if sym != symbol and not self.is_declared(sym):
                    raise KernelError(f"Undeclared symbol {sym!r} in definition of {symbol}.")
        for i, left in enumerate(eqns):
            for right in eqns[i + 1 :]:
                if _patterns_overlap(left.lhs, right.lhs):
                    raise KernelError(
                        f"Overlapping equations for {symbol}: {left.lhs} and {right.lhs}."
                    )
        position = self._recursion_position(symbol, arity, eqns)

        # Type variables of the signature are rigid while checking the
        # equations (replaced by skolem constants): ``f : Nat -> A`` must not
        # be definable as ``f(x) = x`` by instantiating ``A := Nat``.
        self.sort_signatures[symbol] = _skolemize(signature)
        try:
            for eqn in eqns:
                typing = _typecheck(self, Sequent(frozenset(), eqn))
                result = typing.resolve(typing.infer(self, eqn.lhs))
                if result != _skolemize(signature).result_sort:
                    raise KernelError(f"Equation {eqn} does not have the declared type.")
        except ValueError:
            del self.sort_signatures[symbol]
            raise
        self.sort_signatures[symbol] = signature
        self.definitions[symbol] = Definition(symbol, signature, eqns, position)
        return tuple(Theorem._make(self, Sequent(frozenset(), e), frozenset()) for e in eqns)

    def axiom(self, name: str, sequent: Sequent) -> "Theorem":
        """Assert ``sequent`` without proof. Dependent theorems record ``name``."""

        if name in self.axioms:
            raise KernelError(f"Axiom {name!r} already exists.")
        _typecheck(self, sequent)
        self.axioms[name] = sequent
        return Theorem._make(self, sequent, frozenset({name}))

    def axiom_induction(
        self, name: str, sort: str, cases: Sequence[Tuple[str, Sequence[int]]]
    ) -> None:
        """Assert a structural induction principle for an abstract sort.

        ``cases`` lists ``(symbol, recursive_positions)``: declared functions
        returning ``sort`` that are asserted to generate it. Any induction on
        ``sort`` then records ``name`` among its axioms.
        """

        if name in self.axioms:
            raise KernelError(f"Axiom {name!r} already exists.")
        if sort not in self.sorts or sort in self.datatypes:
            raise KernelError(f"{sort!r} is not a declared abstract sort.")
        if sort in self.induction_axioms:
            raise KernelError(f"Sort {sort!r} already has an induction axiom.")
        self_type = TypeConst(sort, ())
        if self.sort_arities.get(sort, 0) != 0:
            raise KernelError("Induction axioms are only supported for sorts of arity 0.")
        ctors: list[Constructor] = []
        for symbol, positions in cases:
            signature = self.sort_signatures.get(symbol)
            if signature is None:
                raise KernelError(f"Unknown symbol {symbol!r}.")
            if signature.result_sort != self_type:
                raise KernelError(f"{symbol!r} does not return {sort}.")
            positions = tuple(positions)
            for index, arg in enumerate(signature.arg_sorts):
                if (index in positions) != (arg == self_type):
                    raise KernelError(
                        f"{symbol!r}: recursive positions must be exactly the {sort} arguments."
                    )
            ctors.append(Constructor(symbol, tuple(signature.arg_sorts), positions))
        if not any(not c.recursive_positions for c in ctors):
            raise KernelError("An induction axiom needs a non-recursive case.")
        self.axioms[name] = Sequent(frozenset(), Eqn(TRUE, TRUE))
        self.induction_axioms[sort] = (name, tuple(ctors))

    def definition_theorems(self, symbol: str) -> Tuple["Theorem", ...]:
        """Re-issue the defining equations of ``symbol`` as theorems."""

        definition = self.definitions.get(symbol)
        if definition is None:
            raise KernelError(f"{symbol!r} is not a defined symbol.")
        return tuple(
            Theorem._make(self, Sequent(frozenset(), e), frozenset())
            for e in definition.equations
        )

    # -- helpers ----------------------------------------------------------

    def _check_fresh_symbol(self, symbol: str) -> None:
        if symbol in self.sort_signatures:
            raise KernelError(f"Symbol {symbol!r} is already declared.")

    def _check_type(
        self,
        type_term: TypeTerm,
        params: Tuple[TypeVar, ...],
        closed: bool = False,
    ) -> None:
        """Check a type is well formed. With ``closed``, every type variable
        must be one of ``params`` (constructor argument types: a variable not
        determined by the datatype's type would be existential, and
        injectivity would then equate values of different types)."""

        match type_term:
            case TypeVar():
                if closed and type_term not in params:
                    raise KernelError(
                        f"Type variable {type_term} is not a datatype parameter."
                    )
                return
            case TypeConst(name, args):
                if name not in self.sorts:
                    raise KernelError(f"Unknown sort {name!r}.")
                if self.sort_arities.get(name, 0) != len(args):
                    raise KernelError(f"Sort {name!r} applied to the wrong number of arguments.")
                for arg in args:
                    self._check_type(arg, params, closed)
                return
        raise KernelError(f"Bad type term {type_term!r}.")

    def _check_signature_sorts(
        self, signature: SortSignature, extra: Tuple[TypeVar, ...]
    ) -> None:
        for arg in signature.arg_sorts:
            self._check_type(arg, extra)
        self._check_type(signature.result_sort, extra)

    def _check_pattern(self, pattern: Term, seen: list[Var]) -> None:
        if isinstance(pattern, Var):
            seen.append(pattern)
            return
        assert isinstance(pattern, Fun)
        if pattern.symbol not in self.constructors:
            raise KernelError(
                f"Pattern {pattern} uses {pattern.symbol!r}, which is not a constructor."
            )
        for arg in pattern.args:
            self._check_pattern(arg, seen)

    def _recursion_position(
        self, symbol: str, arity: int, eqns: Tuple[Eqn, ...]
    ) -> Optional[int]:
        calls = [
            (eqn, call) for eqn in eqns for call in _calls_to(eqn.rhs, symbol)
        ]
        if not calls:
            return None
        for position in range(arity):
            ok = True
            for eqn, call in calls:
                assert isinstance(eqn.lhs, Fun)
                pattern = eqn.lhs.args[position]
                if not _is_proper_subterm(call.args[position], pattern):
                    ok = False
                    break
            if ok:
                return position
        raise KernelError(
            f"Definition of {symbol} is not structurally recursive: no argument "
            "position decreases (to a proper subterm of the pattern) in every "
            "recursive call."
        )


def _skolem_type(type_term: TypeTerm) -> TypeTerm:
    match type_term:
        case TypeVar(name):
            return TypeConst(f"?{name}")
        case TypeConst(name, args):
            return TypeConst(name, tuple(_skolem_type(a) for a in args))
    raise KernelError(f"Bad type term {type_term!r}.")


def _skolemize(signature: SortSignature) -> SortSignature:
    return SortSignature(
        tuple(_skolem_type(a) for a in signature.arg_sorts),
        _skolem_type(signature.result_sort),
    )


def _mentions_type(type_term: TypeTerm, name: str) -> bool:
    match type_term:
        case TypeConst(n, args):
            return n == name or any(_mentions_type(a, name) for a in args)
    return False


def _symbols(term: Term) -> set[str]:
    out: set[str] = set()
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Fun):
            out.add(current.symbol)
            stack.extend(current.args)
    return out


def _calls_to(term: Term, symbol: str) -> list[Fun]:
    out: list[Fun] = []
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Fun):
            if current.symbol == symbol:
                out.append(current)
            stack.extend(current.args)
    return out


def _is_proper_subterm(sub: Term, term: Term) -> bool:
    if isinstance(term, Fun):
        return any(arg == sub or _is_proper_subterm(sub, arg) for arg in term.args)
    return False


def _patterns_overlap(left: Term, right: Term) -> bool:
    """Linear patterns overlap iff they are structurally compatible."""

    if isinstance(left, Var) or isinstance(right, Var):
        return True
    assert isinstance(left, Fun) and isinstance(right, Fun)
    if left.symbol != right.symbol or len(left.args) != len(right.args):
        return False
    return all(_patterns_overlap(a, b) for a, b in zip(left.args, right.args))


# ---------------------------------------------------------------------------
# Typing
# ---------------------------------------------------------------------------


@dataclass
class _Typing:
    env: Dict[Var, TypeTerm] = field(default_factory=dict)
    subst: Dict[TypeVar, TypeTerm] = field(default_factory=dict)
    counter: list[int] = field(default_factory=lambda: [0])

    def infer(self, logic: LogicEnv, term: Term, local: Optional[Dict[Var, TypeTerm]] = None) -> TypeTerm:
        env = self.env if local is None else local
        return _infer_type_inner(term, logic, env, self.subst, self.counter)

    def resolve(self, type_term: TypeTerm) -> TypeTerm:
        return _apply_type_subst(type_term, self.subst)


def _typecheck_eqn(logic: LogicEnv, typing: _Typing, eqn: Eqn, local: Optional[Dict[Var, TypeTerm]] = None) -> None:
    left = typing.infer(logic, eqn.lhs, local)
    right = typing.infer(logic, eqn.rhs, local)
    _unify_types(left, right, typing.subst, f"equation {eqn}")


def _typecheck(logic: LogicEnv, sequent: Sequent, typing: Optional[_Typing] = None) -> _Typing:
    """Check that a sequent is well typed; free variables share one typing.

    Raises ``ValueError`` on ill-typed input. Also rejects free variables that
    use the reserved bound-variable prefix.
    """

    typing = typing or _Typing()
    for var in sequent.free_vars():
        if is_bound_name(var):
            raise KernelError(f"Free variable {var.name!r} uses the reserved prefix.")
    _typecheck_eqn(logic, typing, sequent.concl)
    for hyp in sorted(sequent.hyps, key=str):
        if hyp.is_plain:
            _typecheck_eqn(logic, typing, hyp.concl)
            continue
        # Bound variables get their own typing per hypothesis.
        local = {v: t for v, t in typing.env.items() if v not in hyp.bound}
        for eqn in hyp.equations():
            _typecheck_eqn(logic, typing, eqn, local)
        for var, type_term in local.items():
            if var not in hyp.bound and var not in typing.env:
                typing.env[var] = type_term
    return typing


def _check_subst_types(
    logic: LogicEnv,
    source: Sequent,
    subst: Mapping[Var, Term],
    bound_types: Optional[Dict[Var, TypeTerm]] = None,
) -> None:
    """Each substituted term must have the type its variable has in ``source``."""

    typing = _typecheck(logic, source)
    image_typing = _Typing(subst=typing.subst, counter=typing.counter)
    for var, term in subst.items():
        var_type: Optional[TypeTerm]
        if bound_types is not None and var in bound_types:
            var_type = bound_types[var]
        else:
            var_type = typing.env.get(var)
        if var_type is None:
            continue
        term_type = image_typing.infer(logic, term)
        _unify_types(var_type, term_type, typing.subst, f"substitution {var.name} := {term}")


# ---------------------------------------------------------------------------
# Theorems
# ---------------------------------------------------------------------------

_TOKEN = object()


class Theorem:
    """A proved sequent. Only constructible by the kernel's rules."""

    __slots__ = ("env", "sequent", "axioms")
    env: LogicEnv
    sequent: Sequent
    axioms: FrozenSet[str]

    def __init__(self, token: object, env: LogicEnv, sequent: Sequent, axioms: FrozenSet[str]):
        if token is not _TOKEN:
            raise KernelError("Theorems can only be created by kernel rules.")
        object.__setattr__(self, "env", env)
        object.__setattr__(self, "sequent", sequent)
        object.__setattr__(self, "axioms", axioms)

    def __setattr__(self, name: str, value: object) -> None:
        raise AttributeError("Theorem is immutable.")

    @classmethod
    def _make(cls, env: LogicEnv, sequent: Sequent, axioms: FrozenSet[str]) -> Theorem:
        return cls(_TOKEN, env, sequent, axioms)

    @property
    def hyps(self) -> FrozenSet[Hyp]:
        return self.sequent.hyps

    @property
    def concl(self) -> Eqn:
        return self.sequent.concl

    @property
    def lhs(self) -> Term:
        return self.sequent.concl.lhs

    @property
    def rhs(self) -> Term:
        return self.sequent.concl.rhs

    def __str__(self) -> str:
        return str(self.sequent)

    def __repr__(self) -> str:
        tail = f", axioms={sorted(self.axioms)}" if self.axioms else ""
        return f"Theorem({self.sequent}{tail})"

    def _repr_html_(self) -> str:
        """Notebook display (presentation only; not part of the kernel's rules)."""

        from ..display import theorem_html

        return theorem_html(self)


def _same_env(*theorems: Theorem) -> LogicEnv:
    env = theorems[0].env
    for thm in theorems[1:]:
        if thm.env is not env:
            raise KernelError("Cannot combine theorems from different environments.")
    return env


def _axioms(*theorems: Theorem) -> FrozenSet[str]:
    out: FrozenSet[str] = frozenset()
    for thm in theorems:
        out = out | thm.axioms
    return out


def _hyps(*theorems: Theorem) -> FrozenSet[Hyp]:
    out: FrozenSet[Hyp] = frozenset()
    for thm in theorems:
        out = out | thm.hyps
    return out


# ---------------------------------------------------------------------------
# Equality rules
# ---------------------------------------------------------------------------


def refl(env: LogicEnv, term: Term) -> Theorem:
    """``|- t = t``"""

    seq = Sequent(frozenset(), Eqn(term, term))
    _typecheck(env, seq)
    return Theorem._make(env, seq, frozenset())


def sym(thm: Theorem) -> Theorem:
    """``G |- a = b``  ==>  ``G |- b = a``"""

    return Theorem._make(thm.env, Sequent(thm.hyps, Eqn(thm.rhs, thm.lhs)), thm.axioms)


def trans(first: Theorem, second: Theorem) -> Theorem:
    """``G |- a = b``, ``D |- b = c``  ==>  ``G, D |- a = c``"""

    env = _same_env(first, second)
    if first.rhs != second.lhs:
        raise KernelError(f"trans: {first.rhs} and {second.lhs} differ.")
    seq = Sequent(_hyps(first, second), Eqn(first.lhs, second.rhs))
    _typecheck(env, seq)
    return Theorem._make(env, seq, _axioms(first, second))


def cong(env: LogicEnv, symbol: str, args: Sequence[Theorem]) -> Theorem:
    """``Gi |- ai = bi``  ==>  ``G1..Gn |- f(a1..an) = f(b1..bn)``"""

    if args:
        _same_env(*args)
        if args[0].env is not env:
            raise KernelError("cong: environment mismatch.")
    left = Fun(symbol, tuple(a.lhs for a in args))
    right = Fun(symbol, tuple(a.rhs for a in args))
    seq = Sequent(_hyps(*args), Eqn(left, right))
    _typecheck(env, seq)
    return Theorem._make(env, seq, _axioms(*args))


def inst(thm: Theorem, subst: Mapping[Var, Term]) -> Theorem:
    """Instantiate free variables: ``G |- e``  ==>  ``G s |- e s``"""

    subst = {v: t for v, t in subst.items() if v != t}
    if not subst:
        return thm
    for var, term in subst.items():
        if is_bound_name(var):
            raise KernelError("inst: cannot substitute a bound variable.")
        if any(is_bound_name(v) for v in term_vars(term)):
            raise KernelError("inst: substituted terms may not mention bound variables.")
    _check_subst_types(thm.env, thm.sequent, subst)
    seq = thm.sequent.subst(subst)
    _typecheck(thm.env, seq)
    return Theorem._make(thm.env, seq, thm.axioms)


# ---------------------------------------------------------------------------
# Hypothesis rules
# ---------------------------------------------------------------------------


def assume(env: LogicEnv, hyp: Hyp | Eqn) -> Theorem:
    """``e |- e`` for a plain hypothesis."""

    if isinstance(hyp, Eqn):
        hyp = Hyp.plain(hyp)
    if not hyp.is_plain:
        raise KernelError("assume: use use_hyp for schematic hypotheses.")
    seq = Sequent(frozenset({hyp}), hyp.concl)
    _typecheck(env, seq)
    return Theorem._make(env, seq, frozenset())


def use_hyp(
    env: LogicEnv,
    hyp: Hyp,
    subst: Mapping[Var, Term],
    premises: Sequence[Theorem] = (),
) -> Theorem:
    """Use a schematic hypothesis at an instance.

    ``hyp = forall vs. p1..pn -> c``, a substitution ``s`` for ``vs`` and
    theorems ``Gi |- pi s`` give ``hyp, G1..Gn |- c s``.
    """

    if set(subst) != set(hyp.bound):
        raise KernelError("use_hyp: the substitution must cover exactly the bound variables.")
    for term in subst.values():
        if any(is_bound_name(v) for v in term_vars(term)):
            raise KernelError("use_hyp: instance terms may not mention bound variables.")
    inst_premises, inst_concl = hyp.instantiate(subst)
    if len(premises) != len(inst_premises):
        raise KernelError("use_hyp: wrong number of premise proofs.")
    if premises:
        _same_env(*premises)
        if premises[0].env is not env:
            raise KernelError("use_hyp: environment mismatch.")
    for proof, expected in zip(premises, inst_premises):
        if proof.concl != expected:
            raise KernelError(f"use_hyp: premise proof shows {proof.concl}, need {expected}.")
    # Type the hypothesis (free and bound variables together), then check
    # each instance term against its bound variable's type. Instance terms
    # share one environment with the hypothesis' free variables.
    typing = _Typing()
    local: Dict[Var, TypeTerm] = {}
    for eqn in hyp.equations():
        _typecheck_eqn(env, typing, eqn, local)
    image_env = {v: t for v, t in local.items() if v not in hyp.bound}
    for var, term in subst.items():
        if var not in local:
            continue
        image_type = typing.infer(env, term, image_env)
        _unify_types(local[var], image_type, typing.subst, f"instance {var.name} := {term}")
    seq = Sequent(frozenset({hyp}) | _hyps(*premises), inst_concl)
    _typecheck(env, seq)
    return Theorem._make(env, seq, _axioms(*premises))


def weaken(thm: Theorem, hyp: Hyp | Eqn) -> Theorem:
    """``G |- e``  ==>  ``G, h |- e``"""

    if isinstance(hyp, Eqn):
        hyp = Hyp.plain(hyp)
    seq = Sequent(thm.hyps | {hyp}, thm.concl)
    _typecheck(thm.env, seq)
    return Theorem._make(thm.env, seq, thm.axioms)


def cut(thm: Theorem, hyp: Hyp | Eqn, proof: Theorem, binding: Sequence[Var] = ()) -> Theorem:
    """Discharge hypothesis ``hyp`` of ``thm`` using ``proof``.

    For ``hyp = forall vs. p1..pn -> c``, ``binding`` names the free
    variables of ``proof`` that play the role of ``vs`` (in order). ``proof``
    must show ``D, p1'..pn' |- c'`` (primes: bound variables replaced by
    ``binding``), where the binding variables do not occur free in ``D``
    (eigenvariable condition). Result: ``(G - hyp), D |- e``.
    """

    env = _same_env(thm, proof)
    if isinstance(hyp, Eqn):
        hyp = Hyp.plain(hyp)
    if hyp not in thm.hyps:
        raise KernelError(f"cut: {hyp} is not a hypothesis of the theorem.")
    binding = tuple(binding)
    if len(binding) != len(hyp.bound) or len(set(binding)) != len(binding):
        raise KernelError("cut: binding must list one distinct variable per bound variable.")
    for var, bound in zip(binding, hyp.bound):
        if is_bound_name(var):
            raise KernelError("cut: binding variables must be ordinary variables.")
        if var.sort != bound.sort:
            raise KernelError(f"cut: binding {var.name} has sort {var.sort}, expected {bound.sort}.")
    renaming: Dict[Var, Term] = dict(zip(hyp.bound, binding))
    premises, concl = hyp.instantiate(renaming)
    if proof.concl != concl:
        raise KernelError(f"cut: proof shows {proof.concl}, need {concl}.")
    discharged = {Hyp.plain(p) for p in premises}
    remaining = frozenset(h for h in proof.hyps if h not in discharged)
    binding_set = set(binding)
    for other in remaining:
        if other.free_vars() & binding_set:
            raise KernelError(
                f"cut: binding variable occurs free in remaining hypothesis {other}."
            )
    # The bound variables' instance must agree with the hypothesis' typing.
    if binding:
        _typecheck(env, Sequent(frozenset({hyp, Hyp.plain(concl)}), concl))
    seq = Sequent((thm.hyps - {hyp}) | remaining, thm.concl)
    _typecheck(env, seq)
    return Theorem._make(env, seq, _axioms(thm, proof))


# ---------------------------------------------------------------------------
# Booleans and eq
# ---------------------------------------------------------------------------


def bool_cases(cond: Term, if_true: Theorem, if_false: Theorem) -> Theorem:
    """``G, b = true |- e`` and ``D, b = false |- e``  ==>  ``G, D |- e``"""

    env = _same_env(if_true, if_false)
    if if_true.concl != if_false.concl:
        raise KernelError("bool_cases: the two cases prove different conclusions.")
    hyp_t = Hyp.plain(Eqn(cond, TRUE))
    hyp_f = Hyp.plain(Eqn(cond, FALSE))
    _typecheck(env, Sequent(frozenset(), Eqn(cond, TRUE)))
    seq = Sequent((if_true.hyps - {hyp_t}) | (if_false.hyps - {hyp_f}), if_true.concl)
    _typecheck(env, seq)
    return Theorem._make(env, seq, _axioms(if_true, if_false))


def eq_true(thm: Theorem) -> Theorem:
    """``G |- a = b``  ==>  ``G |- eq(a, b) = true``"""

    seq = Sequent(thm.hyps, Eqn(Fun("eq", (thm.lhs, thm.rhs)), TRUE))
    _typecheck(thm.env, seq)
    return Theorem._make(thm.env, seq, thm.axioms)


def eq_elim(thm: Theorem) -> Theorem:
    """``G |- eq(a, b) = true``  ==>  ``G |- a = b``"""

    concl = thm.concl
    if not (
        isinstance(concl.lhs, Fun)
        and concl.lhs.symbol == "eq"
        and len(concl.lhs.args) == 2
        and concl.rhs == TRUE
    ):
        raise KernelError("eq_elim: conclusion must be eq(a, b) = true.")
    left, right = concl.lhs.args
    return Theorem._make(thm.env, Sequent(thm.hyps, Eqn(left, right)), thm.axioms)


def eq_false(thm: Theorem, left: Term, right: Term) -> Theorem:
    """``G, a = b |- true = false``  ==>  ``G |- eq(a, b) = false``"""

    if thm.concl != Eqn(TRUE, FALSE):
        raise KernelError("eq_false: premise must conclude true = false.")
    hyp = Hyp.plain(Eqn(left, right))
    seq = Sequent(thm.hyps - {hyp}, Eqn(Fun("eq", (left, right)), FALSE))
    _typecheck(thm.env, seq)
    return Theorem._make(thm.env, seq, thm.axioms)


# ---------------------------------------------------------------------------
# Datatypes
# ---------------------------------------------------------------------------


def explode(thm: Theorem, target: Eqn) -> Theorem:
    """``G |- C(..) = D(..)`` with distinct constructors  ==>  ``G |- target``"""

    left, right = thm.lhs, thm.rhs
    if not (isinstance(left, Fun) and isinstance(right, Fun)):
        raise KernelError("explode: both sides must be constructor applications.")
    left_dt = thm.env.constructors.get(left.symbol)
    right_dt = thm.env.constructors.get(right.symbol)
    if left_dt is None or right_dt is None or left_dt is not right_dt:
        raise KernelError("explode: sides must be constructors of the same datatype.")
    if left.symbol == right.symbol:
        raise KernelError("explode: constructors must be distinct.")
    seq = Sequent(thm.hyps, target)
    _typecheck(thm.env, seq)
    return Theorem._make(thm.env, seq, thm.axioms)


def injective(thm: Theorem, index: int) -> Theorem:
    """``G |- C(a1..an) = C(b1..bn)``  ==>  ``G |- ai = bi``"""

    left, right = thm.lhs, thm.rhs
    if not (
        isinstance(left, Fun)
        and isinstance(right, Fun)
        and left.symbol == right.symbol
        and left.symbol in thm.env.constructors
    ):
        raise KernelError("injective: both sides must apply the same constructor.")
    if not 0 <= index < len(left.args):
        raise KernelError("injective: argument index out of range.")
    seq = Sequent(thm.hyps, Eqn(left.args[index], right.args[index]))
    _typecheck(thm.env, seq)
    return Theorem._make(thm.env, seq, thm.axioms)


@dataclass(frozen=True)
class InductionPlan:
    """The obligations of an induction, computed by :func:`induction_obligations`."""

    target: Sequent
    var: Var
    arbitrary: Tuple[Var, ...]
    datatype: str
    obligations: Tuple[Sequent, ...]
    constructor_terms: Tuple[Term, ...]
    axioms: FrozenSet[str] = frozenset()


def induction_obligations(
    env: LogicEnv,
    target: Sequent,
    var: Var,
    arbitrary: Sequence[Var] = (),
) -> InductionPlan:
    """Compute the case obligations for structural induction on ``var``.

    Hypotheses mentioning ``var`` or an ``arbitrary`` variable (``H_x``) are
    part of the induction motive; the others (``G0``) are fixed context, and
    may not mention ``arbitrary`` variables. The motive is
    ``P(x) = forall arbitrary. H_x -> concl``. For each constructor
    ``C(a1..an)`` the obligation is
    ``G0, H_x[x := C(a)], IH_r ... |- concl[x := C(a)]`` with one schematic
    ``IH_r = forall arbitrary. H_x[x := a_r] -> concl[x := a_r]`` per
    recursive argument ``a_r``.
    """

    if is_bound_name(var):
        raise KernelError("induct: cannot induct on a bound variable.")
    arbitrary = tuple(arbitrary)
    if var in arbitrary:
        raise KernelError("induct: the induction variable cannot also be arbitrary.")
    typing = _typecheck(env, target)
    free = target.free_vars()
    if var not in free:
        raise KernelError(f"induct: {var.name} does not occur in the goal.")
    for other in arbitrary:
        if other not in free:
            raise KernelError(f"induct: arbitrary variable {other.name} does not occur.")
    var_type = typing.resolve(typing.env[var])
    plan_axioms: FrozenSet[str] = frozenset()
    if isinstance(var_type, TypeConst) and var_type.name in env.datatypes:
        dt = env.datatypes[var_type.name]
    elif isinstance(var_type, TypeConst) and var_type.name in env.induction_axioms:
        axiom_name, axiom_ctors = env.induction_axioms[var_type.name]
        dt = Datatype(var_type.name, (), axiom_ctors)
        plan_axioms = frozenset({axiom_name})
    else:
        raise KernelError(
            f"induct: {var.name} has type {var_type}, which has no induction principle."
        )

    motive_vars = {var, *arbitrary}
    h_x = [h for h in target.hyps if h.free_vars() & motive_vars]
    g0 = [h for h in target.hyps if not (h.free_vars() & motive_vars)]
    for h in h_x:
        if not h.is_plain:
            raise KernelError(
                f"induct: schematic hypothesis {h} mentions the induction variables."
            )
    h_x_eqns = [h.concl for h in h_x]

    used = {v.name for v in free}
    for h in target.hyps:
        used |= {v.name for e in h.equations() for v in e.vars()}

    def fresh(base: str, sort: Optional[str]) -> Var:
        n = 0
        while f"{base}{n}" in used:
            n += 1
        name = f"{base}{n}"
        used.add(name)
        return Var(name, sort)

    obligations: list[Sequent] = []
    ctor_terms: list[Term] = []
    for ctor in dt.constructors:
        args: list[Var] = []
        for index in range(len(ctor.arg_types)):
            sort = dt.name if index in ctor.recursive_positions else None
            args.append(fresh(f"{var.name}_{ctor.symbol}_", sort))
        ctor_term = Fun(ctor.symbol, tuple(args))
        step = {var: ctor_term}
        hyps: set[Hyp] = set(g0)
        hyps |= {Hyp.plain(e.subst(step)) for e in h_x_eqns}
        for position in ctor.recursive_positions:
            rec = {var: args[position]}
            hyps.add(
                Hyp.make(
                    target.concl.subst(rec),
                    [e.subst(rec) for e in h_x_eqns],
                    bound=arbitrary,
                )
            )
        obligation = Sequent(frozenset(hyps), target.concl.subst(step))
        _typecheck(env, obligation)
        obligations.append(obligation)
        ctor_terms.append(ctor_term)
    return InductionPlan(
        target, var, arbitrary, dt.name, tuple(obligations), tuple(ctor_terms), plan_axioms
    )


def induct(plan: InductionPlan, env: LogicEnv, cases: Sequence[Theorem]) -> Theorem:
    """Conclude ``plan.target`` from proofs of each obligation.

    The plan is recomputed from scratch, so a forged plan cannot be used.
    Each case theorem must prove its obligation's conclusion from a subset of
    its hypotheses.
    """

    fresh_plan = induction_obligations(env, plan.target, plan.var, plan.arbitrary)
    if len(cases) != len(fresh_plan.obligations):
        raise KernelError("induct: wrong number of cases.")
    if cases:
        _same_env(*cases)
        if cases[0].env is not env:
            raise KernelError("induct: environment mismatch.")
    for index, (case, obligation) in enumerate(zip(cases, fresh_plan.obligations)):
        if case.concl != obligation.concl:
            raise KernelError(
                f"induct: case {index} proves {case.concl}, need {obligation.concl}."
            )
        extra = case.hyps - obligation.hyps
        if extra:
            raise KernelError(
                f"induct: case {index} uses hypotheses not available: "
                + ", ".join(str(h) for h in extra)
            )
    return Theorem._make(env, plan.target, _axioms(*cases) | fresh_plan.axioms)


# ---------------------------------------------------------------------------
# AC equality
# ---------------------------------------------------------------------------


def _check_assoc(thm: Theorem) -> str:
    concl = thm.concl
    if thm.hyps:
        raise KernelError("ac: associativity theorem must have no hypotheses.")
    match concl.lhs, concl.rhs:
        case Fun(op, (Fun(op2, (Var() as x, Var() as y)), Var() as z)), Fun(
            op3, (Var() as x2, Fun(op4, (Var() as y2, Var() as z2)))
        ):
            if (
                op == op2 == op3 == op4
                and (x, y, z) == (x2, y2, z2)
                and len({x, y, z}) == 3
            ):
                return op
    raise KernelError("ac: expected |- op(op(x, y), z) = op(x, op(y, z)).")


def _check_comm(thm: Theorem, op: str) -> None:
    concl = thm.concl
    if thm.hyps:
        raise KernelError("ac: commutativity theorem must have no hypotheses.")
    match concl.lhs, concl.rhs:
        case Fun(o1, (Var() as x, Var() as y)), Fun(o2, (Var() as y2, Var() as x2)):
            if o1 == o2 == op and x == x2 and y == y2 and x != y:
                return
    raise KernelError(f"ac: expected |- {op}(x, y) = {op}(y, x).")


def _ac_key(term: Term) -> tuple[object, ...]:
    if isinstance(term, Var):
        return (1, term.name, term.sort or "")
    assert isinstance(term, Fun)
    return (0, term.symbol, tuple(_ac_key(a) for a in term.args))


def _ac_canon(term: Term, op: str, comm: bool) -> Term:
    if isinstance(term, Var):
        return term
    assert isinstance(term, Fun)
    args = tuple(_ac_canon(a, op, comm) for a in term.args)
    if term.symbol != op or len(args) != 2:
        return Fun(term.symbol, args)
    flat: list[Term] = []

    def collect(t: Term) -> None:
        if isinstance(t, Fun) and t.symbol == op and len(t.args) == 2:
            collect(t.args[0])
            collect(t.args[1])
        else:
            flat.append(t)

    collect(Fun(op, args))
    if comm:
        flat.sort(key=_ac_key)
    out = flat[-1]
    for item in reversed(flat[:-1]):
        out = Fun(op, (item, out))
    return out


def ac_eq(assoc: Theorem, comm: Optional[Theorem], left: Term, right: Term) -> Theorem:
    """``|- left = right`` when they are equal modulo A (and C) of ``op``.

    ``assoc`` must be ``|- op(op(x,y),z) = op(x,op(y,z))``; ``comm``, if
    given, ``|- op(x,y) = op(y,x)``. Every such equality is derivable from
    instances of these theorems, so the result inherits their axioms.
    """

    env = assoc.env
    op = _check_assoc(assoc)
    if comm is not None:
        _same_env(assoc, comm)
        _check_comm(comm, op)
    if _ac_canon(left, op, comm is not None) != _ac_canon(right, op, comm is not None):
        raise KernelError(f"ac_eq: {left} and {right} are not AC-equal for {op}.")
    seq = Sequent(frozenset(), Eqn(left, right))
    _typecheck(env, seq)
    axioms = assoc.axioms | (comm.axioms if comm is not None else frozenset())
    return Theorem._make(env, seq, axioms)


# ---------------------------------------------------------------------------
# Bootstrap: Bool and the builtin connectives
# ---------------------------------------------------------------------------


def _bootstrap(env: LogicEnv) -> None:
    a = TypeVar("A")
    bool_t = TypeConst("Bool")
    env.declare_datatype("Bool", [("true", ()), ("false", ())])
    # eq is primitive; its meaning is given by eq_true / eq_elim / eq_false.
    env.sort_signatures["eq"] = SortSignature((a, a), bool_t)
    env.primitives.add("eq")
    x = Var("x")
    y = Var("y")
    b = Var("b", "Bool")
    env.define("not", SortSignature((bool_t,), bool_t), [
        (Fun("not", (TRUE,)), FALSE),
        (Fun("not", (FALSE,)), TRUE),
    ])
    env.define("and", SortSignature((bool_t, bool_t), bool_t), [
        (Fun("and", (TRUE, b)), b),
        (Fun("and", (FALSE, b)), FALSE),
    ])
    env.define("or", SortSignature((bool_t, bool_t), bool_t), [
        (Fun("or", (TRUE, b)), TRUE),
        (Fun("or", (FALSE, b)), b),
    ])
    env.define("if", SortSignature((bool_t, a, a), a), [
        (Fun("if", (TRUE, x, y)), x),
        (Fun("if", (FALSE, x, y)), y),
    ])
    env.define("neq", SortSignature((a, a), bool_t), [
        (Fun("neq", (x, y)), Fun("not", (Fun("eq", (x, y)),))),
    ])
