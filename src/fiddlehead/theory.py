from __future__ import annotations

"""Theory packaging and theorem-environment management.

The theory layer lets callers bundle signatures, rules, lemmas, induction
schemes, and rewrite settings into installable modules with compatibility
checks, scoped activation, and rule synchronization.
"""

import importlib
from dataclasses import dataclass, field, replace
from enum import Enum, auto
from fnmatch import fnmatch
from types import ModuleType
from typing import TYPE_CHECKING, Any, Callable, Dict, Optional, Sequence, Tuple

from .syntax import TypeTerm

from .certify import TheoremProof
from .logic import kernel as K
from .logic.formula import Eqn, Sequent
from .notation import (
    Coercion,
    NotationDecl,
    ProgramVariables,
    infix as notation_infix,
    mixfix,
    prefix as notation_prefix,
)
from .rewrite import (
    Engine,
    EngineConfig,
    InductionScheme,
    Rule,
    SortSignature,
    TypeConst,
    TypeVar,
    InductionConstructor,
    _decreases,
    check_rule_decreasing,
    get_induction_scheme,
    int_induction_scheme,
    list_induction_scheme,
    make_engine,
    map_induction_scheme,
    nat_induction_scheme,
    register_induction_scheme,
    register_sort_signature,
    term_vars,
    tree_induction_scheme,
)
from .proof import (
    Clause,
    goal_equality,
    prove,
    rule_from_theorem,
)
from .rule_classes import (
    RuleClass,
    RuleClassInput,
    RuleClassSpec,
    has_rule_class,
    normalize_rule_classes,
    rewrite_rule_class,
)
from .syntax import (
    Const,
    Fun,
    S,
    Term,
    V,
    Var,
    add,
    append,
    cons,
    eq,
    false,
    fn,
    if_,
    length,
    mul,
    nil,
    true,
    zero,
)
from .validation import _validate_clause_sorts, _validate_rule_sorts

if TYPE_CHECKING:
    from .recursion import RecursionScheme
    from .relation import Relation


class RuleSource(Enum):
    """Provenance tracking for named rules."""

    THEORY = auto()
    DEFINITION = auto()
    LEMMA = auto()


@dataclass(frozen=True)
class Lemma:
    """A named kernel theorem."""

    name: str
    theorem: K.Theorem

    @property
    def statement(self) -> Eqn:
        return self.theorem.concl


@dataclass(frozen=True)
class NamedRuleInfo:
    """Stored metadata for a named theorem-environment rule."""

    rule: Rule
    source: RuleSource
    rule_classes: Tuple[RuleClassSpec, ...] = ()


@dataclass(frozen=True)
class DatatypeDecl:
    """A free datatype ``name(params) = C1(..) | C2(..) | ...``."""

    name: str
    constructors: Tuple[Tuple[str, Tuple[TypeTerm, ...]], ...]
    params: Tuple[TypeVar, ...] = ()


@dataclass(frozen=True)
class DefinitionDecl:
    """A function defined by pattern-matching equations ``(lhs, rhs, name)``.

    It must pass the kernel's definitional principle (structural recursion
    over constructor patterns), unless ``axiomatic`` is set, in which case
    each equation becomes a tracked axiom.
    """

    symbol: str
    signature: SortSignature
    equations: Tuple[Tuple[Term, Term, str], ...]
    axiomatic: bool = False


@dataclass(frozen=True)
class LemmaDecl:
    """A lemma proved (by the waterfall) when the theory is installed.

    ``rewrite`` registers it as a rewrite rule oriented by the term order.
    ``proof``, a tactic (see :mod:`fiddlehead.tactics`), proves it in a
    proof session instead, for lemmas the waterfall doesn't find.
    """

    name: str
    clause: Clause
    var: Optional[Var] = None
    rewrite: bool = True
    depth: int = 12
    induction_depth: int = 1
    proof: Optional[Callable[[Any], None]] = None


@dataclass(frozen=True)
class Theory:
    """An installable package of declarations, rules, lemmas, and settings.

    * ``datatypes`` and ``definitions`` are kernel declarations; their
      equations become rewrite rules backed by theorems.
    * ``sort_signatures`` declares uninterpreted function symbols.
    * ``rules`` are asserted: each becomes a tracked axiom (named
      ``theory.<name>.<rule-name>``) unless it can be derived from the
      definitions.
    * ``lemmas`` are proved at install time.
    * ``assoc``/``comm`` enable AC normalization; it is justified by a proved
      lemma of the right shape if there is one, otherwise by an axiom.
    * ``induction_axioms`` assert induction principles for abstract sorts:
      ``(axiom-name, sort, ((symbol, recursive_positions), ...))``.
    * ``notations`` are written forms for terms (see
      :mod:`fiddlehead.notation`); they affect only parsing and printing.
    * ``relations`` describe relations declared by inference rules (see
      :mod:`fiddlehead.relation`); their datatypes and checkers are among
      ``datatypes`` and ``definitions``.
    """

    name: str
    version: str = "0.0.1"
    depends_on: Tuple[str, ...] = ()
    sort_arities: Dict[str, int] = field(default_factory=dict)
    sort_signatures: Dict[str, SortSignature] = field(default_factory=dict)
    datatypes: Tuple[DatatypeDecl, ...] = ()
    definitions: Tuple[DefinitionDecl, ...] = ()
    rules: Tuple[Rule, ...] = ()
    lemmas: Tuple[LemmaDecl, ...] = ()
    schemes: Tuple[InductionScheme, ...] = ()
    induction_axioms: Tuple[Tuple[str, str, Tuple[Tuple[str, Tuple[int, ...]], ...]], ...] = ()
    precedence: Dict[str, int] = field(default_factory=dict)
    assoc: Tuple[str, ...] = ()
    comm: Tuple[str, ...] = ()
    default_scopes: Tuple[str, ...] = ()
    notations: Tuple[NotationDecl, ...] = ()
    relations: Tuple["Relation", ...] = ()

    def __post_init__(self) -> None:
        for attr in (
            "depends_on",
            "datatypes",
            "definitions",
            "rules",
            "lemmas",
            "schemes",
            "induction_axioms",
            "assoc",
            "comm",
            "default_scopes",
            "notations",
            "relations",
        ):
            object.__setattr__(self, attr, tuple(getattr(self, attr)))
        for attr in ("sort_arities", "sort_signatures", "precedence"):
            object.__setattr__(self, attr, dict(getattr(self, attr)))
        named = [rule.name for rule in self.rules if rule.name]
        named += [n for d in self.definitions for _, _, n in d.equations]
        named += [lemma.name for lemma in self.lemmas]
        duplicates = sorted({n for n in named if named.count(n) > 1})
        if duplicates:
            raise ValueError(
                f"Duplicate rule names in theory {self.name}: {', '.join(duplicates)}"
            )

    def all_signatures(self) -> Dict[str, SortSignature]:
        """Signatures of every symbol the theory introduces."""

        out = dict(self.sort_signatures)
        for dt in self.datatypes:
            self_type = TypeConst(dt.name, dt.params)
            for symbol, args in dt.constructors:
                out[symbol] = SortSignature(tuple(args), self_type)
        for definition in self.definitions:
            out[definition.symbol] = definition.signature
        return out


_NAT = TypeConst("Nat")
_BOOL = TypeConst("Bool")


def nat_theory(name: str = "core.nat", version: str = "1.0.0") -> Theory:
    """Natural-number arithmetic: ``add`` and ``mul`` by structural recursion.

    ``Nat`` itself (``0``, ``S``) is built into every engine. Installing
    proves the right-identity/successor lemmas and associativity and
    commutativity of ``add`` (which justify AC normalization).
    """

    x = V("nat_x", "Nat")
    y = V("nat_y", "Nat")
    z = V("nat_z", "Nat")
    nat2 = SortSignature((_NAT, _NAT), _NAT)

    return Theory(
        name=name,
        version=version,
        definitions=(
            DefinitionDecl(
                "add",
                nat2,
                (
                    (add(zero, y), y, "add-zero-left"),
                    (add(S(x), y), S(add(x, y)), "add-succ-left"),
                ),
            ),
            DefinitionDecl(
                "mul",
                nat2,
                (
                    (mul(zero, y), zero, "mul-zero"),
                    (mul(S(x), y), add(y, mul(x, y)), "mul-succ"),
                ),
            ),
        ),
        lemmas=(
            LemmaDecl("add-zero-right", Clause((), eq(add(x, zero), x)), x),
            LemmaDecl("add-succ-right", Clause((), eq(add(x, S(y)), S(add(x, y)))), x),
            LemmaDecl(
                "add-assoc",
                Clause((), eq(add(add(x, y), z), add(x, add(y, z)))),
                x,
                rewrite=False,
            ),
            LemmaDecl("add-comm", Clause((), eq(add(x, y), add(y, x))), x, rewrite=False),
        ),
        schemes=(nat_induction_scheme(zero),),
        precedence={"mul": 4, "add": 3},
        assoc=("add",),
        comm=("add",),
        notations=(notation_infix("+", "add", 65), notation_infix("*", "mul", 70)),
    )


def int_theory(name: str = "core.int", version: str = "1.0.0") -> Theory:
    """Return an integer ring-style theory in a dedicated Int namespace.

    Operations: z0, z1, zint, zadd, zmul, zneg, zsucc, zpred, zsub,
    znonneg, zleq, zlt.

    Integers are the quotient ``zint(a, b) = a - b``, which is not a free
    datatype, so this theory is **axiomatic**: ``Int`` is an abstract sort,
    every rule is an axiom ``theory.core.int.<rule>``, induction over
    ``z0``/``zsucc``/``zpred`` is the axiom ``theory.core.int.induction``,
    and AC normalization of ``zadd``/``zmul`` uses assoc/comm axioms.
    Theorems about integers list these in ``theorem.axioms``.
    """

    x = V("int_x", "Int")
    y = V("int_y", "Int")
    a = V("int_a", "Nat")
    b = V("int_b", "Nat")
    c = V("int_c", "Nat")
    d = V("int_d", "Nat")
    one = S(zero)
    z0 = Const("z0")
    z1 = Const("z1")
    zint = fn("zint")
    zadd = fn("zadd")
    zmul = fn("zmul")
    zneg = fn("zneg")
    zsucc = fn("zsucc")
    zpred = fn("zpred")
    zsub = fn("zsub")
    znonneg = fn("znonneg")
    zleq = fn("zleq")
    zlt = fn("zlt")

    return Theory(
        name=name,
        version=version,
        depends_on=("core.nat",),
        sort_signatures={
            "z0": SortSignature((), TypeConst("Int")),
            "z1": SortSignature((), TypeConst("Int")),
            "zint": SortSignature(
                (TypeConst("Nat"), TypeConst("Nat")), TypeConst("Int")
            ),
            "zadd": SortSignature(
                (TypeConst("Int"), TypeConst("Int")), TypeConst("Int")
            ),
            "zmul": SortSignature(
                (TypeConst("Int"), TypeConst("Int")), TypeConst("Int")
            ),
            "zneg": SortSignature((TypeConst("Int"),), TypeConst("Int")),
            "zsucc": SortSignature((TypeConst("Int"),), TypeConst("Int")),
            "zpred": SortSignature((TypeConst("Int"),), TypeConst("Int")),
            "zsub": SortSignature(
                (TypeConst("Int"), TypeConst("Int")), TypeConst("Int")
            ),
            "znonneg": SortSignature((TypeConst("Int"),), TypeConst("Bool")),
            "zleq": SortSignature(
                (TypeConst("Int"), TypeConst("Int")), TypeConst("Bool")
            ),
            "zlt": SortSignature(
                (TypeConst("Int"), TypeConst("Int")), TypeConst("Bool")
            ),
        },
        rules=(
            Rule(z0, zint(zero, zero), skip_decrease_check=True, name="z0-def"),
            Rule(z1, zint(one, zero), skip_decrease_check=True, name="z1-def"),
            Rule(zadd(z0, y), y, skip_decrease_check=True, name="zadd-z0-left"),
            Rule(zadd(y, z0), y, skip_decrease_check=True, name="zadd-z0-right"),
            Rule(
                zadd(zint(zero, zero), y),
                y,
                skip_decrease_check=True,
                name="zadd-zero-left",
            ),
            Rule(
                zadd(y, zint(zero, zero)),
                y,
                skip_decrease_check=True,
                name="zadd-zero-right",
            ),
            Rule(
                zadd(zint(a, b), zint(c, d)),
                zint(add(a, c), add(b, d)),
                skip_decrease_check=True,
                name="zadd-zint",
            ),
            Rule(zneg(z0), z0, name="zneg-z0"),
            Rule(zneg(zint(a, b)), zint(b, a), name="zneg-zint"),
            Rule(zmul(z0, y), z0, skip_decrease_check=True, name="zmul-z0-left"),
            Rule(zmul(y, z0), z0, skip_decrease_check=True, name="zmul-z0-right"),
            Rule(
                zmul(zint(zero, zero), y),
                zint(zero, zero),
                skip_decrease_check=True,
                name="zmul-zero-left",
            ),
            Rule(
                zmul(y, zint(zero, zero)),
                zint(zero, zero),
                skip_decrease_check=True,
                name="zmul-zero-right",
            ),
            Rule(zmul(z1, y), y, skip_decrease_check=True, name="zmul-z1-left"),
            Rule(zmul(y, z1), y, skip_decrease_check=True, name="zmul-z1-right"),
            Rule(
                zmul(zint(one, zero), y),
                y,
                skip_decrease_check=True,
                name="zmul-one-left",
            ),
            Rule(
                zmul(y, zint(one, zero)),
                y,
                skip_decrease_check=True,
                name="zmul-one-right",
            ),
            Rule(
                zmul(zint(a, b), zint(c, d)),
                zint(
                    add(mul(a, c), mul(b, d)),
                    add(mul(a, d), mul(b, c)),
                ),
                skip_decrease_check=True,
                name="zmul-zint",
            ),
            Rule(zint(S(a), S(b)), zint(a, b), name="zint-cancel"),
            Rule(
                zsucc(zint(a, b)),
                zint(S(a), b),
                skip_decrease_check=True,
                name="zsucc-zint",
            ),
            Rule(
                zpred(zint(a, b)),
                zint(a, S(b)),
                skip_decrease_check=True,
                name="zpred-zint",
            ),
            Rule(zpred(zsucc(x)), x, skip_decrease_check=True, name="zpred-zsucc"),
            Rule(zsucc(zpred(x)), x, skip_decrease_check=True, name="zsucc-zpred"),
            Rule(
                zneg(zsucc(x)),
                zpred(zneg(x)),
                skip_decrease_check=True,
                name="zneg-zsucc",
            ),
            Rule(
                zneg(zpred(x)),
                zsucc(zneg(x)),
                skip_decrease_check=True,
                name="zneg-zpred",
            ),
            Rule(zsub(x, y), zadd(x, zneg(y)), skip_decrease_check=True, name="zsub-def"),
            Rule(
                znonneg(zint(zero, zero)),
                true,
                skip_decrease_check=True,
                name="znonneg-zero",
            ),
            Rule(
                znonneg(zint(S(a), zero)),
                true,
                skip_decrease_check=True,
                name="znonneg-pos",
            ),
            Rule(
                znonneg(zint(zero, S(b))),
                false,
                skip_decrease_check=True,
                name="znonneg-neg",
            ),
            Rule(
                znonneg(zint(S(a), S(b))),
                znonneg(zint(a, b)),
                skip_decrease_check=True,
                name="znonneg-cancel",
            ),
            Rule(
                zleq(x, y),
                znonneg(zsub(y, x)),
                skip_decrease_check=True,
                name="zleq-def",
            ),
            Rule(zlt(x, y), zleq(zsucc(x), y), skip_decrease_check=True, name="zlt-def"),
            Rule(
                zadd(zsucc(x), y),
                zsucc(zadd(x, y)),
                skip_decrease_check=True,
                name="zadd-zsucc-left",
            ),
            Rule(
                zadd(y, zsucc(x)),
                zsucc(zadd(y, x)),
                skip_decrease_check=True,
                name="zadd-zsucc-right",
            ),
            Rule(
                zadd(zpred(x), y),
                zpred(zadd(x, y)),
                skip_decrease_check=True,
                name="zadd-zpred-left",
            ),
            Rule(
                zadd(y, zpred(x)),
                zpred(zadd(y, x)),
                skip_decrease_check=True,
                name="zadd-zpred-right",
            ),
            Rule(
                zmul(zsucc(x), y),
                zadd(zmul(x, y), y),
                skip_decrease_check=True,
                name="zmul-zsucc-left",
            ),
            Rule(
                zmul(y, zsucc(x)),
                zadd(zmul(y, x), y),
                skip_decrease_check=True,
                name="zmul-zsucc-right",
            ),
            Rule(
                zmul(zpred(x), y),
                zadd(zmul(x, y), zneg(y)),
                skip_decrease_check=True,
                name="zmul-zpred-left",
            ),
            Rule(
                zmul(y, zpred(x)),
                zadd(zmul(y, x), zneg(y)),
                skip_decrease_check=True,
                name="zmul-zpred-right",
            ),
        ),
        schemes=(int_induction_scheme(z0),),
        induction_axioms=(
            (
                f"theory.{name}.induction",
                "Int",
                (("z0", ()), ("zsucc", (0,)), ("zpred", (0,))),
            ),
        ),
        sort_arities={"Int": 0},
        precedence={
            "zneg": 5,
            "zmul": 4,
            "zadd": 3,
            "zsucc": 2,
            "zpred": 2,
            "zsub": 2,
            "zint": 2,
            "zleq": 1,
            "zlt": 1,
            "znonneg": 0,
        },
        assoc=("zadd", "zmul"),
        comm=("zadd", "zmul"),
    )


def list_theory(name: str = "core.list", version: str = "1.0.0") -> Theory:
    """Polymorphic lists with ``append`` and ``length``."""

    a = TypeVar("A")
    lst = TypeConst("List", (a,))
    head = V("list_xh")
    tail = V("list_xt", "List")
    xs = V("list_xs", "List")

    return Theory(
        name=name,
        version=version,
        datatypes=(DatatypeDecl("List", (("nil", ()), ("cons", (a, lst))), (a,)),),
        definitions=(
            DefinitionDecl(
                "append",
                SortSignature((lst, lst), lst),
                (
                    (append(nil, xs), xs, "append-nil"),
                    (append(cons(head, tail), xs), cons(head, append(tail, xs)), "append-cons"),
                ),
            ),
            DefinitionDecl(
                "length",
                SortSignature((lst,), _NAT),
                (
                    (length(nil), zero, "length-nil"),
                    (length(cons(head, tail)), S(length(tail)), "length-cons"),
                ),
            ),
        ),
        schemes=(list_induction_scheme(),),
        precedence={"append": 3, "length": 4, "cons": 2},
        notations=(
            notation_infix("++", "append", 60, "right"),
            notation_infix("::", "cons", 62, "right"),
        ),
    )


def map_theory(name: str = "core.map", version: str = "1.0.0") -> Theory:
    """Finite maps built by ``put`` with ``get`` returning an ``Option``."""

    k = TypeVar("K")
    v = TypeVar("V")
    map_t = TypeConst("Map", (k, v))
    option = TypeConst("Option", (v,))
    m = V("map_m", "Map")
    j = V("map_j")
    key = V("map_k")
    val = V("map_v")

    empty = Const("empty")
    none = Const("none")
    put = fn("put")
    get = fn("get")
    some = fn("some")

    return Theory(
        name=name,
        version=version,
        datatypes=(
            DatatypeDecl("Option", (("none", ()), ("some", (v,))), (v,)),
            DatatypeDecl("Map", (("empty", ()), ("put", (map_t, k, v))), (k, v)),
        ),
        definitions=(
            DefinitionDecl(
                "get",
                SortSignature((map_t, k), option),
                (
                    (get(empty, key), none, "get-empty"),
                    (
                        get(put(m, j, val), key),
                        if_(eq(j, key), some(val), get(m, key)),
                        "get-put-miss",
                    ),
                ),
            ),
        ),
        lemmas=(
            LemmaDecl(
                "get-put-hit", Clause((), eq(get(put(m, key, val), key), some(val)))
            ),
        ),
        precedence={"put": 2, "get": 2},
    )


def tree_theory(name: str = "core.tree", version: str = "1.0.0") -> Theory:
    """Binary trees with ``leaf``/``node`` constructors."""

    a = TypeVar("A")
    tree = TypeConst("Tree", (a,))

    return Theory(
        name=name,
        version=version,
        depends_on=("core.nat",),
        datatypes=(
            DatatypeDecl("Tree", (("leaf", ()), ("node", (tree, a, tree))), (a,)),
        ),
        schemes=(tree_induction_scheme(),),
        precedence={"leaf": 1, "node": 1},
    )


def datatype_scheme(dt: DatatypeDecl) -> InductionScheme:
    """The engine induction scheme (used for choosing variables) of a datatype."""

    return InductionScheme(
        name=dt.name.lower(),
        sort=dt.name,
        base_terms=tuple(Fun(sym, ()) for sym, args in dt.constructors if not args),
        constructors=tuple(
            InductionConstructor(
                sym,
                len(args),
                tuple(i for i, a in enumerate(args) if isinstance(a, TypeConst) and a.name == dt.name),
            )
            for sym, args in dt.constructors
            if args
        ),
    )


def _type(value: object, self_name: str = "", self_type: Optional[TypeTerm] = None) -> TypeTerm:
    """A type from a ``TypeTerm`` or a sort name (the datatype's own name
    stands for the datatype applied to its parameters)."""

    if isinstance(value, str) and value == self_name and self_type is not None:
        return self_type
    if isinstance(value, str):
        return TypeConst(value)
    if isinstance(value, TypeTerm):
        return value
    raise ValueError(f"Not a type: {value!r}")


def _signature(value: object) -> SortSignature:
    """A signature from a ``SortSignature`` or ``(args, result)``."""

    if isinstance(value, SortSignature):
        return value
    if not (isinstance(value, tuple) and len(value) == 2):
        raise ValueError(f"Not a signature: {value!r}")
    arg_sorts: Sequence[object] = value[0]
    return SortSignature(tuple(_type(a) for a in arg_sorts), _type(value[1]))


def make_datatype(
    name: str, constructors: Sequence[Tuple[str, Sequence[object]]], params: Sequence[TypeVar] = ()
) -> DatatypeDecl:
    """A :class:`DatatypeDecl`; argument types may be sort names, and the
    datatype's own name means the datatype applied to its parameters."""

    self_type = TypeConst(name, tuple(params))
    return DatatypeDecl(
        name,
        tuple((sym, tuple(_type(a, name, self_type) for a in args)) for sym, args in constructors),
        tuple(params),
    )


class TheoryBuilder:
    """Build a :class:`Theory` declaration by declaration.

    ::

        tb = TheoryBuilder("my.lists", depends_on=("core.nat",))
        tb.define("rev", ("List", "List"), [(rev(nil), nil), ...])
        tb.lemma("rev-rev", Clause((), eq(rev(rev(xs)), xs)), var=xs)
        install_theory(engine, tb.build())

    Datatypes get an induction scheme automatically; definitions get a
    precedence above the symbols they use (unless given explicitly).
    """

    def __init__(self, name: str, version: str = "0.0.1", depends_on: Sequence[str] = ()) -> None:
        self.name = name
        self.version = version
        self.depends_on = tuple(depends_on)
        self._datatypes: list[DatatypeDecl] = []
        self._definitions: list[DefinitionDecl] = []
        self._signatures: Dict[str, SortSignature] = {}
        self._rules: list[Rule] = []
        self._lemmas: list[LemmaDecl] = []
        self._schemes: list[InductionScheme] = []
        self._precedence: Dict[str, int] = {}
        self._assoc: list[str] = []
        self._comm: list[str] = []
        self._notations: list[NotationDecl] = []
        self._relations: list["Relation"] = []

    def datatype(
        self,
        name: str,
        constructors: Sequence[Tuple[str, Sequence[object]]],
        params: Sequence[TypeVar] = (),
    ) -> "TheoryBuilder":
        decl = make_datatype(name, constructors, params)
        self._datatypes.append(decl)
        self._schemes.append(datatype_scheme(decl))
        return self

    def function(self, name: str, signature: object) -> "TheoryBuilder":
        """An uninterpreted function symbol."""

        self._signatures[name] = _signature(signature)
        return self

    def define(
        self,
        name: str,
        signature: object,
        equations: Sequence[Tuple[Any, ...]],
        axiomatic: bool = False,
        precedence: Optional[int] = None,
    ) -> "TheoryBuilder":
        named = tuple(
            (eqn[0], eqn[1], str(eqn[2]) if len(eqn) > 2 else f"{name}.{i}")
            for i, eqn in enumerate(equations)
        )
        self._definitions.append(DefinitionDecl(name, _signature(signature), named, axiomatic))
        if precedence is not None:
            self._precedence[name] = precedence
        return self

    def rule(self, rule: Rule) -> "TheoryBuilder":
        """An asserted rule (a tracked axiom unless derivable)."""

        self._rules.append(rule)
        return self

    def lemma(
        self,
        name: str,
        clause: Clause,
        var: Optional[Var] = None,
        rewrite: bool = True,
        induction_depth: int = 1,
        proof: Optional[Callable[[Any], None]] = None,
    ) -> "TheoryBuilder":
        self._lemmas.append(
            LemmaDecl(name, clause, var, rewrite, induction_depth=induction_depth, proof=proof)
        )
        return self

    def scheme(self, scheme: InductionScheme) -> "TheoryBuilder":
        """An extra induction scheme (datatypes get one automatically)."""

        self._schemes.append(scheme)
        return self

    def infix(
        self, op: str, symbol: str, prec: int, assoc: str = "left", unicode: Optional[str] = None
    ) -> "TheoryBuilder":
        """Write ``symbol(a, b)`` as ``a op b`` (higher ``prec`` binds
        tighter; ``assoc`` is ``left``, ``right`` or ``none``)."""

        self._notations.append(notation_infix(op, symbol, prec, assoc, unicode))
        return self

    def prefix(self, op: str, symbol: str, prec: int, unicode: Optional[str] = None) -> "TheoryBuilder":
        """Write ``symbol(a)`` as ``op a``."""

        self._notations.append(notation_prefix(op, symbol, prec, unicode))
        return self

    def notation(
        self,
        form: str,
        template: "Term | str",
        prec: int = 100,
        assoc: str = "none",
        unicode: Optional[str] = None,
        program_variables: Sequence[int] = (),
    ) -> "TheoryBuilder":
        """A written form with keywords and ``_`` holes, e.g.
        ``notation("while _ do _ end", "cwhile")``; see
        :func:`fiddlehead.notation.mixfix`."""

        self._notations.append(
            mixfix(form, template, prec, assoc, unicode, program_variables)
        )
        return self

    def coercion(self, symbol: str, source: str, target: str) -> "TheoryBuilder":
        """Inside notations, wrap a number or name in ``symbol`` where
        ``target`` is expected (``coercion("anum", "Nat", "AExp")``)."""

        self._notations.append(Coercion(symbol, source, target))
        return self

    def program_variables(self, symbol: str, sort: str) -> "TheoryBuilder":
        """Inside notations, a program variable's name where ``sort`` is
        expected means ``symbol(its number)``."""

        self._notations.append(ProgramVariables(symbol, sort))
        return self

    def assoc_comm(self, op: str) -> "TheoryBuilder":
        """Normalize ``op`` modulo associativity and commutativity (justified
        by this theory's lemmas of that shape, if any, otherwise axioms)."""

        self._assoc.append(op)
        self._comm.append(op)
        return self

    def relation(
        self,
        name: str,
        arg_sorts: Sequence[object],
        rules: Sequence[Tuple[str, str]],
        signatures: Optional[Engine] = None,
        derivation: Optional[str] = None,
    ) -> "TheoryBuilder":
        """A relation defined by inference rules, each ``(name, text)`` with
        ``text`` a clause ``premises |- conclusion`` (see
        :mod:`fiddlehead.relation`). Declares a datatype of derivations
        (``derivation``, by default the capitalized name + ``Deriv``) and a
        checker ``name(d, args..)``. ``signatures`` parses the rules; by
        default, the theories this one depends on and the theory so far."""

        from .relation import declare_relation

        if signatures is None:
            from .lib import library_theories

            signatures = signature_engine(*library_theories(*self.depends_on), self)
        declare_relation(self, name, arg_sorts, rules, signatures, derivation)
        return self

    def build(self) -> Theory:
        return Theory(
            name=self.name,
            version=self.version,
            depends_on=self.depends_on,
            sort_signatures=dict(self._signatures),
            datatypes=tuple(self._datatypes),
            definitions=tuple(self._definitions),
            rules=tuple(self._rules),
            lemmas=tuple(self._lemmas),
            schemes=tuple(self._schemes),
            precedence=dict(self._precedence),
            assoc=tuple(self._assoc),
            comm=tuple(self._comm),
            notations=tuple(self._notations),
            relations=tuple(self._relations),
        )


def parse_statement(
    text: str, engine: Engine, vars: Optional[Dict[str, Var]] = None
) -> Clause:
    """Parse a lemma statement in ``engine``'s private variable scope, so its
    variables' sorts come from the statement alone and not from variables
    declared elsewhere (``V("h", "Nat")`` in a script must not make a list
    lemma Nat-specific)."""

    from .parse import parse_clause

    with engine.var_context():
        return parse_clause(text, engine, vars=vars)


def signature_engine(*sources: "Theory | TheoryBuilder") -> Engine:
    """An engine that knows the core theories' signatures and those of
    ``sources`` (no rules installed): for parsing lemma statements while
    building a theory."""

    from .rewrite import builtin_rules

    engine = make_engine(rules=builtin_rules())
    for source in (nat_theory(), list_theory(), map_theory(), *sources):
        theory = source.build() if isinstance(source, TheoryBuilder) else source
        engine.sort_arities.update(theory.sort_arities)
        for dt in theory.datatypes:
            engine.sort_arities[dt.name] = len(dt.params)
        for symbol, signature in theory.all_signatures().items():
            engine.register_sort_signature(symbol, signature)
        for decl in theory.notations:
            engine.notation.add(decl)
    return engine


def theory_from_module(module: ModuleType) -> Theory:
    """Load ``THEORY`` from a Python module object."""

    theory = getattr(module, "THEORY", None)
    if not isinstance(theory, Theory):
        raise ValueError("Theory module must export THEORY: Theory.")
    return theory


def load_theory_module(module_name: str) -> Theory:
    """Import a module by name and return its exported ``THEORY`` value."""

    return theory_from_module(importlib.import_module(module_name))


def get_theorem_environment(engine: Engine) -> "TheoremEnvironment":
    """Get or create the theorem environment attached to an engine."""

    if engine.theory is None:
        engine.theory = TheoremEnvironment(engine, engine.rules)
    return engine.theory


def register_recursive_definition(
    engine: Engine,
    name: str,
    equations: Tuple[Tuple[Term, Term], ...],
    scope: str = "definitions",
    signature: Optional[SortSignature] = None,
    precedence: Optional[int] = None,
    axiomatic: bool = False,
) -> Tuple[Rule, ...]:
    """Define ``name`` by recursive equations (see
    :meth:`TheoremEnvironment.register_recursive_definition`)."""

    return get_theorem_environment(engine).register_recursive_definition(
        name,
        equations,
        scope=scope,
        signature=signature,
        precedence=precedence,
        axiomatic=axiomatic,
    )


def _parse_version(version: str) -> Tuple[int, ...]:
    parts = version.split(".")
    if any((not part) or (not part.isdigit()) for part in parts):
        raise ValueError(f"Invalid version string: {version!r}")
    return tuple(int(part) for part in parts)


def _version_at_least(current: str, minimum: str) -> bool:
    current_parts = _parse_version(current)
    minimum_parts = _parse_version(minimum)
    size = max(len(current_parts), len(minimum_parts))
    current_parts = current_parts + (0,) * (size - len(current_parts))
    minimum_parts = minimum_parts + (0,) * (size - len(minimum_parts))
    return current_parts >= minimum_parts


def _parse_dependency_spec(spec: str) -> Tuple[str, Optional[str]]:
    spec = spec.strip()
    if not spec:
        raise ValueError("Empty theory dependency spec.")
    if ">=" in spec:
        name, minimum = spec.split(">=", 1)
        name = name.strip()
        minimum = minimum.strip()
        if not name or not minimum:
            raise ValueError(f"Invalid dependency spec: {spec!r}")
        return name, minimum
    return spec, None


def _check_theory_install_conflicts(
    engine: Engine,
    env: "TheoremEnvironment",
    theory: Theory,
    install_scope: str,
) -> None:
    installed_version = engine.installed_theories.get(theory.name)
    if installed_version is not None and installed_version != theory.version:
        raise ValueError(
            f"Theory {theory.name} already installed at version {installed_version}; "
            f"cannot install incompatible version {theory.version}."
        )

    for dep_spec in theory.depends_on:
        dep_name, dep_minimum = _parse_dependency_spec(dep_spec)
        current = engine.installed_theories.get(dep_name)
        if current is None:
            raise ValueError(f"Missing theory dependency: {dep_name}")
        if dep_minimum is not None and not _version_at_least(current, dep_minimum):
            raise ValueError(
                f"Theory dependency {dep_name}>={dep_minimum} not satisfied by installed "
                f"version {current}."
            )

    for symbol, signature in theory.sort_signatures.items():
        existing_signature = engine.get_sort_signature(symbol)
        if existing_signature is not None and existing_signature != signature:
            raise ValueError(
                f"Theory {theory.name} conflicts on symbol {symbol}: existing signature "
                f"{existing_signature} vs {signature}."
            )

    for sort_name, arity in theory.sort_arities.items():
        existing_arity = engine.sort_arities.get(sort_name)
        if existing_arity is not None and existing_arity != arity:
            raise ValueError(
                f"Theory {theory.name} conflicts on sort constructor {sort_name}: existing "
                f"arity {existing_arity} vs {arity}."
            )

    for symbol, rank in theory.precedence.items():
        existing_rank = engine.config.precedence.get(symbol)
        if existing_rank is not None and existing_rank != rank:
            raise ValueError(
                f"Theory {theory.name} conflicts on precedence for {symbol}: existing "
                f"{existing_rank} vs {rank}."
            )

    for symbol in theory.assoc:
        if symbol in engine.config.comm and symbol not in engine.config.assoc:
            raise ValueError(
                f"Theory {theory.name} requests associativity for {symbol} but engine marks "
                "it non-associative."
            )

    for symbol in theory.comm:
        if symbol in engine.config.comm and symbol not in engine.config.assoc:
            raise ValueError(
                f"Theory {theory.name} requests commutativity for non-associative symbol "
                f"{symbol}."
            )

    for lemma in theory.lemmas:
        if lemma.name in env.lemmas:
            raise ValueError(f"Theory {theory.name} conflicts on lemma name: {lemma.name}.")

    for definition in theory.definitions:
        if definition.symbol in env.definitions or definition.symbol in env.recursive_definitions:
            raise ValueError(
                f"Theory {theory.name} conflicts on definition name: {definition.symbol}."
            )

    for scope in theory.default_scopes:
        if scope == install_scope:
            continue
        existing_scope_rules = env.scoped_rule_sets.get(scope)
        if existing_scope_rules:
            raise ValueError(
                f"Theory {theory.name} default scope {scope!r} already exists with rules; "
                "scope collision is not allowed."
            )


def _preflight_engine(engine: Engine) -> Engine:
    """A throwaway copy of ``engine`` (own kernel link) for install checks."""

    return make_engine(
        rules=engine.rules,
        fuel=engine.fuel,
        config=engine.config,
        ground_cache={},
        schemes=engine.schemes,
        sort_signatures=engine.sort_signatures,
        sort_arities=engine.sort_arities,
        installed_theories=engine.installed_theories,
    )


def _install_engine_side(engine: Engine, theory: Theory) -> None:
    """Signatures, precedence, schemes, and sort checks (no kernel work)."""

    engine.sort_arities.update(theory.sort_arities)
    for dt in theory.datatypes:
        engine.sort_arities.setdefault(dt.name, len(dt.params))
    signatures = theory.all_signatures()
    for symbol in sorted(signatures):
        register_sort_signature(engine, symbol, signatures[symbol])
    engine.config.precedence.update(theory.precedence)
    for dt in theory.datatypes:
        for symbol, args in dt.constructors:
            engine.config.precedence.setdefault(symbol, 1 if args else 0)
    for scheme in sorted(theory.schemes, key=lambda item: item.name):
        register_induction_scheme(engine, scheme)
    for definition in theory.definitions:
        for lhs, rhs, eq_name in definition.equations:
            _validate_rule_sorts(Rule(lhs, rhs), engine, f"definition {eq_name}")
    for index, rule in enumerate(theory.rules):
        _validate_rule_sorts(rule, engine, f"theory rule {rule.name or index}")
    for lemma in theory.lemmas:
        _validate_clause_sorts(lemma.clause, engine, f"lemma {lemma.name}")


def _install_theory_impl(
    engine: Engine, theory: Theory, activate_scopes: bool
) -> Tuple[str, ...]:
    env = get_theorem_environment(engine)
    install_scope = f"theory:{theory.name}"
    _check_theory_install_conflicts(engine, env, theory, install_scope)
    # Check everything that does not need the kernel on a copy first, so
    # most mistakes leave the engine untouched.
    _install_engine_side(_preflight_engine(engine), theory)

    seen: set[str] = set()
    activated_list: list[str] = []
    for scope in (install_scope, *theory.default_scopes):
        env.create_scope(scope)
        if scope not in seen:
            seen.add(scope)
            activated_list.append(scope)
    activated = tuple(activated_list)

    logic = engine.logic
    bridge = engine.bridge
    for dt in theory.datatypes:
        logic.declare_datatype(dt.name, dt.constructors, dt.params)
    defined = {d.symbol for d in theory.definitions}
    _install_engine_side(engine, theory)
    bridge.sync(
        symbols=[s for s in theory.all_signatures() if s not in defined],
    )
    for sort_name, symbol_cases in [(a[1], a) for a in theory.induction_axioms]:
        axiom_name, _, cases = symbol_cases
        logic.axiom_induction(axiom_name, sort_name, cases)

    for definition in theory.definitions:
        env.define(
            definition.symbol,
            definition.signature,
            definition.equations,
            scope=install_scope,
            axiomatic=definition.axiomatic,
            rule_prefix=f"theory.{theory.name}.",
            source=RuleSource.THEORY,
        )

    for index, rule in enumerate(theory.rules):
        rule_name = f"theory.{theory.name}.{rule.name or index}"
        if rule.proof is None:
            bridge.sync(terms=[rule.lhs, rule.rhs, *(t for c in rule.conditions for t in c)])
            sequent = Sequent.of(
                Eqn(rule.lhs, rule.rhs), [Eqn(l, r) for l, r in rule.conditions]
            )
            rule = replace(rule, proof=TheoremProof(bridge.axiom(rule_name, sequent)))
        env.register_rule(rule, scope=install_scope, label=rule_name, name=rule_name)

    # Lemmas are proved with the theory's rules active, but before AC
    # normalization is switched on (which they may justify).
    was_active = install_scope in env.active_scopes
    env.activate_scope(install_scope)
    for lemma in theory.lemmas:
        theorem = _prove_lemma(theory.name, lemma, engine)
        env.register_lemma(Lemma(lemma.name, theorem))
        if lemma.rewrite:
            env.register_lemma_rewrite(
                lemma.name,
                scope=install_scope,
                rule_name=f"theory.{theory.name}.{lemma.name}",
            )
    if not was_active and not activate_scopes:
        env.deactivate_scope(install_scope)

    for op in theory.assoc:
        for proved in env.lemmas.values():
            try:
                if K._check_assoc(proved.theorem) == op:
                    bridge.set_assoc(proved.theorem)
                    break
            except ValueError:
                continue
    for op in theory.comm:
        for proved in env.lemmas.values():
            try:
                K._check_comm(proved.theorem, op)
            except ValueError:
                continue
            bridge.set_comm(proved.theorem)
            break
    engine.config.assoc.update(theory.assoc)
    engine.config.comm.update(theory.comm)
    engine.ground_cache.clear()
    for decl in theory.notations:
        engine.notation.add(decl)
    for relation in theory.relations:
        env.relations[relation.name] = relation

    if activate_scopes:
        for scope in activated:
            env.activate_scope(scope)
    engine.installed_theories[theory.name] = theory.version
    return activated


def _prove_lemma(theory_name: str, lemma: LemmaDecl, engine: Engine) -> K.Theorem:
    """A theory's lemma, proved by its tactic or by the waterfall."""

    if lemma.proof is not None:
        from .session import ProofSession, TacticError

        session = ProofSession(lemma.clause, engine)
        try:
            session.run(lemma.proof)
        except TacticError as exc:
            raise ValueError(f"Theory {theory_name}: proof of lemma {lemma.name} failed: {exc}") from exc
        if not session.qed() or session.theorem is None:
            raise ValueError(
                f"Theory {theory_name}: proof of lemma {lemma.name} leaves goals open:\n"
                + session.show()
            )
        return session.theorem
    result = prove(
        lemma.clause,
        engine,
        depth=lemma.depth,
        var=lemma.var,
        induction_depth=lemma.induction_depth,
    )
    if not result or result.theorem is None:
        raise ValueError(
            f"Theory {theory_name}: could not prove lemma {lemma.name} ({result.reason})."
        )
    return result.theorem


def install_theory(
    engine: Engine, theory: Theory, activate_scopes: bool = True
) -> Tuple[str, ...]:
    """Install a theory: declare it in the kernel and register its rules.

    Reinstalling the same theory version is a no-op (the requested scopes are
    re-activated), so scripts and notebook cells can be re-run safely.
    Installing a different version of an already-installed theory raises.
    Signature and sort problems are detected before the engine is changed;
    a kernel rejection (e.g. a non-structural definition) or a lemma that
    fails to prove can leave the theory partially installed.
    """

    if engine.installed_theories.get(theory.name) == theory.version:
        env = get_theorem_environment(engine)
        scopes = (f"theory:{theory.name}", *theory.default_scopes)
        deduped = tuple(dict.fromkeys(scopes))
        if activate_scopes:
            for scope in deduped:
                if scope in env.scoped_rule_sets:
                    env.activate_scope(scope)
        return deduped

    return _install_theory_impl(engine, theory, activate_scopes=activate_scopes)


def _contains_symbol(term: Term, symbol: str) -> bool:
    match term:
        case Var():
            return False
        case Fun(sym, _):
            if sym == symbol:
                return True
            return any(_contains_symbol(arg, symbol) for arg in term.args)
    raise TypeError(f"Unsupported term type: {type(term)!r}")


class TheoremEnvironment:
    """Manages scoped rules, definitions, and lemmas for one engine."""

    def __init__(self, engine: Engine, base_rules: list[Rule]):
        self.engine = engine
        self.base_rules: list[Rule] = list(base_rules)
        self.lemmas: Dict[str, Lemma] = {}
        self.lemma_rule_classes: Dict[str, Tuple[RuleClassSpec, ...]] = {}
        self.definitions: Dict[str, Rule] = {}
        self.recursive_definitions: Dict[str, Tuple[Rule, ...]] = {}
        self.lemma_rewrites: Dict[str, Rule] = {}
        self.named_rules: Dict[str, NamedRuleInfo] = {}
        self.scoped_rule_sets: Dict[str, list[str]] = {}
        self.active_scopes: set[str] = set()
        self.relations: Dict[str, "Relation"] = {}
        self.recursion_schemes: Dict[str, "RecursionScheme"] = {}

    @property
    def logic(self) -> K.LogicEnv:
        return self.engine.logic

    def _sanitize_rule_name(self, text: str) -> str:
        pieces: list[str] = []
        for char in text.strip():
            if char.isalnum() or char in "._-":
                pieces.append(char)
            else:
                pieces.append("-")
        cleaned = "".join(pieces).strip("._-")
        return cleaned or "rule"

    def _rule_head_symbol(self, rule: Rule) -> str:
        match rule.lhs:
            case Fun(symbol, _):
                return symbol
            case _:
                return "rule"

    def _auto_rule_name(self, rule: Rule, scope: str, label: str) -> str:
        base = self._sanitize_rule_name(label)
        if base == "theory-rule" or base == "rule":
            base = self._sanitize_rule_name(self._rule_head_symbol(rule))
        candidate = f"{self._sanitize_rule_name(scope)}.{base}"
        suffix = 1
        while candidate in self.named_rules:
            suffix += 1
            candidate = f"{self._sanitize_rule_name(scope)}.{base}.{suffix}"
        return candidate

    def _sync_engine_rules(self) -> None:
        # Rebuild active rules from base + active scopes to keep engine/index coherent.
        active_rules = list(self.base_rules)
        for scope, rule_names in self.scoped_rule_sets.items():
            if scope not in self.active_scopes:
                continue
            for rule_name in rule_names:
                entry = self.named_rules.get(rule_name)
                if entry is None:
                    continue
                if has_rule_class(entry.rule_classes, RuleClass.REWRITE):
                    active_rules.append(entry.rule)
        self.engine.reset_rules(active_rules)

    def _add_rule_to_scope(self, scope: str, rule_name: str) -> None:
        self.scoped_rule_sets.setdefault(scope, []).append(rule_name)
        if scope in self.active_scopes:
            self._sync_engine_rules()

    def create_scope(self, name: str) -> None:
        """Create an empty named scope if needed."""

        self.scoped_rule_sets.setdefault(name, [])

    def activate_scope(self, name: str) -> None:
        """Activate a scope and resynchronize engine rules."""

        if name not in self.scoped_rule_sets:
            raise ValueError(f"Unknown scope: {name}")
        self.active_scopes.add(name)
        self._sync_engine_rules()

    def deactivate_scope(self, name: str) -> None:
        """Deactivate a scope and resynchronize engine rules."""

        self.active_scopes.discard(name)
        self._sync_engine_rules()

    def is_theory_rule(self, rule: Rule) -> bool:
        """Check if a rule originates from the theory (not arbitrary)."""
        for entry in self.named_rules.values():
            if entry.rule is rule:
                return True
        return False

    def get_named_rule(self, name: str) -> Optional[Rule]:
        """Look up a named rule by name."""
        entry = self.named_rules.get(name)
        if entry is None:
            return None
        return entry.rule

    def get_named_rule_entry(self, name: str) -> Optional[NamedRuleInfo]:
        """Look up a named rule by name with full metadata."""

        return self.named_rules.get(name)

    def get_named_rule_info(self, name: str) -> Optional[Tuple[Rule, RuleSource]]:
        """Look up a named rule by name with its source."""
        entry = self.named_rules.get(name)
        if entry is None:
            return None
        return entry.rule, entry.source

    def get_named_rule_classes(self, name: str) -> Tuple[RuleClassSpec, ...]:
        """Return registered rule classes for a named rule."""

        entry = self.named_rules.get(name)
        if entry is None:
            return ()
        return entry.rule_classes

    def get_lemma_rule_classes(self, name: str) -> Tuple[RuleClassSpec, ...]:
        """Return registered rule classes for a lemma."""

        return self.lemma_rule_classes.get(name, ())

    def list_named_rule_entries(
        self,
        pattern: Optional[str] = None,
        rule_class: Optional[RuleClass] = None,
    ) -> Dict[str, NamedRuleInfo]:
        """List named rules with full metadata, optionally filtered."""

        out: Dict[str, NamedRuleInfo] = {}
        for name, entry in self.named_rules.items():
            if pattern is not None and not fnmatch(name, pattern):
                continue
            if rule_class is not None and not has_rule_class(
                entry.rule_classes, rule_class
            ):
                continue
            out[name] = entry
        return out

    def list_named_rules(
        self,
        pattern: Optional[str] = None,
        rule_class: Optional[RuleClass] = None,
    ) -> Dict[str, Tuple[Rule, RuleSource]]:
        """List all named rules, optionally filtered by pattern."""
        return {
            name: (entry.rule, entry.source)
            for name, entry in self.list_named_rule_entries(
                pattern=pattern, rule_class=rule_class
            ).items()
        }

    # -- lemmas ---------------------------------------------------------------

    def register_lemma(
        self,
        lemma: Lemma,
        rule_classes: Optional[Tuple[RuleClassInput, ...]] = None,
    ) -> None:
        """Store a proved lemma (a kernel theorem of this engine)."""

        if not isinstance(lemma.theorem, K.Theorem):
            raise ValueError("A lemma must carry a kernel Theorem (e.g. prove(...).theorem).")
        if lemma.theorem.env is not self.logic:
            raise ValueError(
                f"Lemma {lemma.name} was proved in a different engine's logic."
            )
        existing = self.lemmas.get(lemma.name)
        if existing is not None and existing.theorem.sequent != lemma.theorem.sequent:
            raise ValueError(f"A different lemma named {lemma.name} already exists.")
        self.lemmas[lemma.name] = lemma
        self.lemma_rule_classes[lemma.name] = normalize_rule_classes(rule_classes)

    def lemma_rule(self, lemma_name: str, orientation: str = "auto") -> Rule:
        """A rewrite rule from a lemma ``H |- l = r`` (plain ``H`` become
        conditions; all variables are pattern variables)."""

        lemma = self.lemmas.get(lemma_name)
        if lemma is None:
            raise ValueError(f"Unknown lemma: {lemma_name}")
        return rule_from_theorem(
            lemma.theorem, self.engine.config, orientation, name=f"lemma.{lemma_name}"
        )

    def register_lemma_rewrite(
        self,
        lemma_name: str,
        scope: str = "lemmas",
        orientation: str = "auto",
        rule_classes: Optional[Tuple[RuleClassInput, ...]] = None,
        rule_name: Optional[str] = None,
    ) -> Rule:
        """Orient and register a lemma equality as a rewrite rule.

        Simplification unfolds definitions such as ``lt(x, y) = leq(S(x), y)``,
        so a rule for ``lt(..)`` would rarely find anything to rewrite. If the
        left-hand side uses such definitions, a second rule named
        ``<name>-unfolded`` has them unfolded.
        """

        rule = self.lemma_rule(lemma_name, orientation)
        _validate_rule_sorts(rule, self.engine, f"lemma rewrite {lemma_name}")
        self.lemma_rewrites[lemma_name] = rule
        name = rule_name or f"lemma-{lemma_name}"
        classes = normalize_rule_classes(rule_classes, default=(rewrite_rule_class(),))
        self.named_rules[name] = NamedRuleInfo(
            rule=rule, source=RuleSource.LEMMA, rule_classes=classes
        )
        unfolded = self._unfolded_rule(rule)
        unfolded_name = f"{name}-unfolded"
        self.named_rules.pop(unfolded_name, None)  # from another orientation
        if unfolded is not None:
            self.named_rules[unfolded_name] = NamedRuleInfo(
                rule=unfolded, source=RuleSource.LEMMA, rule_classes=classes
            )
            self._add_rule_to_scope(scope, unfolded_name)
        self._add_rule_to_scope(scope, name)
        return rule

    def _unfolded_rule(self, rule: Rule) -> Optional[Rule]:
        """``rule`` with the definitions that are always unfolded unfolded on
        the left, or ``None`` if that changes nothing or gives no rule."""

        if not isinstance(rule.proof, TheoremProof):
            return None
        unfold = self._unfold_abbreviations(rule.lhs)
        lhs = unfold.rhs
        if (
            lhs == rule.lhs
            or not isinstance(lhs, Fun)
            or lhs.symbol in self.logic.constructors
            or not term_vars(rule.lhs) <= term_vars(lhs)
            or not _decreases(self.engine.config, lhs, rule.rhs)
        ):
            return None
        theorem = rule.proof.theorem
        if rule.proof.flip:
            theorem = K.sym(theorem)
        theorem = K.trans(K.sym(unfold), theorem)
        return replace(rule, lhs=lhs, name=f"{rule.name}-unfolded", proof=TheoremProof(theorem))

    def _unfold_abbreviations(self, term: Term) -> K.Theorem:
        """``term = term'``, without functions that have one equation
        ``f(x, y) = ..``, not recursive, which is active as a rule."""

        if not isinstance(term, Fun) or not term.args:
            return K.refl(self.logic, term)
        theorem = K.cong(
            self.logic, term.symbol, [self._unfold_abbreviations(a) for a in term.args]
        )
        definition = self.logic.definitions.get(term.symbol)
        if definition is None or len(definition.equations) != 1:
            return theorem
        (equation,) = definition.equations
        assert isinstance(equation.lhs, Fun) and isinstance(theorem.rhs, Fun)
        if (
            definition.recursive_position is not None
            or not all(isinstance(a, Var) for a in equation.lhs.args)
            or not any(
                (r.lhs, r.rhs) == (equation.lhs, equation.rhs)
                for r in self.engine.index.get(theorem.rhs)
            )
        ):
            return theorem
        (defining,) = self.logic.definition_theorems(term.symbol)
        subst = {v: a for v, a in zip(equation.lhs.args, theorem.rhs.args) if isinstance(v, Var)}
        step = K.inst(defining, subst)
        return K.trans(K.trans(theorem, step), self._unfold_abbreviations(step.rhs))

    # -- rules and definitions --------------------------------------------------

    def register_rule(
        self,
        rule: Rule,
        scope: str = "theories",
        label: str = "theory rule",
        name: Optional[str] = None,
        rule_classes: Optional[Tuple[RuleClassInput, ...]] = None,
        source: RuleSource = RuleSource.THEORY,
    ) -> str:
        """Register a rule into a scope.

        A rule without a ``proof`` is justified on first use: derived from
        the definitions when possible, otherwise asserted as an axiom.
        """

        _validate_rule_sorts(rule, self.engine, label)
        final_name = name or self._auto_rule_name(rule, scope, label)
        classes = normalize_rule_classes(rule_classes, default=(rewrite_rule_class(),))
        if has_rule_class(classes, RuleClass.REWRITE):
            check_rule_decreasing(rule, self.engine.config, final_name)
        if rule.name is None:
            rule = replace(rule, name=final_name, proof=rule.proof)
        self.named_rules[final_name] = NamedRuleInfo(
            rule=rule,
            source=source,
            rule_classes=normalize_rule_classes(
                rule_classes, default=(rewrite_rule_class(),)
            ),
        )
        self._add_rule_to_scope(scope, final_name)
        return final_name

    def define(
        self,
        symbol: str,
        signature: Optional[SortSignature],
        equations: Sequence[Tuple[Term, Term] | Tuple[Term, Term, str]],
        scope: str = "definitions",
        axiomatic: bool = False,
        precedence: Optional[int] = None,
        rule_prefix: str = "def-",
        rule_classes: Optional[Tuple[RuleClassInput, ...]] = None,
        source: RuleSource = RuleSource.DEFINITION,
    ) -> Tuple[Rule, ...]:
        """Define ``symbol`` by equations and register them as rewrite rules.

        ``equations`` are ``(lhs, rhs)`` or ``(lhs, rhs, name)``. The kernel
        must accept the definition (pattern matching on constructors,
        structural recursion); pass ``axiomatic=True`` to assert the
        equations as tracked axioms instead.
        """

        engine = self.engine
        if signature is None:
            signature = engine.get_sort_signature(symbol)
            if signature is None:
                raise ValueError(f"Definition of {symbol} needs a signature.")
        if precedence is not None:
            existing_rank = engine.config.precedence.get(symbol)
            if existing_rank is not None and existing_rank != precedence:
                raise ValueError(
                    f"Precedence conflict for {symbol}: existing {existing_rank} vs "
                    f"requested {precedence}."
                )
            engine.config.precedence[symbol] = precedence
        elif symbol not in engine.config.precedence:
            used = [
                engine.config.precedence.get(s, 0)
                for eqn in equations
                for s in _symbols(eqn[1])
                if s != symbol
            ]
            engine.config.precedence[symbol] = max(used, default=0) + 1

        named: list[Tuple[Term, Term, str]] = []
        for index, eqn in enumerate(equations):
            lhs, rhs = eqn[0], eqn[1]
            eq_name = eqn[2] if len(eqn) == 3 else f"{symbol}.{index}"
            if not (isinstance(lhs, Fun) and lhs.symbol == symbol):
                raise ValueError(f"Definition lhs {lhs} must be an application of {symbol}.")
            named.append((lhs, rhs, str(eq_name)))

        previous_signature = engine.sort_signatures.get(symbol)
        register_sort_signature(engine, symbol, signature)
        try:
            for lhs, rhs, eq_name in named:
                _validate_rule_sorts(Rule(lhs, rhs), engine, f"definition {eq_name}")
        except ValueError:
            if previous_signature is None:
                del engine.sort_signatures[symbol]
            else:
                engine.sort_signatures[symbol] = previous_signature
            raise
        rhs_terms = [rhs for _, rhs, _ in named]
        engine.bridge.sync(terms=rhs_terms, exclude={symbol})
        engine.bridge.declare_sorts(signature)
        pairs = [(lhs, rhs) for lhs, rhs, _ in named]
        if symbol in self.logic.sort_signatures:
            raise ValueError(
                f"{symbol} is already declared in the logic (it was used before "
                "being defined); define it before using it in proofs."
            )
        if axiomatic:
            self.logic.declare_function(symbol, signature)
            theorems = tuple(
                engine.bridge.axiom(
                    f"{rule_prefix}{eq_name}", Sequent.of(Eqn(lhs, rhs))
                )
                for lhs, rhs, eq_name in named
            )
        else:
            try:
                theorems = self.logic.define(symbol, signature, pairs)
            except K.KernelError as exc:
                raise ValueError(
                    f"The kernel rejected the definition of {symbol}: {exc} "
                    "Pass axiomatic=True to assert the equations as axioms."
                ) from exc
        engine.bridge.mark_synced(symbol)

        rules: list[Rule] = []
        classes = normalize_rule_classes(rule_classes, default=(rewrite_rule_class(),))
        for (lhs, rhs, eq_name), thm in zip(named, theorems):
            rule_name = f"{rule_prefix}{eq_name}"
            rule = Rule(lhs, rhs, name=rule_name, proof=TheoremProof(thm))
            rules.append(rule)
            self.named_rules[rule_name] = NamedRuleInfo(
                rule=rule, source=source, rule_classes=classes
            )
            self._add_rule_to_scope(scope, rule_name)
        self.recursive_definitions[symbol] = tuple(rules)
        return tuple(rules)

    def register_definition(
        self,
        name: str,
        lhs: Term,
        rhs: Term,
        scope: str = "definitions",
        rule_classes: Optional[Tuple[RuleClassInput, ...]] = None,
    ) -> None:
        """Register a non-recursive definition as a scoped rewrite rule."""

        match lhs:
            case Fun(symbol, _):
                pass
            case _:
                raise ValueError("Definition lhs must be a function application.")
        if _contains_symbol(rhs, symbol):
            raise ValueError(
                "Recursive definitions must use register_recursive_definition."
            )
        rules = self.define(
            symbol,
            None,
            [(lhs, rhs, name)],
            scope=scope,
            rule_classes=rule_classes,
            rule_prefix="def-",
        )
        self.definitions[name] = rules[0]

    def register_recursive_definition(
        self,
        name: str,
        equations: Tuple[Tuple[Term, Term], ...],
        scope: str = "definitions",
        signature: Optional[SortSignature] = None,
        precedence: Optional[int] = None,
        rule_classes: Optional[Tuple[RuleClassInput, ...]] = None,
        axiomatic: bool = False,
    ) -> Tuple[Rule, ...]:
        """Define ``name`` by (recursive) equations; rules ``def-<name>.<i>``.

        The kernel checks the definition is structurally recursive; pass
        ``axiomatic=True`` to assert the equations as axioms instead.
        """

        if not equations:
            raise ValueError("Recursive definitions require at least one equation.")
        if name in self.definitions:
            raise ValueError(
                f"Definition name already used by non-recursive definition: {name}"
            )
        existing = self.recursive_definitions.get(name)
        if existing is not None:
            if tuple((r.lhs, r.rhs) for r in existing) != tuple(equations):
                raise ValueError(f"Conflicting recursive definition for name: {name}")
            return existing
        for lhs, rhs in equations:
            if not (isinstance(lhs, Fun) and lhs.symbol == name):
                raise ValueError(
                    f"Recursive definition lhs {lhs} must be an application of {name}."
                )
        rules = self.define(
            name,
            signature,
            [(lhs, rhs, f"{name}.{i}") for i, (lhs, rhs) in enumerate(equations)],
            scope=scope,
            axiomatic=axiomatic,
            precedence=precedence,
            rule_classes=rule_classes,
        )
        for rule in rules:
            if not _decreases(self.engine.config, rule.lhs, rule.rhs):
                raise ValueError(
                    f"Recursive definition equation is not decreasing: {rule.lhs} -> "
                    f"{rule.rhs}; give {name} a higher precedence."
                )
        return rules


def _symbols(term: Term) -> set[str]:
    out: set[str] = set()
    stack = [term]
    while stack:
        current = stack.pop()
        if isinstance(current, Fun):
            out.add(current.symbol)
            stack.extend(current.args)
    return out


def register_int_lemmas(
    engine: Engine,
    depth: int = 12,
    induction_depth: int = 2,
    scope: str = "int-lemmas",
) -> list[str]:
    """Prove and register standard integer-theory lemmas.

    Requires ``nat_theory`` and ``int_theory`` already installed.
    Returns the list of registered lemma names.
    """
    env = get_theorem_environment(engine)
    x = V("il_x", "Int")
    y = V("il_y", "Int")
    z = V("il_z", "Int")
    zadd = fn("zadd")
    zneg = fn("zneg")

    int_scheme = get_induction_scheme(engine, "int")
    if int_scheme is None:
        raise ValueError(
            "int_theory must be installed before calling register_int_lemmas"
        )

    lemmas_defs = [
        ("zadd-assoc", Clause((), eq(zadd(zadd(x, y), z), zadd(x, zadd(y, z)))), x),
        ("zneg-involutive", Clause((), eq(zneg(zneg(x)), x)), x),
    ]

    registered: list[str] = []
    for name, clause, var in lemmas_defs:
        result = prove(
            clause,
            engine,
            depth=depth,
            var=var,
            scheme=int_scheme,
            induction_depth=induction_depth,
        )
        if result.theorem is None:
            raise RuntimeError(f"Failed to prove lemma: {name} ({result.reason})")
        env.register_lemma(Lemma(name, result.theorem))
        env.register_lemma_rewrite(name, scope=scope, orientation="auto")
        registered.append(name)

    env.create_scope(scope)
    env.activate_scope(scope)
    return registered
