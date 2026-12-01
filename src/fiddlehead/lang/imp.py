"""``lang.imp``: a small imperative language with a fuel-indexed semantics.

Syntax (kernel datatypes; variables are numbered, states are ``lib.state``
maps)::

    AExp ::= anum(n) | avar(x) | aplus(a, a) | aminus(a, a) | atimes(a, a)
    BExp ::= btrue | bfalse | bnot(b) | band(b, b) | ble(a, a) | beq(a, a)
    Com  ::= skip | assign(x, a) | seq(c, c) | cif(b, c, c) | cwhile(b, c)

Semantics: ``exec_s(n, c, s)`` is the state after running ``c`` from ``s``
with ``n`` units of fuel, and ``halts(n, c, s)`` says whether ``n`` was
enough. Both are structurally recursive on the fuel, so the kernel accepts
them as definitions: no axiom describes how programs run (unlike unfolding
``while`` with an asserted rule). ``exec(n, c, s)`` packages them as an
``Option`` (``some(state)`` or ``none``).

Meta-theorems proved here:

* fuel monotonicity: more fuel does not change a terminating run;
* determinism (:func:`determinism`): two terminating runs (any fuel) end
  in the same state.
"""

from typing import Dict

from ..logic import kernel as K
from ..notation import hole
from ..rewrite import Engine
from ..syntax import Const, Fun, TypeConst, V, Var, add, and_, eq, false, fn, if_, mul, true
from ..theory import Theory, TheoryBuilder, get_theorem_environment, parse_statement, signature_engine
from ..lib.state import STATE, lookup, put

anum, avar, aplus, aminus, atimes = fn("anum"), fn("avar"), fn("aplus"), fn("aminus"), fn("atimes")
btrue, bfalse = Const("btrue"), Const("bfalse")
bnot, band, ble, beq = fn("bnot"), fn("band"), fn("ble"), fn("beq")
skip = Const("skip")
assign, seq, cif, cwhile = fn("assign"), fn("seq"), fn("cif"), fn("cwhile")
eval_a, eval_b = fn("eval_a"), fn("eval_b")
exec_s, halts, exec_ = fn("exec_s"), fn("halts"), fn("exec")
sub, leq = fn("sub"), fn("leq")

LEMMAS = [
    (
        "exec-mono",
        "halts(n, c, s) = true |- exec_s(add(n, k), c, s) = exec_s(n, c, s)",
    ),
    (
        "halts-mono",
        "halts(n, c, s) = true |- halts(add(n, k), c, s) = true",
    ),
]


def imp_theory(name: str = "lang.imp", version: str = "1.0.0") -> Theory:
    """The ``lang.imp`` theory (needs ``lib.state``)."""

    n, x = V("imp_n", "Nat"), V("imp_x", "Nat")
    a1, a2 = V("imp_a1", "AExp"), V("imp_a2", "AExp")
    b1, b2 = V("imp_b1", "BExp"), V("imp_b2", "BExp")
    c1, c2 = V("imp_c1", "Com"), V("imp_c2", "Com")
    s = V("imp_s", "Map")

    tb = TheoryBuilder(name, version, depends_on=("lib.state", "lib.nat"))
    tb.datatype("AExp", [
        ("anum", ["Nat"]),
        ("avar", ["Nat"]),
        ("aplus", ["AExp", "AExp"]),
        ("aminus", ["AExp", "AExp"]),
        ("atimes", ["AExp", "AExp"]),
    ])
    tb.datatype("BExp", [
        ("btrue", []),
        ("bfalse", []),
        ("bnot", ["BExp"]),
        ("band", ["BExp", "BExp"]),
        ("ble", ["AExp", "AExp"]),
        ("beq", ["AExp", "AExp"]),
    ])
    tb.datatype("Com", [
        ("skip", []),
        ("assign", ["Nat", "AExp"]),
        ("seq", ["Com", "Com"]),
        ("cif", ["BExp", "Com", "Com"]),
        ("cwhile", ["BExp", "Com"]),
    ])
    tb.define("eval_a", (["AExp", STATE], "Nat"), [
        (eval_a(anum(n), s), n, "eval-anum"),
        (eval_a(avar(x), s), lookup(s, x), "eval-avar"),
        (eval_a(aplus(a1, a2), s), add(eval_a(a1, s), eval_a(a2, s)), "eval-aplus"),
        (eval_a(aminus(a1, a2), s), sub(eval_a(a1, s), eval_a(a2, s)), "eval-aminus"),
        (eval_a(atimes(a1, a2), s), mul(eval_a(a1, s), eval_a(a2, s)), "eval-atimes"),
    ], precedence=8)
    tb.define("eval_b", (["BExp", STATE], "Bool"), [
        (eval_b(btrue, s), true, "eval-btrue"),
        (eval_b(bfalse, s), false, "eval-bfalse"),
        (eval_b(bnot(b1), s), Fun("not", (eval_b(b1, s),)), "eval-bnot"),
        (eval_b(band(b1, b2), s), and_(eval_b(b1, s), eval_b(b2, s)), "eval-band"),
        (eval_b(ble(a1, a2), s), leq(eval_a(a1, s), eval_a(a2, s)), "eval-ble"),
        (eval_b(beq(a1, a2), s), eq(eval_a(a1, s), eval_a(a2, s)), "eval-beq"),
    ], precedence=9)
    zero = Const("0")
    S = fn("S")
    while_c = cwhile(b1, c1)
    tb.define("exec_s", (["Nat", "Com", STATE], STATE), [
        (exec_s(zero, c1, s), s, "exec-out-of-fuel"),
        (exec_s(S(n), skip, s), s, "exec-skip"),
        (exec_s(S(n), assign(x, a1), s), put(s, x, eval_a(a1, s)), "exec-assign"),
        (exec_s(S(n), seq(c1, c2), s), exec_s(n, c2, exec_s(n, c1, s)), "exec-seq"),
        (
            exec_s(S(n), cif(b1, c1, c2), s),
            if_(eval_b(b1, s), exec_s(n, c1, s), exec_s(n, c2, s)),
            "exec-if",
        ),
        (
            exec_s(S(n), while_c, s),
            if_(eval_b(b1, s), exec_s(n, while_c, exec_s(n, c1, s)), s),
            "exec-while",
        ),
    ], precedence=10)
    tb.define("halts", (["Nat", "Com", STATE], "Bool"), [
        (halts(zero, c1, s), false, "halts-out-of-fuel"),
        (halts(S(n), skip, s), true, "halts-skip"),
        (halts(S(n), assign(x, a1), s), true, "halts-assign"),
        (
            halts(S(n), seq(c1, c2), s),
            and_(halts(n, c1, s), halts(n, c2, exec_s(n, c1, s))),
            "halts-seq",
        ),
        (
            halts(S(n), cif(b1, c1, c2), s),
            if_(eval_b(b1, s), halts(n, c1, s), halts(n, c2, s)),
            "halts-if",
        ),
        (
            halts(S(n), while_c, s),
            if_(
                eval_b(b1, s),
                and_(halts(n, c1, s), halts(n, while_c, exec_s(n, c1, s))),
                true,
            ),
            "halts-while",
        ),
    ], precedence=11)
    option_state = TypeConst("Option", (STATE,))
    tb.define("exec", (["Nat", "Com", STATE], option_state), [
        (
            exec_(n, c1, s),
            if_(halts(n, c1, s), fn("some")(exec_s(n, c1, s)), Const("none")),
            "exec-def",
        ),
    ], precedence=12)
    # Notation: x := x + 1; if x <= y then skip else y := x end; while ...
    tb.coercion("anum", "Nat", "AExp")
    tb.program_variables("avar", "AExp")
    tb.infix("+", "aplus", 65)
    tb.infix("-", "aminus", 65)
    tb.infix("*", "atimes", 70)
    tb.notation("true", "btrue")
    tb.notation("false", "bfalse")
    tb.prefix("~", "bnot", 40, unicode="¬")
    tb.infix("/\\", "band", 35, unicode="∧")
    tb.infix("<=", "ble", 50, "none", unicode="≤")
    tb.infix("=", "beq", 50, "none")
    tb.notation("_ != _", Fun("bnot", (Fun("beq", (hole(0), hole(1))),)), 50, unicode="_ ≠ _")
    tb.notation("_ := _", "assign", 20, program_variables=[0])
    tb.infix(";", "seq", 10, "right")
    tb.notation("if _ then _ else _ end", "cif")
    tb.notation("while _ do _ end", "cwhile")
    signatures = signature_engine(tb)
    fuel = V("n", "Nat")
    for lemma_name, text in LEMMAS:
        clause = parse_statement(text, signatures, vars={"n": fuel})
        tb.lemma(lemma_name, clause, var=fuel, rewrite=True)
    return tb.build()


def determinism(engine: Engine) -> K.Theorem:
    """``halts(n, c, s) = true, halts(m, c, s) = true |-
    exec_s(n, c, s) = exec_s(m, c, s)``: runs that terminate agree, whatever
    the fuel. Derived from fuel monotonicity and commutativity of ``add``
    by kernel rules only."""

    env = get_theorem_environment(engine)
    mono = env.lemmas["exec-mono"].theorem
    comm = env.lemmas["add-comm"].theorem
    logic = engine.logic
    variables: Dict[str, Var] = {v.name: v for v in mono.sequent.free_vars()}
    n, k = variables["n"], variables["k"]
    m = V("m", "Nat")
    first = K.inst(mono, {k: m})  # exec_s(add(n, m), c, s) = exec_s(n, c, s)
    second = K.inst(mono, {n: m, k: n})  # exec_s(add(m, n), c, s) = exec_s(m, c, s)
    comm_vars = sorted(comm.sequent.free_vars(), key=lambda v: v.name)
    swap = K.inst(comm, {comm_vars[0]: n, comm_vars[1]: m})
    if swap.lhs != add(n, m):
        swap = K.inst(comm, {comm_vars[0]: m, comm_vars[1]: n})
        swap = K.sym(swap) if swap.lhs != add(n, m) else swap
    c, s = variables["c"], variables["s"]
    bridge = K.cong(logic, "exec_s", [swap, K.refl(logic, c), K.refl(logic, s)])
    return K.trans(K.sym(first), K.trans(bridge, second))


__all__ = [
    "imp_theory",
    "determinism",
    "anum", "avar", "aplus", "aminus", "atimes",
    "btrue", "bfalse", "bnot", "band", "ble", "beq",
    "skip", "assign", "seq", "cif", "cwhile",
    "eval_a", "eval_b", "exec_s", "halts", "exec_",
]
