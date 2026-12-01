"""``lang.assn``: a deep-embedded assertion language for IMP.

Assertions are a datatype, so pre- and postconditions are terms the kernel
can reason about::

    Assn ::= atrue | afalse | aand(A, A) | anot(A) | aimp(A, A)
           | abool(b) | aleq(a, a) | aeq(a, a)

``holds(A, s)`` evaluates an assertion in a state. Substitution
``subst_assn(A, x, a)`` replaces program variable ``x`` by expression ``a``
(via ``subst_a``/``subst_b``), and the substitution lemma proved here is the
heart of the assignment rule::

    holds(subst_assn(A, x, a), s) = holds(A, put(s, x, eval_a(a, s)))
"""

from ..notation import hole
from ..rewrite import term_vars
from ..syntax import Const, V, and_, eq, fn, false, if_, implies, not_, true
from ..theory import Theory, TheoryBuilder, parse_statement, signature_engine
from ..lib.state import STATE
from .imp import aminus, anum, aplus, atimes, avar, band, beq, ble, bnot, eval_a, eval_b

atrue, afalse = Const("atrue"), Const("afalse")
aand, anot, aimp = fn("aand"), fn("anot"), fn("aimp")
abool, aleq, aeq = fn("abool"), fn("aleq"), fn("aeq")
holds = fn("holds")
subst_a, subst_b, subst_assn = fn("subst_a"), fn("subst_b"), fn("subst_assn")
leq = fn("leq")

LEMMAS = [
    ("eval-subst-a", "eval_a(subst_a(e, x, a), s) = eval_a(e, put(s, x, eval_a(a, s)))", "e"),
    ("eval-subst-b", "eval_b(subst_b(b, x, a), s) = eval_b(b, put(s, x, eval_a(a, s)))", "b"),
    ("holds-subst", "holds(subst_assn(p, x, a), s) = holds(p, put(s, x, eval_a(a, s)))", "p"),
]


def assertion_theory(name: str = "lang.assn", version: str = "1.0.0") -> Theory:
    """The ``lang.assn`` theory (needs ``lang.imp``)."""

    from .imp import imp_theory

    p, q = V("assn_p", "Assn"), V("assn_q", "Assn")
    b1, b2 = V("assn_b1", "BExp"), V("assn_b2", "BExp")
    a1, a2 = V("assn_a1", "AExp"), V("assn_a2", "AExp")
    x, y, n = V("assn_x", "Nat"), V("assn_y", "Nat"), V("assn_n", "Nat")
    e = V("assn_e", "AExp")
    s = V("assn_s", "Map")

    tb = TheoryBuilder(name, version, depends_on=("lang.imp",))
    tb.datatype("Assn", [
        ("atrue", []),
        ("afalse", []),
        ("aand", ["Assn", "Assn"]),
        ("anot", ["Assn"]),
        ("aimp", ["Assn", "Assn"]),
        ("abool", ["BExp"]),
        ("aleq", ["AExp", "AExp"]),
        ("aeq", ["AExp", "AExp"]),
    ])
    tb.define("holds", (["Assn", STATE], "Bool"), [
        (holds(atrue, s), true, "holds-atrue"),
        (holds(afalse, s), false, "holds-afalse"),
        (holds(aand(p, q), s), and_(holds(p, s), holds(q, s)), "holds-aand"),
        (holds(anot(p), s), not_(holds(p, s)), "holds-anot"),
        (holds(aimp(p, q), s), implies(holds(p, s), holds(q, s)), "holds-aimp"),
        (holds(abool(b1), s), eval_b(b1, s), "holds-abool"),
        (holds(aleq(a1, a2), s), leq(eval_a(a1, s), eval_a(a2, s)), "holds-aleq"),
        (holds(aeq(a1, a2), s), eq(eval_a(a1, s), eval_a(a2, s)), "holds-aeq"),
    ], precedence=13)
    tb.define("subst_a", (["AExp", "Nat", "AExp"], "AExp"), [
        (subst_a(anum(n), x, e), anum(n), "subst-anum"),
        (subst_a(avar(y), x, e), if_(eq(y, x), e, avar(y)), "subst-avar"),
        (subst_a(aplus(a1, a2), x, e), aplus(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-aplus"),
        (subst_a(aminus(a1, a2), x, e), aminus(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-aminus"),
        (subst_a(atimes(a1, a2), x, e), atimes(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-atimes"),
    ], precedence=14)
    tb.define("subst_b", (["BExp", "Nat", "AExp"], "BExp"), [
        (subst_b(Const("btrue"), x, e), Const("btrue"), "subst-btrue"),
        (subst_b(Const("bfalse"), x, e), Const("bfalse"), "subst-bfalse"),
        (subst_b(bnot(b1), x, e), bnot(subst_b(b1, x, e)), "subst-bnot"),
        (subst_b(band(b1, b2), x, e), band(subst_b(b1, x, e), subst_b(b2, x, e)), "subst-band"),
        (subst_b(ble(a1, a2), x, e), ble(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-ble"),
        (subst_b(beq(a1, a2), x, e), beq(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-beq"),
    ], precedence=15)
    tb.define("subst_assn", (["Assn", "Nat", "AExp"], "Assn"), [
        (subst_assn(atrue, x, e), atrue, "subst-atrue"),
        (subst_assn(afalse, x, e), afalse, "subst-afalse"),
        (subst_assn(aand(p, q), x, e), aand(subst_assn(p, x, e), subst_assn(q, x, e)), "subst-aand"),
        (subst_assn(anot(p), x, e), anot(subst_assn(p, x, e)), "subst-anot"),
        (subst_assn(aimp(p, q), x, e), aimp(subst_assn(p, x, e), subst_assn(q, x, e)), "subst-aimp"),
        (subst_assn(abool(b1), x, e), abool(subst_b(b1, x, e)), "subst-abool"),
        (subst_assn(aleq(a1, a2), x, e), aleq(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-aleq"),
        (subst_assn(aeq(a1, a2), x, e), aeq(subst_a(a1, x, e), subst_a(a2, x, e)), "subst-aeq"),
    ], precedence=16)
    # Notation: x <= y /\\ ~(x = 0) ==> y != 0
    tb.notation("true", "atrue")
    tb.notation("false", "afalse")
    tb.prefix("~", "anot", 40, unicode="¬")
    tb.infix("/\\", "aand", 35, unicode="∧")
    tb.infix("==>", "aimp", 25, "right", unicode="⟹")
    tb.infix("<=", "aleq", 50, "none", unicode="≤")
    tb.infix("=", "aeq", 50, "none")
    tb.notation("_ != _", anot(aeq(hole(0), hole(1))), 50, unicode="_ ≠ _")
    signatures = signature_engine(imp_theory(), tb)
    for lemma_name, text, var_name in LEMMAS:
        clause = parse_statement(text, signatures)
        var = next(v for v in term_vars(clause.goal) if v.name == var_name)
        tb.lemma(lemma_name, clause, var=var, rewrite=True)
    return tb.build()


__all__ = [
    "assertion_theory",
    "holds", "subst_a", "subst_b", "subst_assn",
    "atrue", "afalse", "aand", "anot", "aimp", "abool", "aleq", "aeq",
]
