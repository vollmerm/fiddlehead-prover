"""``lib.bool``: Boolean lemmas, ``xor``, and induction (case analysis) on
Bool."""

from ..rewrite import InductionScheme
from ..syntax import V, false, fn, true
from ..theory import Theory, TheoryBuilder, parse_statement, signature_engine

LEMMAS = [
    ("and-comm", "and(a, b) = and(b, a)", False),
    ("or-comm", "or(a, b) = or(b, a)", False),
    ("not-not", "not(not(a)) = a", True),
    ("de-morgan-and", "not(and(a, b)) = or(not(a), not(b))", False),
    ("de-morgan-or", "not(or(a, b)) = and(not(a), not(b))", False),
    ("if-same-cond", "if(a, if(a, x, y), z) = if(a, x, z)", True),
    ("and-assoc", "and(and(a, b), c) = and(a, and(b, c))", True),
    ("or-assoc", "or(or(a, b), c) = or(a, or(b, c))", True),
    ("and-or-distrib", "and(a, or(b, c)) = or(and(a, b), and(a, c))", False),
    ("or-and-distrib", "or(a, and(b, c)) = and(or(a, b), or(a, c))", False),
    ("and-not-self", "and(a, not(a)) = false", True),
    ("or-not-self", "or(a, not(a)) = true", True),
    ("implies-refl", "implies(a, a) = true", True),
    ("implies-or", "implies(a, b) = or(not(a), b)", False),
    ("xor-comm", "xor(a, b) = xor(b, a)", False),
    ("xor-self", "xor(a, a) = false", True),
    ("xor-false", "xor(a, false) = a", True),
    ("xor-assoc", "xor(xor(a, b), c) = xor(a, xor(b, c))", False),
]


def bool_lib(name: str = "lib.bool", version: str = "1.1.0") -> Theory:
    """The ``lib.bool`` theory."""

    a, b = V("bool_lib_a", "Bool"), V("bool_lib_b", "Bool")
    xor = fn("xor")
    tb = TheoryBuilder(name, version)
    tb.scheme(InductionScheme("bool", "Bool", (true, false), ()))
    tb.define("xor", (["Bool", "Bool"], "Bool"), [
        (xor(true, b), fn("not")(b), "xor-true"),
        (xor(false, b), b, "xor-false-left"),
    ])
    signatures = signature_engine(tb)
    for lemma_name, text, rewrite in LEMMAS:
        tb.lemma(lemma_name, parse_statement(text, signatures), rewrite=rewrite)
    return tb.build()
