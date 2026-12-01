"""``lib.bool``: Boolean lemmas, and induction (case analysis) on Bool."""

from ..rewrite import InductionScheme
from ..syntax import false, true
from ..theory import Theory, TheoryBuilder, parse_statement, signature_engine

LEMMAS = [
    ("and-comm", "and(a, b) = and(b, a)", False),
    ("or-comm", "or(a, b) = or(b, a)", False),
    ("not-not", "not(not(a)) = a", True),
    ("de-morgan-and", "not(and(a, b)) = or(not(a), not(b))", False),
    ("de-morgan-or", "not(or(a, b)) = and(not(a), not(b))", False),
    ("if-same-cond", "if(a, if(a, x, y), z) = if(a, x, z)", True),
]


def bool_lib(name: str = "lib.bool", version: str = "1.0.0") -> Theory:
    """The ``lib.bool`` theory."""

    tb = TheoryBuilder(name, version)
    tb.scheme(InductionScheme("bool", "Bool", (true, false), ()))
    signatures = signature_engine()
    for lemma_name, text, rewrite in LEMMAS:
        tb.lemma(lemma_name, parse_statement(text, signatures), rewrite=rewrite)
    return tb.build()
