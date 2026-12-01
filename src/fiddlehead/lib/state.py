"""``lib.state``: program states as finite maps from variables to numbers.

A state is a ``Map(Nat, Nat)`` from ``core.map`` (variables are numbered);
``lookup(s, x)`` reads a variable, defaulting to ``0``, and ``put(s, x, v)``
(the map constructor) updates it.
"""

from ..parse import parse_clause
from ..syntax import TypeConst, V, eq, fn, if_, zero, Const
from ..theory import Theory, TheoryBuilder
from ..theory import signature_engine

lookup = fn("lookup")
put = fn("put")
STATE = TypeConst("Map", (TypeConst("Nat"), TypeConst("Nat")))

LEMMAS = [
    ("lookup-put-same", "lookup(put(s, x, v), x) = v", True),
    ("lookup-put-other", "y != x |- lookup(put(s, y, v), x) = lookup(s, x)", True),
    ("put-put-same", "lookup(put(put(s, x, v), x, w), y) = lookup(put(s, x, w), y)", True),
]


def state_lib(name: str = "lib.state", version: str = "1.0.0") -> Theory:
    """The ``lib.state`` theory (needs ``core.map`` and ``lib.nat``)."""

    s, x, y, v = V("st_s", "Map"), V("st_x", "Nat"), V("st_y", "Nat"), V("st_v", "Nat")
    tb = TheoryBuilder(name, version, depends_on=("core.map", "lib.nat"))
    tb.define("lookup", ([STATE, "Nat"], "Nat"), [
        (lookup(Const("empty"), x), zero, "lookup-empty"),
        (lookup(put(s, y, v), x), if_(eq(y, x), v, lookup(s, x)), "lookup-put"),
    ])
    signatures = signature_engine(tb)
    for lemma_name, text, rewrite in LEMMAS:
        tb.lemma(lemma_name, parse_clause(text, signatures), rewrite=rewrite)
    return tb.build()
