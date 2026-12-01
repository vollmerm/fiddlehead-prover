"""``lib.list``: list reversal, indexing, and the standard list lemmas.

Definitions: ``rev`` (naive reverse), ``itrev`` (accumulating reverse),
``nth(xs, n)`` (with a default for out-of-range indices), and ``snoc``.
"""

from ..parse import parse_clause
from ..syntax import S, TypeConst, TypeVar, V, append, cons, fn, nil, zero
from ..theory import Theory, TheoryBuilder
from ..theory import signature_engine

rev = fn("rev")
itrev = fn("itrev")
nth = fn("nth")
snoc = fn("snoc")

LEMMAS = [
    ("append-nil", "append(xs, nil) = xs", True),
    ("append-assoc", "append(append(xs, ys), zs) = append(xs, append(ys, zs))", True),
    ("length-append", "length(append(xs, ys)) = add(length(xs), length(ys))", True),
    ("snoc-append", "snoc(xs, h) = append(xs, cons(h, nil))", True),
    ("rev-append", "rev(append(xs, ys)) = append(rev(ys), rev(xs))", True),
    ("rev-rev", "rev(rev(xs)) = xs", True),
    ("length-rev", "length(rev(xs)) = length(xs)", True),
    ("itrev-rev", "itrev(xs, ys) = append(rev(xs), ys)", True),
]


def list_lib(name: str = "lib.list", version: str = "1.0.0") -> Theory:
    """The ``lib.list`` theory (needs ``core.list`` and ``lib.nat``)."""

    a = TypeVar("A")
    lst = TypeConst("List", (a,))
    h, t, ys = V("list_lib_h"), V("list_lib_t", "List"), V("list_lib_ys", "List")
    n, d = V("list_lib_n", "Nat"), V("list_lib_d")
    tb = TheoryBuilder(name, version, depends_on=("core.list", "lib.nat"))
    tb.define("rev", ([lst], lst), [
        (rev(nil), nil, "rev-nil"),
        (rev(cons(h, t)), append(rev(t), cons(h, nil)), "rev-cons"),
    ])
    tb.define("itrev", ([lst, lst], lst), [
        (itrev(nil, ys), ys, "itrev-nil"),
        (itrev(cons(h, t), ys), itrev(t, cons(h, ys)), "itrev-cons"),
    ], precedence=6)
    tb.define("snoc", ([lst, a], lst), [
        (snoc(nil, d), cons(d, nil), "snoc-nil"),
        (snoc(cons(h, t), d), cons(h, snoc(t, d)), "snoc-cons"),
    ], precedence=5)
    tb.define("nth", ([lst, "Nat", a], a), [
        (nth(nil, n, d), d, "nth-nil"),
        (nth(cons(h, t), zero, d), h, "nth-zero"),
        (nth(cons(h, t), S(n), d), nth(t, n, d), "nth-succ"),
    ])
    signatures = signature_engine(tb)
    for lemma_name, text, rewrite in LEMMAS:
        tb.lemma(lemma_name, parse_clause(text, signatures), rewrite=rewrite, induction_depth=2)
    return tb.build()
