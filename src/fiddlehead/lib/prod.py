"""``lib.prod``: pairs, and zipping lists.

The datatype ``Prod(A, B)`` has one constructor, ``pair(a, b)``.
Definitions: ``fst``, ``snd``, ``swap``; ``zip(xs, ys)`` (as long as the
shorter list) and ``unzip(ps)`` (a pair of lists).
"""

from typing import List

from ..syntax import TypeConst, TypeVar, V, cons, fn, nil
from ..theory import Theory, TheoryBuilder, signature_engine
from ._lemmas import LemmaRow, add_lemmas

pair = fn("pair")
fst = fn("fst")
snd = fn("snd")
swap = fn("swap")
zip_ = fn("zip")
unzip = fn("unzip")

LEMMAS: List[LemmaRow] = [
    ("swap-swap", "swap(swap(p)) = p", True),
    ("fst-swap", "fst(swap(p)) = snd(p)", True),
    ("snd-swap", "snd(swap(p)) = fst(p)", True),
    ("pair-fst-snd", "pair(fst(p), snd(p)) = p", True),
    ("length-zip", "length(zip(xs, ys)) = min(length(xs), length(ys))", True),
    ("zip-unzip", "zip(fst(unzip(ps)), snd(unzip(ps))) = ps", True),
    ("length-unzip-fst", "length(fst(unzip(ps))) = length(ps)", True),
]


def prod_lib(name: str = "lib.prod", version: str = "1.0.0") -> Theory:
    """The ``lib.prod`` theory (needs ``lib.arith`` and ``core.list``)."""

    from .arith import arith_lib
    from .nat import nat_lib

    a, b = TypeVar("A"), TypeVar("B")
    prod = TypeConst("Prod", (a, b))
    list_a, list_b = TypeConst("List", (a,)), TypeConst("List", (b,))
    list_p = TypeConst("List", (prod,))
    x, y = V("prod_lib_x"), V("prod_lib_y")
    h, t = V("prod_lib_h"), V("prod_lib_t", "List")
    k, u = V("prod_lib_k"), V("prod_lib_u", "List")
    tb = TheoryBuilder(name, version, depends_on=("lib.arith", "core.list"))
    tb.datatype("Prod", [("pair", (a, b))], (a, b))
    tb.define("fst", ([prod], a), [(fst(pair(x, y)), x, "fst-pair")])
    tb.define("snd", ([prod], b), [(snd(pair(x, y)), y, "snd-pair")])
    tb.define("swap", ([prod], TypeConst("Prod", (b, a))), [(swap(pair(x, y)), pair(y, x), "swap-pair")])
    tb.define("zip", ([list_a, list_b], list_p), [
        (zip_(nil, u), nil, "zip-nil"),
        (zip_(cons(h, t), nil), nil, "zip-cons-nil"),
        (zip_(cons(h, t), cons(k, u)), cons(pair(h, k), zip_(t, u)), "zip-cons-cons"),
    ])
    p, ps = V("prod_lib_p"), V("prod_lib_ps", "List")
    tb.define("unzip", ([list_p], TypeConst("Prod", (list_a, list_b))), [
        (unzip(nil), pair(nil, nil), "unzip-nil"),
        (
            unzip(cons(p, ps)),
            pair(cons(fst(p), fst(unzip(ps))), cons(snd(p), snd(unzip(ps)))),
            "unzip-cons",
        ),
    ])
    add_lemmas(tb, LEMMAS, signature_engine(nat_lib(), arith_lib(), tb), induction_depth=2)
    return tb.build()
