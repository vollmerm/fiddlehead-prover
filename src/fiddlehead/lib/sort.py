"""``lib.sort``: sorted lists of numbers, and insertion sort.

Definitions: ``sorted(ns)``, ``insert(n, ns)`` (into a sorted list) and
``isort(ns)``. Lemmas: ``isort`` returns a sorted list with the same
elements (``count`` of every value is unchanged, so it is a permutation).
"""

from typing import List

from ..syntax import S, TypeConst, V, cons, fn, if_, nil, true
from ..theory import Theory, TheoryBuilder, signature_engine
from ..tactics import auto, cases, induct
from ._lemmas import LemmaRow, add_lemmas

sorted_ = fn("sorted")
insert = fn("insert")
isort = fn("isort")
and_, leq = fn("and"), fn("leq")

LEMMAS: List[LemmaRow] = [
    ("length-insert", "length(insert(x, xs)) = S(length(xs))", True, "xs"),
    ("length-isort", "length(isort(xs)) = length(xs)", True),
    ("count-insert", "count(y, insert(x, xs)) = count(y, cons(x, xs))", True, "xs"),
    ("count-isort", "count(y, isort(xs)) = count(y, xs)", True, "xs"),
    ("sorted-cons-insert",
     "sorted(cons(h, t)) = true, leq(h, x) = true |- sorted(cons(h, insert(x, t))) = true", True,
     induct("t", names=["k", "u"], arbitrary=["h"]) >> auto()),
    ("sorted-insert", "sorted(xs) = true |- sorted(insert(x, xs)) = true", True, "xs"),
    ("sorted-isort", "sorted(isort(xs)) = true", True, "xs"),
]


def sort_lib(name: str = "lib.sort", version: str = "1.0.0") -> Theory:
    """The ``lib.sort`` theory (needs ``lib.list`` and ``lib.bool``)."""

    from .list import list_lib
    from .nat import nat_lib

    nat_list = TypeConst("List", (TypeConst("Nat"),))
    x, h, k = V("sort_lib_x", "Nat"), V("sort_lib_h", "Nat"), V("sort_lib_k", "Nat")
    t = V("sort_lib_t", "List")
    tb = TheoryBuilder(name, version, depends_on=("lib.list", "lib.bool"))
    tb.define("sorted", ([nat_list], "Bool"), [
        (sorted_(nil), true, "sorted-nil"),
        (sorted_(cons(h, nil)), true, "sorted-one"),
        (sorted_(cons(h, cons(k, t))), and_(leq(h, k), sorted_(cons(k, t))), "sorted-cons-cons"),
    ])
    tb.define("insert", (["Nat", nat_list], nat_list), [
        (insert(x, nil), cons(x, nil), "insert-nil"),
        (insert(x, cons(h, t)), if_(leq(x, h), cons(x, cons(h, t)), cons(h, insert(x, t))), "insert-cons"),
    ])
    tb.define("isort", ([nat_list], nat_list), [
        (isort(nil), nil, "isort-nil"),
        (isort(cons(h, t)), insert(h, isort(t)), "isort-cons"),
    ])
    add_lemmas(tb, LEMMAS, signature_engine(nat_lib(), list_lib(), tb), induction_depth=2)
    return tb.build()
