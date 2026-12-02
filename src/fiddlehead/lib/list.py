"""``lib.list``: list reversal, indexing, and the standard list lemmas.

Definitions: ``rev`` (naive reverse), ``itrev`` (accumulating reverse),
``nth(xs, n)`` (with a default for out-of-range indices), ``snoc``,
``member(x, xs)``, ``count(x, xs)``, ``take(n, xs)``, ``drop(n, xs)``,
``remove(x, xs)`` (every occurrence) and ``sum(ns)``.
"""

from typing import List

from ..syntax import S, TypeConst, TypeVar, V, append, cons, eq, false, fn, if_, nil, zero
from ..theory import Theory, TheoryBuilder, signature_engine
from ._lemmas import LemmaRow, add_lemmas

rev = fn("rev")
itrev = fn("itrev")
nth = fn("nth")
snoc = fn("snoc")
member = fn("member")
count = fn("count")
take = fn("take")
drop = fn("drop")
remove = fn("remove")
sum_ = fn("sum")
or_, add = fn("or"), fn("add")

LEMMAS: List[LemmaRow] = [
    ("append-nil", "append(xs, nil) = xs", True),
    ("append-assoc", "append(append(xs, ys), zs) = append(xs, append(ys, zs))", True),
    ("length-append", "length(append(xs, ys)) = add(length(xs), length(ys))", True),
    ("snoc-append", "snoc(xs, h) = append(xs, cons(h, nil))", True),
    ("rev-append", "rev(append(xs, ys)) = append(rev(ys), rev(xs))", True),
    ("rev-rev", "rev(rev(xs)) = xs", True),
    ("length-rev", "length(rev(xs)) = length(xs)", True),
    ("itrev-rev", "itrev(xs, ys) = append(rev(xs), ys)", True),
    ("member-append", "member(x, append(xs, ys)) = or(member(x, xs), member(x, ys))", True),
    ("member-rev", "member(x, rev(xs)) = member(x, xs)", True),
    ("count-append", "count(x, append(xs, ys)) = add(count(x, xs), count(x, ys))", True),
    ("count-rev", "count(x, rev(xs)) = count(x, xs)", True),
    ("leq-count-length", "leq(count(x, xs), length(xs)) = true", True),
    ("member-count", "member(x, xs) = not(eq(count(x, xs), 0))", False),
    ("take-drop", "append(take(n, xs), drop(n, xs)) = xs", True, "n"),
    ("length-drop", "length(drop(n, xs)) = sub(length(xs), n)", True, "n"),
    ("member-remove", "member(x, remove(x, xs)) = false", True),
    ("count-remove", "count(x, remove(x, xs)) = 0", True),
    ("sum-append", "sum(append(xs, ys)) = add(sum(xs), sum(ys))", True),
    ("sum-rev", "sum(rev(xs)) = sum(xs)", True),
]


def list_lib(name: str = "lib.list", version: str = "1.1.0") -> Theory:
    """The ``lib.list`` theory (needs ``core.list``, ``lib.nat`` and ``lib.bool``)."""

    a = TypeVar("A")
    lst = TypeConst("List", (a,))
    h, t, ys = V("list_lib_h"), V("list_lib_t", "List"), V("list_lib_ys", "List")
    n, d = V("list_lib_n", "Nat"), V("list_lib_d")
    tb = TheoryBuilder(name, version, depends_on=("core.list", "lib.nat", "lib.bool"))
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
    tb.define("member", ([a, lst], "Bool"), [
        (member(d, nil), false, "member-nil"),
        (member(d, cons(h, t)), or_(eq(h, d), member(d, t)), "member-cons"),
    ], precedence=5)
    tb.define("count", ([a, lst], "Nat"), [
        (count(d, nil), zero, "count-nil"),
        (count(d, cons(h, t)), if_(eq(h, d), S(count(d, t)), count(d, t)), "count-cons"),
    ], precedence=5)
    tb.define("take", (["Nat", lst], lst), [
        (take(zero, ys), nil, "take-zero"),
        (take(S(n), nil), nil, "take-succ-nil"),
        (take(S(n), cons(h, t)), cons(h, take(n, t)), "take-succ-cons"),
    ], precedence=5)
    tb.define("drop", (["Nat", lst], lst), [
        (drop(zero, ys), ys, "drop-zero"),
        (drop(S(n), nil), nil, "drop-succ-nil"),
        (drop(S(n), cons(h, t)), drop(n, t), "drop-succ-cons"),
    ], precedence=5)
    tb.define("remove", ([a, lst], lst), [
        (remove(d, nil), nil, "remove-nil"),
        (remove(d, cons(h, t)), if_(eq(h, d), remove(d, t), cons(h, remove(d, t))), "remove-cons"),
    ], precedence=5)
    nat_list = TypeConst("List", (TypeConst("Nat"),))
    k, u = V("list_lib_k", "Nat"), V("list_lib_u", "List")
    tb.define("sum", ([nat_list], "Nat"), [
        (sum_(nil), zero, "sum-nil"),
        (sum_(cons(k, u)), add(k, sum_(u)), "sum-cons"),
    ], precedence=5)
    from .nat import nat_lib

    add_lemmas(tb, LEMMAS, signature_engine(nat_lib(), tb), induction_depth=2)
    return tb.build()
