"""``lib.bag``: lists as bags (multisets).

A bag is a list whose order doesn't matter; ``count(x, b)`` (from
``lib.list``) is how many times ``x`` is in it, and ``cons`` adds one.
Definitions: ``remove_one(x, b)`` and ``subbag(b1, b2)`` (every element of
``b1`` is in ``b2`` at least as many times).
"""

from typing import List

from ..syntax import TypeConst, TypeVar, V, cons, eq, fn, if_, nil, true
from ..theory import Theory, TheoryBuilder, signature_engine
from ._lemmas import LemmaRow, add_lemmas

remove_one = fn("remove_one")
subbag = fn("subbag")
and_, member = fn("and"), fn("member")

LEMMAS: List[LemmaRow] = [
    ("count-remove-one-same", "count(x, remove_one(x, b)) = sub(count(x, b), S(0))", True),
    ("count-remove-one-other", "y != x |- count(y, remove_one(x, b)) = count(y, b)", True),
    (
        "length-remove-one",
        "length(remove_one(x, b)) = if(member(x, b), sub(length(b), S(0)), length(b))",
        True,
    ),
    ("subbag-refl", "subbag(b, b) = true", True),
]


def bag_lib(name: str = "lib.bag", version: str = "1.0.0") -> Theory:
    """The ``lib.bag`` theory (needs ``lib.list``)."""

    from .list import list_lib
    from .nat import nat_lib

    a = TypeVar("A")
    lst = TypeConst("List", (a,))
    x, h = V("bag_lib_x"), V("bag_lib_h")
    t, c = V("bag_lib_t", "List"), V("bag_lib_c", "List")
    tb = TheoryBuilder(name, version, depends_on=("lib.list",))
    tb.define("remove_one", ([a, lst], lst), [
        (remove_one(x, nil), nil, "remove-one-nil"),
        (remove_one(x, cons(h, t)), if_(eq(h, x), t, cons(h, remove_one(x, t))), "remove-one-cons"),
    ])
    tb.define("subbag", ([lst, lst], "Bool"), [
        (subbag(nil, c), true, "subbag-nil"),
        (subbag(cons(h, t), c), and_(member(h, c), subbag(t, remove_one(h, c))), "subbag-cons-def"),
    ])
    add_lemmas(tb, LEMMAS, signature_engine(nat_lib(), list_lib(), tb), induction_depth=2)
    return tb.build()
