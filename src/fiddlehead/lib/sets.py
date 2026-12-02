"""``lib.set``: lists as finite sets.

A set is a list where only membership (``member`` from ``lib.list``)
matters. Definitions: ``set_add(x, s)`` (adds ``x`` unless it is already
in ``s``), ``union``, ``inter`` and ``subset``.
"""

from typing import List

from ..syntax import TypeConst, TypeVar, V, cons, fn, if_, nil, true
from ..theory import Theory, TheoryBuilder, signature_engine
from ..tactics import auto, cases, induct, try_
from ._lemmas import LemmaRow, add_lemmas

# Splitting on whether two elements are equal, then the prover on each case.
SPLIT_EQ = cases("x = y") >> auto()

set_add = fn("set_add")
union = fn("union")
inter = fn("inter")
subset = fn("subset")
and_, member = fn("and"), fn("member")

LEMMAS: List[LemmaRow] = [
    ("member-set-add", "member(y, set_add(x, s)) = or(eq(x, y), member(y, s))", True, SPLIT_EQ),
    ("member-union", "member(x, union(s, t)) = or(member(x, s), member(x, t))", True),
    ("member-inter", "member(x, inter(s, t)) = and(member(x, s), member(x, t))", True,
     induct("s", names=["a", "r"]) >> try_(cases("a = x")) >> auto()),
    ("subset-cons", "subset(s, t) = true |- subset(s, cons(x, t)) = true", True),
    ("subset-refl", "subset(s, s) = true", True),
    ("subset-member", "subset(s, t) = true, member(x, s) = true |- member(x, t) = true", True,
     induct("s", names=["a", "r"]) >> try_(cases("a = x")) >> auto()),
    ("subset-trans", "subset(s, t) = true, subset(t, u) = true |- subset(s, u) = true", False),
    ("subset-union-left", "subset(s, union(s, t)) = true", True),
]


def set_lib(name: str = "lib.set", version: str = "1.0.0") -> Theory:
    """The ``lib.set`` theory (needs ``lib.list`` and ``lib.bool``)."""

    from .list import list_lib
    from .nat import nat_lib

    a = TypeVar("A")
    lst = TypeConst("List", (a,))
    x, h = V("set_lib_x"), V("set_lib_h")
    t, s = V("set_lib_t", "List"), V("set_lib_s", "List")
    tb = TheoryBuilder(name, version, depends_on=("lib.list", "lib.bool"))
    tb.define("set_add", ([a, lst], lst), [(set_add(x, s), if_(member(x, s), s, cons(x, s)), "set-add-def")])
    tb.define("union", ([lst, lst], lst), [
        (union(nil, s), s, "union-nil"),
        (union(cons(h, t), s), set_add(h, union(t, s)), "union-cons"),
    ])
    tb.define("inter", ([lst, lst], lst), [
        (inter(nil, s), nil, "inter-nil"),
        (inter(cons(h, t), s), if_(member(h, s), cons(h, inter(t, s)), inter(t, s)), "inter-cons"),
    ])
    tb.define("subset", ([lst, lst], "Bool"), [
        (subset(nil, s), true, "subset-nil"),
        (subset(cons(h, t), s), and_(member(h, s), subset(t, s)), "subset-cons-def"),
    ])
    add_lemmas(tb, LEMMAS, signature_engine(nat_lib(), list_lib(), tb), induction_depth=2)
    return tb.build()
