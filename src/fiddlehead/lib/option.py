"""``lib.option``: operations on ``Option`` (declared by ``core.map``).

Definitions: ``is_some(o)``, ``is_none(o)``, and ``get_or(o, d)``, the
value in ``o`` or the default ``d``.
"""

from typing import List

from ..syntax import Const, TypeConst, TypeVar, V, fn, false, true
from ..theory import Theory, TheoryBuilder, signature_engine
from ._lemmas import LemmaRow, add_lemmas

is_some = fn("is_some")
is_none = fn("is_none")
get_or = fn("get_or")
some = fn("some")
none = Const("none")

LEMMAS: List[LemmaRow] = [
    ("is-none-not-some", "is_none(o) = not(is_some(o))", True),
    ("get-or-some-is-some", "is_some(o) = true |- some(get_or(o, d)) = o", False),
    ("option-cases", "is_some(o) = false |- o = none", False),
]


def option_lib(name: str = "lib.option", version: str = "1.0.0") -> Theory:
    """The ``lib.option`` theory (needs ``core.map``)."""

    a = TypeVar("V")
    opt = TypeConst("Option", (a,))
    x, d = V("option_lib_x"), V("option_lib_d")
    tb = TheoryBuilder(name, version, depends_on=("core.map",))
    tb.define("is_some", ([opt], "Bool"), [
        (is_some(none), false, "is-some-none"),
        (is_some(some(x)), true, "is-some-some"),
    ])
    tb.define("is_none", ([opt], "Bool"), [
        (is_none(none), true, "is-none-none"),
        (is_none(some(x)), false, "is-none-some"),
    ])
    tb.define("get_or", ([opt, a], a), [
        (get_or(none, d), d, "get-or-none"),
        (get_or(some(x), d), x, "get-or-some"),
    ])
    add_lemmas(tb, LEMMAS, signature_engine(tb))
    return tb.build()
