"""``lib.map``: partial and total maps.

Partial maps are ``core.map``'s ``Map(K, V)``: ``empty``, ``put(m, k, v)``
and ``get(m, k)``, an ``Option``. Total maps ``TMap(K, V)`` have a default
for every key: ``tempty(d)``, ``tput(m, k, v)`` and ``tget(m, k)``.

Maps are data, so two maps built differently are different terms even
when they agree on every key; the lemmas about updates are stated
pointwise (about what ``get``/``tget`` return). ``lib.state`` is the total
map from variables to numbers with default ``0`` that IMP uses.
"""

from typing import List

from ..syntax import TypeConst, TypeVar, V, eq, fn, if_
from ..theory import Theory, TheoryBuilder, signature_engine
from ._lemmas import LemmaRow, add_lemmas

tempty = fn("tempty")
tput = fn("tput")
tget = fn("tget")
has = fn("has")
get, is_some = fn("get"), fn("is_some")

LEMMAS: List[LemmaRow] = [
    ("get-put-other", "j != k |- get(put(m, j, v), k) = get(m, k)", True),
    ("get-put-shadow", "get(put(put(m, k, v), k, w), j) = get(put(m, k, w), j)", True),
    ("get-put-same", "get(m, k) = some(v) |- get(put(m, k, v), j) = get(m, j)", False),
    (
        "get-put-permute",
        "j != k |- get(put(put(m, j, v), k, w), i) = get(put(put(m, k, w), j, v), i)",
        False,
    ),
    ("has-put", "has(put(m, j, v), k) = or(eq(j, k), has(m, k))", True),
    ("tget-tput-same", "tget(tput(m, k, v), k) = v", True),
    ("tget-tput-other", "j != k |- tget(tput(m, j, v), k) = tget(m, k)", True),
    ("tget-tput-shadow", "tget(tput(tput(m, k, v), k, w), j) = tget(tput(m, k, w), j)", True),
    ("tget-tput-same-value", "tget(tput(m, k, tget(m, k)), j) = tget(m, j)", True),
    (
        "tget-tput-permute",
        "j != k |- tget(tput(tput(m, j, v), k, w), i) = tget(tput(tput(m, k, w), j, v), i)",
        False,
    ),
]


def map_lib(name: str = "lib.map", version: str = "1.0.0") -> Theory:
    """The ``lib.map`` theory (needs ``lib.option`` and ``lib.nat``)."""

    from .option import option_lib

    k, v = TypeVar("K"), TypeVar("V")
    tmap = TypeConst("TMap", (k, v))
    pmap = TypeConst("Map", (k, v))
    m = V("map_lib_m", "TMap")
    j, key, val, d = V("map_lib_j"), V("map_lib_k"), V("map_lib_v"), V("map_lib_d")
    tb = TheoryBuilder(name, version, depends_on=("lib.option", "lib.nat"))
    tb.datatype("TMap", [("tempty", (v,)), ("tput", ("TMap", k, v))], (k, v))
    tb.define("tget", ([tmap, k], v), [
        (tget(tempty(d), key), d, "tget-tempty"),
        (tget(tput(m, j, val), key), if_(eq(j, key), val, tget(m, key)), "tget-tput"),
    ])
    pm = V("map_lib_pm", "Map")
    tb.define("has", ([pmap, k], "Bool"), [(has(pm, key), is_some(get(pm, key)), "has-def")])
    add_lemmas(tb, LEMMAS, signature_engine(option_lib(), tb), induction_depth=2)
    return tb.build()
