"""``lib.arith``: more functions on natural numbers, for exercises.

Definitions (all structural):

* ``min(x, y)``, ``max(x, y)``;
* ``even(n)``, ``odd(n)``, ``double(n)``, ``div2(n)``;
* ``pow(x, n)`` (written ``x ^ n``) and ``fact(n)``.

The lemmas are proved with all of ``lib.nat`` available, including the
normalization of ``mul`` by associativity and commutativity.
"""

from typing import List

from ..syntax import S, V, fn, true, zero
from ..theory import Theory, TheoryBuilder, signature_engine
from ._lemmas import LemmaRow, add_lemmas

min_ = fn("min")
max_ = fn("max")
even = fn("even")
odd = fn("odd")
double = fn("double")
div2 = fn("div2")
pow_ = fn("pow")
fact = fn("fact")
mul, not_ = fn("mul"), fn("not")

# (name, statement, rewrite?[, induction variable])
LEMMAS: List[LemmaRow] = [
    ("min-comm", "min(x, y) = min(y, x)", False),
    ("max-comm", "max(x, y) = max(y, x)", False),
    ("min-self", "min(x, x) = x", True),
    ("max-self", "max(x, x) = x", True),
    ("min-zero-right", "min(x, 0) = 0", True),
    ("max-zero-right", "max(x, 0) = x", True),
    ("leq-min-left", "leq(min(x, y), x) = true", True),
    ("leq-max-left", "leq(x, max(x, y)) = true", True),
    ("min-leq", "leq(x, y) = true |- min(x, y) = x", False),
    ("max-leq", "leq(x, y) = true |- max(x, y) = y", False),
    ("add-min-max", "add(min(x, y), max(x, y)) = add(x, y)", False),
    ("double-add", "double(x) = add(x, x)", False),
    ("even-double", "even(double(x)) = true", True),
    ("odd-double-succ", "odd(S(double(x))) = true", True),
    ("div2-double", "div2(double(x)) = x", True),
    ("even-succ-succ", "even(S(S(x))) = even(x)", True),
    ("pow-one", "pow(S(0), n) = S(0)", True),
    ("pow-add", "pow(x, add(m, n)) = mul(pow(x, m), pow(x, n))", True, "m"),
    ("pow-mul-base", "pow(mul(x, y), n) = mul(pow(x, n), pow(y, n))", True, "n"),
    ("pow-mul", "pow(x, mul(m, n)) = pow(pow(x, m), n)", False, "m"),
]


def arith_lib(name: str = "lib.arith", version: str = "1.0.0") -> Theory:
    """The ``lib.arith`` theory (needs ``lib.nat``)."""

    from .nat import nat_lib

    x, y = V("arith_lib_x", "Nat"), V("arith_lib_y", "Nat")
    tb = TheoryBuilder(name, version, depends_on=("lib.nat",))
    tb.define("min", (["Nat", "Nat"], "Nat"), [
        (min_(zero, y), zero, "min-zero"),
        (min_(S(x), zero), zero, "min-succ-zero"),
        (min_(S(x), S(y)), S(min_(x, y)), "min-succ-succ"),
    ])
    tb.define("max", (["Nat", "Nat"], "Nat"), [
        (max_(zero, y), y, "max-zero"),
        (max_(S(x), zero), S(x), "max-succ-zero"),
        (max_(S(x), S(y)), S(max_(x, y)), "max-succ-succ"),
    ])
    tb.define("even", (["Nat"], "Bool"), [
        (even(zero), true, "even-zero"),
        (even(S(x)), not_(even(x)), "even-succ"),
    ])
    tb.define("odd", (["Nat"], "Bool"), [(odd(x), not_(even(x)), "odd-def")])
    tb.define("double", (["Nat"], "Nat"), [
        (double(zero), zero, "double-zero"),
        (double(S(x)), S(S(double(x))), "double-succ"),
    ])
    tb.define("div2", (["Nat"], "Nat"), [
        (div2(zero), zero, "div2-zero"),
        (div2(S(zero)), zero, "div2-one"),
        (div2(S(S(x))), S(div2(x)), "div2-succ-succ"),
    ])
    tb.define("pow", (["Nat", "Nat"], "Nat"), [
        (pow_(x, zero), S(zero), "pow-zero"),
        (pow_(x, S(y)), mul(x, pow_(x, y)), "pow-succ"),
    ])
    tb.define("fact", (["Nat"], "Nat"), [
        (fact(zero), S(zero), "fact-zero"),
        (fact(S(x)), mul(S(x), fact(x)), "fact-succ"),
    ])
    tb.infix("^", "pow", 75, "right")
    add_lemmas(tb, LEMMAS, signature_engine(nat_lib(), tb), induction_depth=2)
    return tb.build()
