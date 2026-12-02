"""``lib.nat``: subtraction, order, and the arithmetic lemma library.

Definitions (all kernel-checked, structural):

* ``sub(x, y)``: truncated subtraction (``sub(2, 5) = 0``);
* ``leq(x, y)``, ``lt(x, y)``: the order, as Booleans.

Lemmas are proved by the prover when the theory is installed, so every
theorem built on them is axiom-free. Multiplication gets associativity and
commutativity normalization (justified by the proved lemmas), like ``add``.
"""

from ..syntax import S, V, fn, zero, true, false
from ..theory import Theory, TheoryBuilder, parse_statement, signature_engine

sub = fn("sub")
leq = fn("leq")
lt = fn("lt")

# (name, statement, rewrite?)
LEMMAS = [
    ("mul-zero-right", "mul(x, 0) = 0", True),
    ("mul-succ-right", "mul(x, S(y)) = add(x, mul(x, y))", True),
    ("mul-comm", "mul(x, y) = mul(y, x)", False),
    ("mul-distrib-right", "mul(add(x, y), z) = add(mul(x, z), mul(y, z))", True),
    ("mul-distrib-left", "mul(x, add(y, z)) = add(mul(x, y), mul(x, z))", True),
    ("mul-assoc", "mul(mul(x, y), z) = mul(x, mul(y, z))", False),
    ("sub-zero-left", "sub(0, x) = 0", True),
    ("sub-self", "sub(x, x) = 0", True),
    ("sub-add", "sub(add(x, y), x) = y", True),
    ("leq-refl", "leq(x, x) = true", True),
    ("leq-succ", "leq(x, S(x)) = true", True),
    ("leq-add", "leq(x, add(x, y)) = true", True),
    ("leq-trans", "leq(x, y) = true, leq(y, z) = true |- leq(x, z) = true", False),
    ("leq-antisym", "leq(x, y) = true, leq(y, x) = true |- x = y", False),
    ("leq-sub", "leq(y, x) = true |- add(sub(x, y), y) = x", True),
    ("leq-succ-right", "leq(x, y) = true |- leq(x, S(y)) = true", True),
    ("lt-irrefl", "lt(x, x) = false", True),
    ("lt-leq", "lt(x, y) = true |- leq(x, y) = true", False),
    ("leq-sub-add", "leq(x, y) = true |- add(x, sub(y, x)) = y", False),
    ("sub-sub", "sub(sub(x, y), z) = sub(x, add(y, z))", True),
    # Last: as a conditional rule it changes how later proofs search.
    ("leq-total", "leq(x, y) = false |- leq(y, x) = true", True),
]


def nat_lib(name: str = "lib.nat", version: str = "1.1.0") -> Theory:
    """The ``lib.nat`` theory (needs ``core.nat``)."""

    x, y = V("nat_lib_x", "Nat"), V("nat_lib_y", "Nat")
    tb = TheoryBuilder(name, version, depends_on=("core.nat",))
    tb.define("sub", (["Nat", "Nat"], "Nat"), [
        (sub(x, zero), x, "sub-zero"),
        (sub(zero, S(y)), zero, "sub-zero-succ"),
        (sub(S(x), S(y)), sub(x, y), "sub-succ"),
    ])
    tb.define("leq", (["Nat", "Nat"], "Bool"), [
        (leq(zero, y), true, "leq-zero"),
        (leq(S(x), zero), false, "leq-succ-zero"),
        (leq(S(x), S(y)), leq(x, y), "leq-succ-succ"),
    ])
    tb.define("lt", (["Nat", "Nat"], "Bool"), [(lt(x, y), leq(S(x), y), "lt-def")])
    signatures = signature_engine(tb)
    for lemma_name, text, rewrite in LEMMAS:
        tb.lemma(lemma_name, parse_statement(text, signatures), rewrite=rewrite, induction_depth=2)
    tb.assoc_comm("mul")
    tb.infix("-", "sub", 65)
    tb.infix("<=", "leq", 50, "none", unicode="≤")
    tb.infix("<", "lt", 50, "none")
    return tb.build()
