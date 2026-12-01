"""
Verifying small imperative programs with Hoare logic.

Everything here is kernel-checked and axiom-free:
- lang.imp defines the IMP language and a fuel-indexed semantics as
  ordinary structural definitions (no rule asserts how programs run);
- the Hoare rules are derived rules: each is a generic kernel theorem,
  proved once, and applying it is kernel instantiation and cut;
- verify() computes weakest preconditions, proves the verification
  conditions with the prover, and assembles the triple.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from fiddlehead import *
from fiddlehead.hoare import HoareError
from fiddlehead.lang.assertions import aand, aeq, aleq, anot, atrue
from fiddlehead.lang.imp import (
    aminus, anum, aplus, assign, atimes, avar, beq, ble, bnot, cif, cwhile, exec_, seq,
)
from fiddlehead.lib import install_library
from fiddlehead.vcg import verify


def num(k):
    term = zero
    for _ in range(k):
        term = S(term)
    return term


def main() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.assn")

    x, y, t = num(0), num(1), num(2)  # program variables are numbered
    a, b = V("a", "Nat"), V("b", "Nat")  # logical variables

    print("=== Running a program (fuel-indexed semantics) ===")
    program = seq(assign(x, anum(num(3))), assign(y, aplus(avar(x), avar(x))))
    print(normalize(exec_(num(5), program, Const("empty")), engine))

    print("\n=== Swap ===")
    swap = seq(assign(t, avar(x)), seq(assign(x, avar(y)), assign(y, avar(t))))
    triple = verify(
        engine,
        aand(aeq(avar(x), anum(a)), aeq(avar(y), anum(b))),
        swap,
        aand(aeq(avar(x), anum(b)), aeq(avar(y), anum(a))),
    )
    print(triple.theorem)
    assert triple.theorem.axioms == frozenset()

    print("\n=== Maximum (if) ===")
    maximum = cif(ble(avar(x), avar(y)), assign(t, avar(y)), assign(t, avar(x)))
    triple = verify(engine, atrue, maximum, aand(aleq(avar(x), avar(t)), aleq(avar(y), avar(t))))
    print(f"{{true}} max {{x <= t /\\ y <= t}}  axioms: {sorted(triple.theorem.axioms) or 'none'}")
    assert triple.theorem.axioms == frozenset()

    print("\n=== Counting loop (while, with an invariant) ===")
    loop = cwhile(bnot(beq(avar(x), anum(a))), assign(x, aplus(avar(x), anum(num(1)))))
    count = seq(assign(x, anum(zero)), loop)
    triple = verify(engine, atrue, count, aeq(avar(x), anum(a)), {loop: atrue})
    print(f"{{true}} x := 0; while x != a do x := x + 1 {{x = a}}  axioms: {sorted(triple.theorem.axioms) or 'none'}")
    assert triple.theorem.axioms == frozenset()

    r, i, q = num(2), num(3), num(4)
    one = anum(num(1))

    print("\n=== Multiplication by repeated addition ===")
    loop = cwhile(
        bnot(beq(avar(i), anum(b))),
        seq(assign(r, aplus(avar(r), anum(a))), assign(i, aplus(avar(i), one))),
    )
    program = seq(assign(r, anum(zero)), seq(assign(i, anum(zero)), loop))
    invariant = aeq(avar(r), atimes(avar(i), anum(a)))
    triple = verify(engine, atrue, program, aeq(avar(r), atimes(anum(a), anum(b))), {loop: invariant})
    print(f"{{true}} r := 0; i := 0; while i != b do (r := r + a; i := i + 1) {{r = a * b}}"
          f"  axioms: {sorted(triple.theorem.axioms) or 'none'}")

    print("\n=== Sum of 1..b ===")
    loop = cwhile(
        bnot(beq(avar(i), anum(b))),
        seq(assign(i, aplus(avar(i), one)), assign(r, aplus(avar(r), avar(i)))),
    )
    program = seq(assign(r, anum(zero)), seq(assign(i, anum(zero)), loop))
    invariant = aeq(aplus(avar(r), avar(r)), atimes(avar(i), aplus(avar(i), one)))
    post = aeq(aplus(avar(r), avar(r)), atimes(anum(b), aplus(anum(b), one)))
    triple = verify(engine, atrue, program, post, {loop: invariant})
    print(f"{{true}} r := 0; i := 0; while i != b do (i := i + 1; r := r + i) {{2r = b(b + 1)}}"
          f"  axioms: {sorted(triple.theorem.axioms) or 'none'}")

    print("\n=== Division by repeated subtraction ===")
    loop = cwhile(
        ble(anum(b), avar(r)),
        seq(assign(r, aminus(avar(r), anum(b))), assign(q, aplus(avar(q), one))),
    )
    program = seq(assign(q, anum(zero)), seq(assign(r, anum(a)), loop))
    divides = aeq(anum(a), aplus(atimes(avar(q), anum(b)), avar(r)))
    invariant = aand(aleq(one, anum(b)), divides)
    triple = verify(
        engine, aleq(one, anum(b)), program, aand(divides, anot(aleq(anum(b), avar(r)))), {loop: invariant}
    )
    print(f"{{1 <= b}} q := 0; r := a; while b <= r do (r := r - b; q := q + 1) {{a = q * b + r /\\ r < b}}"
          f"  axioms: {sorted(triple.theorem.axioms) or 'none'}")

    print("\n=== A wrong specification is rejected ===")
    try:
        verify(engine, atrue, maximum, aleq(avar(t), avar(x)))
    except HoareError as exc:
        print(str(exc).splitlines()[0][:120], "...")


if __name__ == "__main__":
    main()
