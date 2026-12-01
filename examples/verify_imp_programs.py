"""
Verifying small imperative programs with Hoare logic.

Everything here is kernel-checked and axiom-free:
- lang.imp defines the IMP language and a fuel-indexed semantics as
  ordinary structural definitions (no rule asserts how programs run);
- the Hoare rules are derived rules: each is a generic kernel theorem,
  proved once, and applying it is kernel instantiation and cut;
- verify() computes weakest preconditions, proves the verification
  conditions with the prover, and assembles the triple.

Programs and assertions are written in IMP's notation. Names that a program
assigns to (or that are declared with declare_program_variables) are
program variables; other names, like a and b below, are logical variables
that stand for any number.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from fiddlehead import *
from fiddlehead.hoare import HoareError, hoare_logic
from fiddlehead.lib import install_library
from fiddlehead.vcg import verify

PROGRAMS = [
    ("Swap", "{x = a /\\ y = b} t := x; x := y; y := t {x = b /\\ y = a}", []),
    ("Maximum", "{true} if x <= y then t := y else t := x end {x <= t /\\ y <= t}", []),
    ("Counting loop", "{true} x := 0; while x != a do x := x + 1 end {x = a}", ["true"]),
    (
        "Multiplication by repeated addition",
        "{true} r := 0; i := 0; while i != b do r := r + a; i := i + 1 end {r = a * b}",
        ["r = i * a"],
    ),
    (
        "Sum of 1..b",
        "{true} r := 0; i := 0; while i != b do i := i + 1; r := r + i end {r + r = b * (b + 1)}",
        ["r + r = i * (i + 1)"],
    ),
    (
        "Division by repeated subtraction",
        "{1 <= b} q := 0; r := a; while b <= r do r := r - b; q := q + 1 end"
        " {a = q * b + r /\\ ~(b <= r)}",
        ["1 <= b /\\ a = q * b + r"],
    ),
]


def main() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.assn")
    declare_program_variables(engine, "x", "y", "t")
    hl = hoare_logic(engine)

    print("=== Running a program (fuel-indexed semantics) ===")
    run = parse_term("exec(5, x := 3; y := x + x, empty)", engine)
    print(pretty(run, engine), "=", pretty(normalize(run, engine), engine))

    for title, text, invariants in PROGRAMS:
        print(f"\n=== {title} ===")
        triple = verify(engine, text, invariants=invariants)
        print(hl.show(triple))
        print(f"  axioms: {sorted(triple.theorem.axioms) or 'none'}")
        assert triple.theorem.axioms == frozenset()

    print("\n=== A wrong specification is rejected ===")
    try:
        verify(engine, "{true} if x <= y then t := y else t := x end {t <= x}")
    except HoareError as exc:
        print(str(exc).split("\n\n")[0])


if __name__ == "__main__":
    main()
