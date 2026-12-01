"""
Hoare logic for IMP, step by step (the companion to docs/hoare-logic-tutorial.md).

Everything here is built on the library's definitional IMP semantics, so
every theorem is kernel-checked and depends on no axioms:

1. running programs with the fuel-indexed semantics
2. a triple built by hand from the Hoare rules
3. the same triple, and loops, with verify()
4. a fact about the semantics, proved by induction on fuel (automatically
   and in a ProofSession)
5. determinism, derived from fuel monotonicity
6. what a failed verification looks like
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from fiddlehead import *
from fiddlehead.hoare import HoareError, hoare_logic
from fiddlehead.lang.assertions import aand, abool, aeq, aleq, anot
from fiddlehead.lang.imp import (
    anum, aplus, assign, avar, bfalse, ble, cif, cwhile, determinism, exec_, seq,
)
from fiddlehead.lib import install_library
from fiddlehead.vcg import verify


def num(k):
    term = zero
    for _ in range(k):
        term = S(term)
    return term


def axioms(triple_or_thm):
    thm = getattr(triple_or_thm, "theorem", triple_or_thm)
    return sorted(thm.axioms) or "none"


def main() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.assn")
    hl = hoare_logic(engine)

    x = num(0)  # program variables are numbered
    one, two, three = anum(num(1)), anum(num(2)), anum(num(3))

    # x := 1; if x <= 1 then x := 2 else x := 3
    program = seq(assign(x, one), cif(ble(avar(x), one), assign(x, two), assign(x, three)))

    print("=== 1. Running a program ===")
    start = fn("put")(Const("empty"), x, zero)
    print("exec(5, program, {x: 0}) =", normalize(exec_(num(5), program, start), engine))
    print("exec(1, program, {x: 0}) =", normalize(exec_(num(1), program, start), engine))

    print("\n=== 2. {x = 0} program {x = 2}, by hand ===")
    pre, post = aeq(avar(x), anum(zero)), aeq(avar(x), two)
    middle = aeq(avar(x), one)  # what holds between the two commands
    cond = ble(avar(x), one)
    # Each branch: the assignment rule, then strengthen its precondition.
    then = hl.consequence(hl.assign(post, x, two), pre=aand(middle, abool(cond)))
    orelse = hl.consequence(hl.assign(post, x, three), pre=aand(middle, anot(abool(cond))))
    branch = hl.if_(cond, middle, then, orelse)
    first = hl.assign(middle, x, one)
    triple = hl.consequence(hl.seq(first, branch), pre=pre)
    print(f"{triple}\n  axioms: {axioms(triple)}")

    print("\n=== 3. The same triple, and loops, with verify() ===")
    triple = verify(engine, pre, program, post)
    print(f"{{x = 0}} program {{x = 2}}  axioms: {axioms(triple)}")

    p = V("P", "Assn")
    loop = cwhile(bfalse, assign(x, aplus(avar(x), one)))
    triple = verify(engine, p, loop, p, {loop: p})
    print(f"{{P}} while false do x := x + 1 {{P}}  axioms: {axioms(triple)}")

    loop = cwhile(ble(avar(x), anum(zero)), assign(x, aplus(avar(x), one)))
    triple = verify(engine, pre, loop, aeq(avar(x), one), {loop: aleq(avar(x), one)})
    print(f"{{x = 0}} while x <= 0 do x := x + 1 {{x = 1}}  axioms: {axioms(triple)}")

    print("\n=== 4. A loop whose body is skip never changes the state ===")
    n = V("n", "Nat")
    goal = parse(
        "halts(n, cwhile(b, skip), s) = true |- exec_s(n, cwhile(b, skip), s) = s",
        engine,
        vars={"n": n},
    )
    result = prove(goal, engine, var=n)
    print(f"by prove(..., var=n): {bool(result)}  axioms: {axioms(result.theorem)}")

    session = ProofSession(goal, engine)
    session.induct(n)
    session.simp()  # base case: halts(0, ...) = false contradicts H0
    session.simp()  # step case: unfold exec_s and halts at S(n_S_0)
    session.cases(V("n_S_0", "Nat"))  # exec_s(n_S_0, skip, s) needs n_S_0's shape
    session.simp()
    session.simp()
    print(f"by ProofSession: {session.qed()}  axioms: {axioms(session.theorem)}")

    print("\n=== 5. Determinism ===")
    thm = determinism(engine)
    print(f"{thm}\n  axioms: {axioms(thm)}")

    print("\n=== 6. A wrong specification is rejected ===")
    try:
        verify(engine, pre, program, aeq(avar(x), three))
    except HoareError as exc:
        print("\n".join(str(exc).splitlines()[:8]))


if __name__ == "__main__":
    main()
