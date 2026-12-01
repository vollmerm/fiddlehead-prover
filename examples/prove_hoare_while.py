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
from fiddlehead.lang.imp import determinism
from fiddlehead.lib import install_library
from fiddlehead.tactics import all_goals, auto
from fiddlehead.vcg import verify


def axioms(triple_or_thm):
    thm = getattr(triple_or_thm, "theorem", triple_or_thm)
    return sorted(thm.axioms) or "none"


def main() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.assn")
    hl = hoare_logic(engine)

    def assn(text):
        return parse_term(text, engine, sort="Assn")

    def aexp(text):
        return parse_term(text, engine, sort="AExp")

    (x,) = declare_program_variables(engine, "x")  # x is program variable 0
    program = parse_term("x := 1; if x <= 1 then x := 2 else x := 3 end", engine)

    print("=== 1. Running a program ===")
    for fuel in (5, 1):
        run = parse_term(f"exec({fuel}, x := 1; if x <= 1 then x := 2 else x := 3 end, put(empty, 0, 0))", engine)
        print(f"{pretty(run, engine)}\n  = {pretty(normalize(run, engine), engine)}")

    print("\n=== 2. {x = 0} program {x = 2}, by hand ===")
    pre, post = assn("x = 0"), assn("x = 2")
    middle = assn("x = 1")  # what holds between the two commands
    cond = parse_term("x <= 1", engine, sort="BExp")
    # Each branch: the assignment rule, then strengthen its precondition.
    then = hl.consequence(hl.assign(post, x, aexp("2")), pre=assn("x = 1 /\\ abool(x <= 1)"))
    orelse = hl.consequence(hl.assign(post, x, aexp("3")), pre=assn("x = 1 /\\ ~abool(x <= 1)"))
    branch = hl.if_(cond, middle, then, orelse)
    first = hl.assign(middle, x, aexp("1"))
    triple = hl.consequence(hl.seq(first, branch), pre=pre)
    print(f"{hl.show(triple)}\n  axioms: {axioms(triple)}")

    print("\n=== 3. The same triple, and loops, with verify() ===")
    triple = verify(engine, "x = 0", program, "x = 2")
    print(f"{hl.show(triple)}  axioms: {axioms(triple)}")

    triple = verify(engine, "{P} while false do x := x + 1 end {P}", invariants=["P"])
    print(f"{hl.show(triple)}  axioms: {axioms(triple)}")

    triple = verify(engine, "{x = 0} while x <= 0 do x := x + 1 end {x = 1}", invariants=["x <= 1"])
    print(f"{hl.show(triple)}  axioms: {axioms(triple)}")

    print("\n=== 4. A loop whose body is skip never changes the state ===")
    goal = parse("halts(n, cwhile(b, skip), s) = true |- exec_s(n, cwhile(b, skip), s) = s", engine)
    result = prove(goal, engine)  # picks induction on n itself
    print(f"by prove: {bool(result)}  axioms: {axioms(result.theorem)}")

    session = ProofSession(goal, engine)
    session.induct("n", names=["k"])
    session.simp()  # base case: halts(0, ...) = false contradicts H.0
    session.simp()  # step case: unfold exec_s and halts at S(k)
    session.cases("k", names=["m"])  # exec_s(k, skip, s) needs the shape of k
    session.run(all_goals(auto()))
    print(f"by ProofSession: {session.qed()}  axioms: {axioms(session.theorem)}")

    print("\n=== 5. Determinism ===")
    thm = determinism(engine)
    print(f"{pretty_theorem(thm, engine)}\n  axioms: {axioms(thm)}")

    print("\n=== 6. A wrong specification is rejected ===")
    try:
        verify(engine, "x = 0", program, "x = 3")
    except HoareError as exc:
        print("\n".join(str(exc).splitlines()[:8]))


if __name__ == "__main__":
    main()
