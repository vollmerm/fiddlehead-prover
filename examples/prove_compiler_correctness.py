"""
A verified compiler from IMP arithmetic expressions to a stack machine.

lang.stack defines the machine (push, load, iadd, isub, imul) and the
compiler compile_a as kernel definitions, and proves when installed:

    run-append:      run(append(c1, c2), stk, s) = run(c2, run(c1, stk, s), s)
    compile-correct: run(compile_a(a), stk, s) = cons(eval_a(a, s), stk)

Both are axiom-free kernel theorems. A compiler with a bug fails to install.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from fiddlehead import *
from fiddlehead.lang.imp import aminus, anum, atimes, avar, eval_a
from fiddlehead.lang.stack import compile_a, run
from fiddlehead.lib import install_library


def num(k):
    term = zero
    for _ in range(k):
        term = S(term)
    return term


def main() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_library(engine, "lang.stack")
    env = get_theorem_environment(engine)

    print("=== Compiling and running an expression ===")
    expr = aminus(atimes(avar(zero), anum(num(3))), anum(num(2)))  # x * 3 - 2
    state = fn("put")(Const("empty"), zero, num(4))  # x = 4
    print("code:    ", normalize(compile_a(expr), engine))
    print("run:     ", normalize(run(compile_a(expr), nil, state), engine))
    print("eval_a:  ", normalize(eval_a(expr, state), engine))

    print("\n=== Correctness, for every expression, stack, and state ===")
    for name in ("run-append", "compile-correct"):
        thm = env.lemmas[name].theorem
        print(f"{name}: {thm}\n  axioms: {sorted(thm.axioms) or 'none'}")

    print("\n=== A corollary: compiled code agrees with the interpreter ===")
    goal = parse("run(compile_a(a), nil, s) = cons(eval_a(a, s), nil)", engine)
    result = prove(goal, engine)
    print(f"{goal.goal}: {bool(result)}  axioms: {sorted(result.theorem.axioms) or 'none'}")


if __name__ == "__main__":
    main()
