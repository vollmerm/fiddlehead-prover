"""
Declaring functions, reading failed proofs, and finishing them.

This example shows the declaration and diagnostics workflow:
- parse() writes goals as text, with variable sorts inferred
- define() / lemma() declare functions and prove lemmas in one call
- a false conjecture gets a counterexample
- a stuck proof gets a report with the stuck induction step and lemma ideas
- speculate=1 proves the suggested lemma and finishes the proof
- ProofSession tactics: induct(arbitrary=...), have(...), undo(), show()
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from fiddlehead import *
from fiddlehead.prover import TypeVar


def main() -> None:
    reset_var_interner()
    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory())
    install_theory(engine, list_theory())

    lst = TypeConst("List", (TypeVar("A"),))
    h, t, acc = V("h"), V("t", "List"), V("acc", "List")
    rev, itrev = fn("rev"), fn("itrev")

    # Definitions are checked by the kernel; precedences are chosen for us.
    define(engine, "rev", ([lst], lst), [
        (rev(nil), nil),
        (rev(cons(h, t)), append(rev(t), cons(h, nil))),
    ])
    define(engine, "itrev", ([lst, lst], lst), [
        (itrev(nil, acc), acc),
        (itrev(cons(h, t), acc), itrev(t, cons(h, acc))),
    ])

    print("=== A false conjecture ===")
    result = prove(parse("rev(xs) = xs", engine), engine, auto_induction=True)
    print(render_failure(result).splitlines()[0])
    assert result.counterexample is not None

    print("\n=== A stuck proof ===")
    result = prove(parse("rev(rev(xs)) = xs", engine), engine, auto_induction=True)
    assert not result
    print(render_failure(result))
    assert result.suggestions

    print("\n=== Speculation proves the suggested lemma and finishes ===")
    result = prove(parse("rev(rev(xs)) = xs", engine), engine, auto_induction=True, speculate=1)
    assert result
    print(result.theorem, "using", [str(lem) for lem in result.lemmas])
    assert result.theorem.axioms == frozenset()

    print("\n=== Lemmas and an accumulator proof in a session ===")
    lemma(engine, "app-nil", "append(xs, nil) = xs")
    lemma(engine, "app-assoc", "append(append(xs, ys), zs) = append(xs, append(ys, zs))")
    session = ProofSession(parse("itrev(xs, acc) = append(rev(xs), acc)", engine), engine)
    # The IH must hold for every accumulator, so generalize it.
    session.induct(V("xs", "List"), arbitrary=[acc])
    print(session.show())
    while session.goals:
        session.simp()
    assert session.qed()
    print("Proved:", session.theorem)
    assert session.theorem.axioms == frozenset()


if __name__ == "__main__":
    main()
