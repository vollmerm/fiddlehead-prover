from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from fiddlehead import *


def main() -> None:
    reset_var_interner()

    engine = make_engine(rules=builtin_rules())
    install_theory(engine, nat_theory(), activate_scopes=True)
    install_theory(engine, list_theory(), activate_scopes=True)


    xs = V("xs", "List")
    ys = V("ys", "List")

    goal = Clause((), eq(length(append(xs, ys)), add(length(xs), length(ys))))
    list_scheme = get_induction_scheme(engine, "list")
    assert list_scheme is not None

    ok = prove(
        goal,
        engine,
        depth=14,
        var=xs,
        scheme=list_scheme,
        induction_depth=1,
    )
    assert ok
    # The kernel theorem; it depends on no axioms.
    print(ok.theorem)
    assert ok.theorem.axioms == frozenset()
    print(render_proof_trace(ok.trace))


if __name__ == "__main__":
    main()
