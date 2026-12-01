"""``lang.stack``: a stack machine and a verified compiler for IMP expressions.

Instructions (a kernel datatype)::

    Instr ::= push(n) | load(x) | iadd | isub | imul

``step(i, stk, s)`` runs one instruction on a stack (a ``List(Nat)``, top
first) in state ``s``; the arithmetic instructions pop two operands (missing
ones read as ``0``) and push the result. ``run(code, stk, s)`` runs a list of
instructions.

``compile_a(a)`` compiles an arithmetic expression to postfix code. The
correctness theorem, proved by induction on ``a`` with the stack
generalized, is::

    run(compile_a(a), stk, s) = cons(eval_a(a, s), stk)

so running the compiled code from any stack pushes exactly the expression's
value (``compile-correct``). It needs ``run-append``: running ``c1 ++ c2`` is
running ``c1`` then ``c2``.
"""

from ..rewrite import term_vars
from ..syntax import Const, Term, TypeConst, V, add, append, cons, fn, mul, nil, zero
from ..theory import Theory, TheoryBuilder, parse_statement, signature_engine
from ..lib.state import STATE, lookup
from .imp import aminus, anum, aplus, atimes, avar, eval_a

push, load = fn("push"), fn("load")
iadd, isub, imul = Const("iadd"), Const("isub"), Const("imul")
top, pop, step, run, compile_a = fn("top"), fn("pop"), fn("step"), fn("run"), fn("compile_a")
sub = fn("sub")

LEMMAS = [
    ("run-append", "run(append(c1, c2), stk, s) = run(c2, run(c1, stk, s), s)", "c1"),
    ("compile-correct", "run(compile_a(a), stk, s) = cons(eval_a(a, s), stk)", "a"),
]


def stack_theory(name: str = "lang.stack", version: str = "1.0.0") -> Theory:
    """The ``lang.stack`` theory (needs ``lang.imp`` and ``lib.list``)."""

    from .imp import imp_theory

    stack = TypeConst("List", (TypeConst("Nat"),))
    code = TypeConst("List", (TypeConst("Instr"),))
    n, x, h = V("stk_n", "Nat"), V("stk_x", "Nat"), V("stk_h", "Nat")
    t, stk = V("stk_t", "List"), V("stk_stk", "List")
    i, c = V("stk_i", "Instr"), V("stk_c", "List")
    a1, a2 = V("stk_a1", "AExp"), V("stk_a2", "AExp")
    s = V("stk_s", "Map")

    tb = TheoryBuilder(name, version, depends_on=("lang.imp", "lib.list"))
    tb.datatype("Instr", [
        ("push", ["Nat"]),
        ("load", ["Nat"]),
        ("iadd", []),
        ("isub", []),
        ("imul", []),
    ])
    tb.define("top", ([stack], "Nat"), [
        (top(nil), zero, "top-nil"),
        (top(cons(h, t)), h, "top-cons"),
    ], precedence=17)
    tb.define("pop", ([stack], stack), [
        (pop(nil), nil, "pop-nil"),
        (pop(cons(h, t)), t, "pop-cons"),
    ], precedence=17)
    # Operands: the second-from-top is the left one.
    left, right, rest = top(pop(stk)), top(stk), pop(pop(stk))
    tb.define("step", (["Instr", stack, STATE], stack), [
        (step(push(n), stk, s), cons(n, stk), "step-push"),
        (step(load(x), stk, s), cons(lookup(s, x), stk), "step-load"),
        (step(iadd, stk, s), cons(add(left, right), rest), "step-iadd"),
        (step(isub, stk, s), cons(sub(left, right), rest), "step-isub"),
        (step(imul, stk, s), cons(mul(left, right), rest), "step-imul"),
    ], precedence=18)
    tb.define("run", ([code, stack, STATE], stack), [
        (run(nil, stk, s), stk, "run-nil"),
        (run(cons(i, c), stk, s), run(c, step(i, stk, s), s), "run-cons"),
    ], precedence=19)

    def postfix(e1: Term, e2: Term, instr: Term) -> Term:
        return append(compile_a(e1), append(compile_a(e2), cons(instr, nil)))

    tb.define("compile_a", (["AExp"], code), [
        (compile_a(anum(n)), cons(push(n), nil), "compile-anum"),
        (compile_a(avar(x)), cons(load(x), nil), "compile-avar"),
        (compile_a(aplus(a1, a2)), postfix(a1, a2, iadd), "compile-aplus"),
        (compile_a(aminus(a1, a2)), postfix(a1, a2, isub), "compile-aminus"),
        (compile_a(atimes(a1, a2)), postfix(a1, a2, imul), "compile-atimes"),
    ], precedence=20)
    signatures = signature_engine(imp_theory(), tb)
    for lemma_name, text, var_name in LEMMAS:
        clause = parse_statement(text, signatures)
        var = next(v for v in term_vars(clause.goal) if v.name == var_name)
        tb.lemma(lemma_name, clause, var=var, rewrite=True)
    return tb.build()


__all__ = [
    "stack_theory",
    "push", "load", "iadd", "isub", "imul",
    "top", "pop", "step", "run", "compile_a",
]
