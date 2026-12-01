# Hoare logic tutorial for IMP programs

This tutorial walks through proving small imperative programs correct with
Fiddlehead. It follows the example script

- `examples/prove_hoare_while.py`

and uses the library described in [library.md](library.md). The headline
theorem is

```text
{x = 0}  x := 1; if x <= 1 then x := 2 else x := 3  {x = 2}
```

Every theorem in this tutorial is checked by the kernel and depends on **no
axioms**. The language, its semantics, the assertion language, and the Hoare
rules are all ordinary definitions and proved theorems.

---

## What you will learn

1. How IMP programs, states, and assertions are represented as terms.
2. How a fuel-indexed semantics lets the kernel accept "run this program" as
   a definition.
3. What a Hoare triple means as a kernel theorem.
4. How to build a triple by hand from the Hoare rules.
5. How `verify` does the same automatically, including for loops.
6. How to prove facts about the semantics directly, by induction on fuel.

---

## 1. Setup

```python
from fiddlehead import *
from fiddlehead.hoare import hoare_logic
from fiddlehead.lib import install_library
from fiddlehead.vcg import verify

engine = make_engine(rules=builtin_rules())
install_library(engine, "lang.assn")
hl = hoare_logic(engine)
```

`install_library` installs `lang.assn` and everything it depends on
(`lib.nat`, `lib.bool`, `lib.state`, `lang.imp`). Each library lemma is proved
by the prover during installation. `hoare_logic(engine)` gives the Hoare rules
for this engine.

---

## 2. Programs and states

IMP syntax is three datatypes:

```text
AExp ::= anum(n) | avar(x) | aplus(a, a) | aminus(a, a) | atimes(a, a)
BExp ::= btrue | bfalse | bnot(b) | band(b, b) | ble(a, a) | beq(a, a)
Com  ::= skip | assign(x, a) | seq(c, c) | cif(b, c, c) | cwhile(b, c)
```

They have the usual notation (see [notation.md](notation.md)), so programs
are written as text:

```python
(x,) = declare_program_variables(engine, "x")
program = parse_term("x := 1; if x <= 1 then x := 2 else x := 3 end", engine)
pretty(program, engine)    # prints it back the same way
```

In the kernel, program variables are numbers: `avar(0)` is the first
variable, `avar(S(0))` the second, and so on. The engine remembers their
names: `declare_program_variables` numbers them in order, and a name a
program assigns to is declared automatically. A state is a map from
variable numbers to values, built from `empty` and `put(s, x, v)`.
`lookup(s, x)` reads a variable and defaults to `0`.

---

## 3. Running programs: fuel

A `while` loop may run forever, so "the state after running `c`" is not a
total function. The kernel only accepts definitions that are structurally
recursive (and therefore total). IMP's semantics therefore takes an extra
argument, **fuel**, which bounds the number of steps:

- `exec_s(n, c, s)` is the state after running `c` from `s` with `n` fuel
- `halts(n, c, s)` is `true` if `n` was enough fuel for `c` to finish

Both recurse on `n`, so the kernel accepts them as definitions. For example,
the `while` equations are

```text
exec_s(S(n), cwhile(b, c), s) = if(eval_b(b, s), exec_s(n, cwhile(b, c), exec_s(n, c, s)), s)
halts(S(n), cwhile(b, c), s)  = if(eval_b(b, s), and(halts(n, c, s), halts(n, cwhile(b, c), exec_s(n, c, s))), true)
```

`exec(n, c, s)` packages the two as an option:

```python
run = parse_term("exec(5, x := 1; if x <= 1 then x := 2 else x := 3 end, put(empty, 0, 0))", engine)
pretty(normalize(run, engine), engine)   # some(put(put(put(empty, 0, 0), 0, 1), 0, 2))
# With fuel 1 instead of 5 the result is none: one step is not enough.
```

Two facts make fuel harmless. They are proved in `lang.imp`:

- **monotonicity** (`exec-mono`): extra fuel does not change a run that
  already finished;
- **determinism** (`determinism(engine)`): two finished runs of the same
  program from the same state end in the same state, whatever their fuel.

---

## 4. Assertions and triples

Pre- and postconditions are terms of the assertion datatype `Assn`:

```text
Assn ::= atrue | afalse | aand(A, A) | anot(A) | aimp(A, A)
       | abool(b) | aleq(a, a) | aeq(a, a)
```

In notation they are written `x = 0`, `x <= y /\ ~(y = 0)`, `P ==> Q`, and
so on; parse one with `parse_term(text, engine, sort="Assn")`. `holds(A, s)`
evaluates an assertion in a state. Names that are not program variables are
*logical* variables, which stand for arbitrary values: in `x = a`, `x` is
the program variable and `a` any number.

A triple `{P} c {Q}` is the kernel theorem

```text
halts(n, c, s) = true, holds(P, s) = true |- holds(Q, exec_s(n, c, s)) = true
```

for arbitrary fuel `n` and state `s`. This is **partial correctness**: if `c`
finishes from a state satisfying `P`, the final state satisfies `Q`. The
`Triple` class holds `pre`, `cmd`, `post`, and this theorem, and it refuses a
theorem with a different conclusion or extra hypotheses.

---

## 5. The Hoare rules

Each rule is a theorem proved once per engine and then reused. Applying a
rule instantiates that theorem and plugs in the premise triples with the
kernel's `cut`, so a rule cannot be misapplied: a bad application fails, it
does not produce a wrong triple.

```python
hl.skip(Q)                          # {Q} skip {Q}
hl.assign(Q, x, a)                  # {subst_assn(Q, x, a)} x := a {Q}
hl.seq(t1, t2)                      # {P} c1 {Q}, {Q} c2 {R}  ==>  {P} c1; c2 {R}
hl.if_(b, P, t_then, t_else)        # {P /\ b} c1 {Q}, {P /\ ~b} c2 {Q}  ==>  {P} if b c1 c2 {Q}
hl.while_(b, t_body)                # {I /\ b} c {I}  ==>  {I} while b c {I /\ ~b}
hl.consequence(t, pre=P2, post=Q2)  # proves P2 ==> P and Q ==> Q2
```

The assignment rule's precondition is `subst_assn(Q, x, a)`: `Q` with the
expression `a` substituted for the variable `x`. It is correct because of
the substitution lemma `holds-subst` in `lang.assn`:

```text
holds(subst_assn(A, x, a), s) = holds(A, put(s, x, eval_a(a, s)))
```

`consequence` calls the prover to establish the implications between
assertions (the *verification conditions*).

---

## 6. The headline triple, by hand

Work backwards from the postcondition `x = 2`. Between the two commands,
`x = 1` holds:

```python
def assn(text):
    return parse_term(text, engine, sort="Assn")

def aexp(text):
    return parse_term(text, engine, sort="AExp")

pre, post = assn("x = 0"), assn("x = 2")
middle = assn("x = 1")
cond = parse_term("x <= 1", engine, sort="BExp")
```

Each branch of the `if` is an assignment. The assignment rule gives a
precondition of its own, which `consequence` strengthens to what `if_`
expects:

```python
then = hl.consequence(hl.assign(post, x, aexp("2")), pre=assn("x = 1 /\\ abool(x <= 1)"))
orelse = hl.consequence(hl.assign(post, x, aexp("3")), pre=assn("x = 1 /\\ ~abool(x <= 1)"))
branch = hl.if_(cond, middle, then, orelse)
```

(`abool(b)` turns the IMP condition `b` into an assertion.)

The `else` branch needs `x = 1 /\ ~(x <= 1) ==> 3 = 2`. Its premise is
contradictory, and the prover finds that.

Finally the first assignment, sequencing, and the precondition:

```python
first = hl.assign(middle, x, aexp("1"))
triple = hl.consequence(hl.seq(first, branch), pre=pre)
assert triple.theorem.axioms == frozenset()
hl.show(triple)   # {x = 0} x := 1; if x <= 1 then x := 2 else x := 3 end {x = 2}
```

---

## 7. The same, automatically: `verify`

`verify(engine, pre, cmd, post, invariants)` does the backwards reasoning
itself. It computes weakest preconditions, proves the verification
conditions, and assembles the triple:

```python
triple = verify(engine, "{x = 0} x := 1; if x <= 1 then x := 2 else x := 3 end {x = 2}")
```

Each part can also be given separately, as text or as a term:
`verify(engine, "x = 0", program, "x = 2")`.

Loops need an **invariant**: an assertion that holds before the loop and is
preserved by the body. `invariants` lists one per loop, in the order the
loops appear in the program:

```python
verify(engine, "{x = 0} while x <= 0 do x := x + 1 end {x = 1}", invariants=["x <= 1"])
```

For this loop `verify` proves three conditions:

1. `x = 0 ==> x <= 1` (the invariant holds initially)
2. `x <= 1 /\ x <= 0 ==> x + 1 <= 1` (the body preserves it)
3. `x <= 1 /\ ~(x <= 0) ==> x = 1` (on exit, the postcondition holds)

The third needs case analysis on the value of `x`, which the prover does on
its own.

Larger programs work the same way. `examples/verify_imp_programs.py`
verifies multiplication by repeated addition, the sum `1 + ... + b`, and
division by repeated subtraction (`a = q * b + r` with `r < b`), e.g.

```python
verify(engine, "{true} r := 0; i := 0; while i != b do r := r + a; i := i + 1 end {r = a * b}",
       invariants=["r = i * a"])
```

---

## 8. When verification fails

If a condition cannot be proved, `verify` raises `HoareError`. With the
postcondition `x = 3`:

```text
Could not prove the verification condition
  x = 0  ==>  (abool(1 <= 1) ==> 2 = 3) /\ (~abool(1 <= 1) ==> 3 = 3)
It is false when x = 0.
```

The condition is shown with the assignments' substitutions carried out:
after `x := 1`, the `if` takes its first branch (`1 <= 1`), and then
`x := 2` would need `2 = 3`. The counterexample is a starting state from
which the program ends in a state that violates the postcondition. The
prover's full report (stuck goals, suggested lemmas) follows.

---

## 9. Proving facts about the semantics

Not every property is a triple. Facts about `exec_s` itself are proved by
induction on fuel. For example, a loop whose body is `skip` never changes
the state:

```python
goal = parse("halts(n, cwhile(b, skip), s) = true |- exec_s(n, cwhile(b, skip), s) = s", engine)
prove(goal, engine)   # finds the induction on n itself
```

The same proof can be done step by step with a `ProofSession`:

```python
from fiddlehead.tactics import all_goals, auto

session = ProofSession(goal, engine)
session.induct("n", names=["k"])  # cases n = 0 and n = S(k)
session.simp()                    # base case: halts(0, ...) = false contradicts H.0
session.simp()                    # step case: unfold exec_s and halts at S(k)
session.cases("k", names=["m"])   # exec_s(k, skip, s) needs the shape of k
session.run(all_goals(auto()))    # the automatic prover finishes both cases
session.qed()
```

`session.show()` prints the current goal at any point. The step case's
induction hypothesis is generalized over `b` and `s`, so it applies to the
state after the loop body as well as the starting state. `cases` keeps it,
with `k` replaced by `S(m)`.

A tactic that fails, or would change nothing, raises `TacticError` and
leaves the session as it was. `session.auto()` alone, right after `induct`,
also proves each case.

---

## 10. Run the example

```bash
python examples/prove_hoare_while.py
```

Every section prints `axioms: none`.
