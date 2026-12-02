# The library: theories, IMP, and Hoare logic

`fiddlehead.lib` and `fiddlehead.lang` hold a small library of theories
built entirely from kernel declarations: datatypes, structural definitions,
and lemmas that the prover proves when the theory is installed. **The library
introduces no axioms.** Everything proved with it, including program
correctness, is an axiom-free kernel theorem.

```python
from fiddlehead import *
from fiddlehead.lib import install_library

engine = make_engine(rules=builtin_rules())
install_library(engine, "lib.list", "lang.assn")   # dependencies come first
```

| Library | Contents |
| --- | --- |
| `lib.bool` | `xor`; Boolean lemmas (`not-not`, De Morgan, associativity and distributivity of `and`/`or`, `or-not-self`, `xor-assoc`, ...) and case analysis on `Bool` |
| `lib.nat` | `sub` (truncated), `leq` (`<=`), `lt` (`<`); lemmas: `mul` comm/assoc/distributivity (and AC normalization of `mul`), `sub-add`, `sub-sub`, `leq-refl`, `leq-trans`, `leq-antisym`, `leq-total`, `leq-sub`, `leq-succ-right`, `lt-irrefl`, ... |
| `lib.arith` | `min`, `max`, `even`, `odd`, `double`, `div2`, `pow` (`^`), `fact`; lemmas: `min-comm`, `add-min-max`, `even-double`, `div2-double`, `pow-add`, `pow-mul`, ... |
| `lib.list` | `rev`, `itrev`, `snoc`, `nth`, `member`, `count`, `take`, `drop`, `remove`, `sum`; lemmas: `append-assoc`, `rev-append`, `rev-rev`, `itrev-rev`, `member-append`, `count-append`, `count-rev`, `take-drop`, `leq-count-length`, ... |
| `lib.sort` | `sorted`, `insert`, `isort` (insertion sort on `List(Nat)`); `sorted-isort`, and `count-isort` (sorting is a permutation) |
| `lib.bag` | lists as bags: `remove_one`, `subbag`; `count-remove-one-same`/`-other`, `length-remove-one`, `subbag-refl` |
| `lib.set` | lists as sets: `set_add`, `union`, `inter`, `subset`; `member-union`, `member-inter`, `subset-refl`, `subset-trans`, `subset-member`, ... |
| `lib.option` | `is_some`, `is_none`, `get_or` on `Option` (declared by `core.map`) |
| `lib.prod` | pairs `Prod(A, B)` with `pair`, `fst`, `snd`, `swap`; `zip`, `unzip`; `pair-fst-snd`, `length-zip`, `zip-unzip`, ... |
| `lib.map` | partial maps (`core.map`'s `put`/`get`, plus `has`) and total maps `TMap` (`tempty(d)`, `tput`, `tget`), with the update lemmas stated pointwise: `-same`, `-other`, `-shadow`, `-permute` |
| `lib.state` | program states: `Map(Nat, Nat)` with `lookup` (default `0`) and `put`; `lookup-put-same`, `lookup-put-other` |
| `lang.imp` | the IMP language and its semantics (below) |
| `lang.assn` | assertions over IMP states, substitution, and the substitution lemma |
| `lang.stack` | a stack machine and a compiler from IMP expressions, proved correct |

Maps are data, so two maps built by different updates are different terms
even when they agree on every key. That is why the map lemmas are about
what `get`/`tget` return rather than equations between maps.

## Writing a library theory

The modules in `fiddlehead/lib` all follow one pattern: a `TheoryBuilder`
with datatypes and structural definitions, then a table of lemmas that the
prover proves in order when the theory is installed, each one able to use
the lemmas before it:

```python
from fiddlehead.lib._lemmas import add_lemmas
from fiddlehead.tactics import auto, cases, induct, try_

LEMMAS = [
    # (name, statement, use as a rewrite rule?)
    ("count-append", "count(x, append(xs, ys)) = add(count(x, xs), count(x, ys))", True),
    # a fourth entry names the induction variable...
    ("take-drop", "append(take(n, xs), drop(n, xs)) = xs", True, "n"),
    # ...or is a tactic that proves the lemma
    ("member-inter", "member(x, inter(s, t)) = and(member(x, s), member(x, t))", True,
     induct("s", names=["a", "r"]) >> try_(cases("a = x")) >> auto()),
]
add_lemmas(tb, LEMMAS, signature_engine(tb), induction_depth=2)
```

When the prover can't find a proof by itself, these usually help, in this
order:

- **Name the induction variable.** The prover may pick a number when the
  list is what matters.
- **Prove a more general helper first.** `sorted-insert` follows from
  `sorted-cons-insert` (inserting under a smaller head keeps a list
  sorted), which is proved by induction with the head generalized
  (`arbitrary=["h"]`).
- **Split on equality of elements.** Lemmas about `member`/`count` often
  need `cases("a = x")` in the inductive step, which the prover doesn't
  try on its own.
- **State it as a rewrite rule without hypotheses**, such as
  `length(remove_one(x, b)) = if(member(x, b), length(b) - 1, length(b))`,
  rather than `member(x, b) = true |- ...`.
- **Put lemmas that need `mul` normalization in a theory of their own.**
  A theory's lemmas are proved before its own AC normalization is switched
  on, which is why `pow` and `fact` live in `lib.arith`, not `lib.nat`.

## IMP

```text
AExp ::= anum(n) | avar(x) | aplus(a, a) | aminus(a, a) | atimes(a, a)
BExp ::= btrue | bfalse | bnot(b) | band(b, b) | ble(a, a) | beq(a, a)
Com  ::= skip | assign(x, a) | seq(c, c) | cif(b, c, c) | cwhile(b, c)
```

With `lang.imp` installed, programs can be written in the usual syntax
(see [notation.md](notation.md)):

```text
x := x + 1;  if x <= y then t := y else t := x end;  while i != b do i := i + 1 end
```

Program variables are numbered in the kernel (`avar(0)`, `avar(S(0))`,
...); the engine remembers their names. The semantics is
*fuel-indexed*: `exec_s(n, c, s)` is the final state and `halts(n, c, s)`
says whether `n` steps of fuel were enough. Both are structurally recursive
on `n`, so the kernel accepts them as definitions. Nothing about how programs
run is assumed, in contrast to asserting a non-terminating `while`
unfolding. `exec(n, c, s)` returns `some(state)` or `none`.

```python
run = parse_term("exec(5, x := 3; y := x + x, empty)", engine)
pretty(normalize(run, engine), engine)        # some(put(put(empty, 0, 3), 1, 6))
```

Proved meta-theorems:

- `exec-mono`: `halts(n, c, s) = true |- exec_s(add(n, k), c, s) = exec_s(n, c, s)`
- `halts-mono`: `halts(n, c, s) = true |- halts(add(n, k), c, s) = true`
- `determinism(engine)`: `halts(n, c, s) = true, halts(m, c, s) = true |-
  exec_s(n, c, s) = exec_s(m, c, s)`, derived from `exec-mono` and
  commutativity of `add` by kernel rules only.

## Assertions

`Assn ::= atrue | afalse | aand | anot | aimp | abool(b) | aleq(a, a) | aeq(a, a)`,
with `holds(A, s)`. In notation: `true`, `false`, `/\`, `~`, `==>`,
`a <= b`, `a = b` and `a != b`, e.g. `x <= y /\ ~(x = 0)`; `abool(b)` lifts an
IMP condition. Names that are not program variables are logical variables. `subst_assn(A, x, a)` substitutes an expression for a
program variable, and the substitution lemma
`holds(subst_assn(A, x, a), s) = holds(A, put(s, x, eval_a(a, s)))` is proved
by induction.

## Compiler correctness (`lang.stack`)

A stack machine with instructions `push(n)`, `load(x)`, `iadd`, `isub`, and
`imul`. `run(code, stk, s)` runs a list of instructions on a stack of
numbers, and `compile_a(a)` compiles an arithmetic expression to postfix
code. Installing `lang.stack` proves

```text
run-append:      run(append(c1, c2), stk, s) = run(c2, run(c1, stk, s), s)
compile-correct: run(compile_a(a), stk, s) = cons(eval_a(a, s), stk)
```

by induction (on `c1` and on `a`, with the stack generalized). A compiler
with a bug, such as one that swaps the operands of `aminus`, fails to
install. See `examples/prove_compiler_correctness.py`.

## Hoare logic (`fiddlehead.hoare`)

A triple `{P} c {Q}` is the kernel theorem

```text
halts(n, c, s) = true, holds(P, s) = true |- holds(Q, exec_s(n, c, s)) = true
```

(partial correctness: if `c` terminates from a state satisfying `P`, the
final state satisfies `Q`). `Triple(pre, cmd, post, theorem)` checks that its
theorem has that conclusion and no other hypotheses.

The rules are *derived rules* in the LCF sense. Each of skip, assign, seq,
if, and while is proved once, by the prover, as a generic theorem over
assertion and command variables. Its premises are schematic hypotheses such as
`forall n s. halts(n, c1, s) = true /\ holds(P, s) = true -> holds(Q,
exec_s(n, c1, s)) = true`. Applying a rule instantiates that theorem and
discharges the premises with the premise triples by kernel `cut`. The while
rule is proved by induction on the fuel, with the body's triple as a
schematic hypothesis. Consequence is `inst` plus `cut` with entailment
theorems.

```python
hl = hoare_logic(engine)
hl.skip(Q)                       # {Q} skip {Q}
hl.assign(Q, x, a)               # {subst_assn(Q, x, a)} x := a {Q}
hl.seq(t1, t2)                   # {P} c1; c2 {R}
hl.if_(b, P, t_then, t_else)     # needs {P /\ b} c1 {Q} and {P /\ ~b} c2 {Q}
hl.while_(b, t_body)             # {I /\ b} c {I}  ==>  {I} while b c {I /\ ~b}
hl.consequence(t, pre=P2, post=Q2)   # proves P2 ==> P and Q ==> Q2
```

## Verification conditions (`fiddlehead.vcg`)

`verify(engine, pre, cmd, post, invariants)` computes weakest preconditions,
proves the verification conditions with the prover, and assembles the
triple. The parts can be terms or text, or the whole triple can be one
string. Loops need an invariant: `invariants` lists them in the order the
loops appear (or maps each `cwhile(b, c)` term to one).

```python
triple = verify(engine, "{true} x := 0; while x != a do x := x + 1 end {x = a}",
                invariants=["true"])
assert triple.theorem.axioms == frozenset()
print(triple)                      # {true} x := 0; while x != a do ... end {x = a}
print(hoare_logic(engine).decorated(triple))   # one statement per line, with invariants
```

If a condition cannot be proved, `HoareError` shows it with its
substitutions carried out, and a state that falsifies it when the prover
finds one, followed by the prover's report:

```text
Could not prove the verification condition
  true  ==>  (abool(x <= y) ==> y <= x) /\ (~abool(x <= y) ==> x <= x)
It is false when x = 0, y = 1.
```

`examples/verify_imp_programs.py` also verifies multiplication by repeated
addition (`r = a * b`), the sum of `1..b` (`r + r = b * (b + 1)`), and
division by repeated subtraction (`a = q * b + r /\ ~(b <= r)`). The
[Hoare logic tutorial](hoare-logic-tutorial.md) walks through the rules step
by step.
