# Fiddlehead

Fiddlehead is a theorem prover and proof assistant written in Python.

I started it as a learning project because I wanted to understand, from the inside, how systems like ACL2 and Z3 work. Over time it grew into something more capable than a toy, but I have tried to keep the core ideas visible so the codebase stays useful for learning.

The public API is exposed through `fiddlehead`, which re-exports the main interface from `fiddlehead.prover`.

## What it does

Fiddlehead works with first-order terms and equality goals. It can:

- normalize terms with rewrite rules
- reason about equalities in context
- prove simple clauses by simplification, branching, and induction
- infer and check sorts
- load small theories with scoped rewrites and induction schemes
- read and print terms in the notation theories declare (`xs ++ ys`,
  `x := x + 1; while x != a do ... end`; see [`docs/notation.md`](docs/notation.md))
- show goals, theorems, proof results, and Hoare triples formatted in
  Jupyter notebooks ([`docs/notebooks.md`](docs/notebooks.md))
- prove theorems about ordinary recursive Python functions
  ([`docs/python-functions.md`](docs/python-functions.md))
- explain failed proofs: counterexamples, stuck goals, and suggested lemmas
  (which it can also prove for you with `speculate=1`)
- verify small imperative programs with Hoare logic, and a compiler from
  expressions to a stack machine, using a library of definitional theories
  ([`docs/library.md`](docs/library.md))
- check every proof in a small LCF-style kernel ([`docs/kernel.md`](docs/kernel.md)):
  a successful proof is a kernel theorem that lists the axioms it depends on

It is a better fit for small, explicit proof experiments than for large formal developments. The aim is to keep the prover compact enough that you can read through the implementation and understand how the pieces fit together.

## Public API

The recommended entrypoint is:

```python
from fiddlehead import *
```

For a workflow-oriented guide to the core public API used by the example
proofs, see [`docs/public-api.md`](docs/public-api.md).

## Examples

This example installs a small natural-number theory, normalizes a term, and proves a basic identity by induction.

```python
from fiddlehead import *

x = V("x", "Nat")
y = V("y", "Nat")

engine = make_engine(rules=builtin_rules())
install_theory(engine, nat_theory())

term = add(S(S(zero)), S(zero))
print(normalize(term, engine))  # S(S(S(0)))

goal = Clause((), eq(add(x, zero), x))
result = prove(goal, engine, var=x)  # induction scheme inferred from x's sort
print(result.theorem)                # |- add(x, 0) = x
assert result.theorem.axioms == frozenset()
```

This one proves associativity of list append and prints the resulting proof trace.

```python
from fiddlehead import *

xs = V("xs", "List")
ys = V("ys", "List")
zs = V("zs", "List")

engine = make_engine(rules=builtin_rules())
install_theory(engine, list_theory())

goal = Clause((), eq(append(append(xs, ys), zs), append(xs, append(ys, zs))))
result = prove(goal, engine, var=xs)
assert result
print(render_proof_trace(result.trace))
```

Here is a small manual proof of `append(xs, nil) = xs` using `ProofSession`:

```python
from fiddlehead import *

xs = V("xs", "List")

engine = make_engine(rules=builtin_rules())
install_theory(engine, nat_theory())
install_theory(engine, list_theory())

goal = Clause((), eq(append(xs, nil), xs))
session = ProofSession(goal, engine)

session.induct(xs)
session.rewrite_first("theory.core.list.append-nil")
session.exact()
session.rewrite_first("theory.core.list.append-cons")
session.rewrite_first("IH.0")
session.exact()

assert session.qed()
```

Example proof tree output:

```text
- prove [solved] :: depth=12 -> eq(append(append(xs, ys), zs), append(xs, append(ys, zs)))
  - waterfall-simplify -> eq(append(append(xs, ys), zs), append(xs, append(ys, zs)))
  - waterfall-destructor-elim [failed] :: depth=11 -> eq(append(d_0, zs), d_1)
    ...
  - waterfall-induction [solved] :: var=xs, scheme=list -> eq(append(append(xs, ys), zs), append(xs, append(ys, zs)))
    - waterfall-induction-branch [solved] :: depth=12 -> eq(append(append(nil, ys), zs), append(nil, append(ys, zs)))
      - waterfall-simplify -> true
    - waterfall-induction-branch [solved] :: depth=12 -> eq(append(append(cons(xs_cons_0, xs_cons_1), ys), zs), append(cons(xs_cons_0, xs_cons_1), append(ys, zs)))
      - waterfall-simplify -> true
```

The `examples` directory has a few larger scripts. For example:

```text
$ python ./examples/prove_length_append.py
|- length(append(xs, ys)) = add(length(xs), length(ys))
- prove [solved] :: depth=14 -> eq(length(append(xs, ys)), add(length(xs), length(ys)))
  - waterfall-simplify -> eq(length(append(xs, ys)), add(length(xs), length(ys)))
  - waterfall-destructor-elim [solved] :: depth=13 -> eq(length(d_0), add(d_1, length(ys)))
    - waterfall-simplify -> eq(length(d_0), add(length(ys), d_1))
    - waterfall-induction [solved] :: var=xs, scheme=list -> eq(length(d_0), add(length(ys), d_1))
      - waterfall-induction-branch [solved] :: depth=13 -> eq(length(d_0), add(length(ys), d_1))
        - waterfall-simplify -> true
      - waterfall-induction-branch [solved] :: depth=13 -> eq(length(d_0), add(length(ys), d_1))
        - waterfall-simplify -> eq(length(d_0), add(length(ys), d_1))
        - waterfall-cases [solved] :: on=d_0 -> eq(length(d_0), add(length(ys), d_1))
          - waterfall-branch [solved] :: depth=12 -> eq(length(nil), add(length(ys), d_1))
            - waterfall-simplify -> eq(0, add(length(ys), d_1))
            - waterfall-contradiction -> eq(0, add(length(ys), d_1))
          - waterfall-branch [solved] :: depth=12 -> eq(length(cons(d_0_cons_0, d_0_cons_1)), add(length(ys), d_1))
            - waterfall-simplify -> eq(S(length(d_0_cons_1)), add(length(ys), d_1))
            - waterfall-cases [failed] :: on=d_0_cons_1 -> eq(S(length(d_0_cons_1)), add(length(ys), d_1))
              - waterfall-branch [failed] :: depth=11 -> eq(S(length(nil)), add(length(ys), d_1))
                - waterfall-simplify -> eq(S(0), add(length(ys), d_1))
            - waterfall-cases [solved] :: on=d_1 -> eq(S(length(d_0_cons_1)), add(length(ys), d_1))
              - waterfall-branch [solved] :: depth=11 -> eq(S(length(d_0_cons_1)), add(length(ys), 0))
                - waterfall-simplify -> eq(S(length(d_0_cons_1)), length(ys))
                - waterfall-contradiction -> eq(S(length(d_0_cons_1)), length(ys))
              - waterfall-branch [solved] :: depth=11 -> eq(S(length(d_0_cons_1)), add(length(ys), S(d_1_S_0)))
                - waterfall-simplify -> true
```

## Installation

Clone the repository and install it locally for development:

```bash
git clone https://github.com/vollmerm/fiddlehead-prover.git
cd fiddlehead-prover
python -m venv .venv  # or python3
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install -e .
```
