# The trusted kernel

Fiddlehead follows the LCF approach. A small kernel, `fiddlehead.logic`,
defines a `Theorem` type that can only be produced by a fixed set of
primitive inference rules. Everything else (rewriting, the proof waterfall,
tactics, generalization heuristics) is untrusted. A bug there can make a proof
fail, but it cannot make a false statement provable.

Everything the prover proves goes through the kernel: `prove(...)` returns
`result.theorem` and `ProofSession.qed()` sets `session.theorem`, both kernel
theorems. How the untrusted search builds them is described in
[prover-core.md](prover-core.md#10-kernel-theorems).

## What you have to trust

| Module | Role |
| --- | --- |
| `fiddlehead/logic/kernel.py` | `Theorem`, `LogicEnv`, the primitive rules |
| `fiddlehead/logic/formula.py` | equations, hypotheses, sequents |
| `fiddlehead/syntax.py` | terms, substitution, matching |
| `fiddlehead/validation.py` | type inference (`_infer_type_inner`, unification) |

Python can't enforce abstraction. Code that calls `Theorem._make` or edits a
`LogicEnv`'s dictionaries directly is outside the trust model.

## The logic

Many-sorted, polymorphic, equational Horn logic over free datatypes.

- **Formulas** are equations `l = r`. Boolean facts are equations with
  `true`/`false`, e.g. `eq(x, y) = true`.
- **Hypotheses** are plain equations, or *schematic* ones:
  `forall vs. p1 /\ ... /\ pn -> c`. Bound variables are renamed to `⋆0, ⋆1, ...`,
  so alpha-equivalent hypotheses compare equal.
- **Sequents** `H1, ..., Hn |- l = r`. Free variables are universally
  quantified over the whole sequent, so a hypothesis talks about the *same*
  values as the conclusion.
- **Theorems** carry the environment they were proved in, and the set of
  axiom names they depend on (`thm.axioms`).

### Primitive rules

| Rule | From | Conclude |
| --- | --- | --- |
| `refl(env, t)` | | `|- t = t` |
| `sym(th)` | `G |- a = b` | `G |- b = a` |
| `trans(th1, th2)` | `G |- a = b`, `D |- b = c` | `G, D |- a = c` |
| `cong(env, f, ths)` | `Gi |- ai = bi` | `G |- f(a..) = f(b..)` |
| `inst(th, s)` | `G |- e` | `Gs |- es` (type-checked) |
| `assume(env, e)` | | `e |- e` |
| `use_hyp(env, h, s, ps)` | `Gi |- pi s` | `h, G |- c s` for `h = forall vs. p -> c` |
| `cut(th, h, proof, binding)` | `G, h |- e` and a proof of `h` | `G, D |- e` (eigenvariable check) |
| `weaken(th, h)` | `G |- e` | `G, h |- e` |
| `bool_cases(b, t, f)` | `G, b = true |- e`, `D, b = false |- e` | `G, D |- e` |
| `eq_true(th)` / `eq_elim(th)` | `a = b` / `eq(a, b) = true` | the other |
| `eq_false(th, a, b)` | `G, a = b |- true = false` | `G |- eq(a, b) = false` |
| `explode(th, e)` | `G |- C(..) = D(..)`, distinct constructors | `G |- e` |
| `injective(th, i)` | `G |- C(a..) = C(b..)` | `G |- ai = bi` |
| `induct(plan, env, cases)` | each obligation | the target sequent |
| `env.axiom_induction(name, sort, cases)` | | an induction principle for an abstract sort (an axiom) |
| `ac_eq(assoc, comm, l, r)` | proved assoc/comm theorems | `|- l = r` if AC-equal |

### Induction

`induction_obligations(env, target, x, arbitrary)` computes the cases, and
`induct` recomputes them before checking the case proofs. The motive is

```text
P(x) = forall arbitrary. (H_x -> concl)
```

`H_x` are the hypotheses that mention `x` or an `arbitrary` variable. The
remaining hypotheses are fixed context and may not mention `arbitrary`
variables. Each recursive constructor argument `a` gets a schematic IH
`forall arbitrary. H_x[x:=a] -> concl[x:=a]`. Generalizing an accumulator
(`arbitrary=[acc]`) is what proves `itrev(xs, acc) = append(rev(xs), acc)`.

### Declarations (conservative extensions)

- `declare_datatype(name, constructors, params)` declares a free datatype.
  Recursive arguments must be uniform, at least one constructor must be
  non-recursive (so the type is inhabited), and every type variable must be a
  parameter.
- `declare_sort`, `declare_function` declare uninterpreted sorts and symbols.
- `define(symbol, signature, equations)` is the definitional principle:
  - left-hand sides are linear constructor patterns that don't overlap;
  - right-hand-side variables must occur on the left;
  - recursion must be structural on one argument position;
  - signature type variables are rigid while the equations are checked;
  - missing cases are allowed and leave the function unspecified there.

  It returns the defining equations as theorems.
- `axiom(name, sequent)` asserts anything. Every theorem that uses it records
  `name` in `axioms`.
- `axiom_induction(name, sort, cases)` asserts that the listed functions
  generate an abstract sort, e.g. `z0`, `zsucc`, `zpred` for `Int`. Induction
  on that sort then records `name`.

The environment starts with `Bool` (`true`, `false`), the primitive `eq`,
and definitions of `not`, `and`, `or`, `if`, and `neq`.

## Example

```python
from fiddlehead.logic import *
from fiddlehead.syntax import Fun, TypeConst, Var
from fiddlehead.validation import SortSignature

env = LogicEnv()
Nat = TypeConst("Nat")
env.declare_datatype("Nat", [("0", ()), ("S", (Nat,))])
zero, S = Fun("0", ()), lambda t: Fun("S", (t,))
add = lambda a, b: Fun("add", (a, b))
x, y = Var("x", "Nat"), Var("y", "Nat")
defs = env.define("add", SortSignature((Nat, Nat), Nat),
                  [(add(zero, y), y), (add(S(x), y), S(add(x, y)))])

thm = prove_by_induction(env, Sequent.of(Eqn(add(x, zero), x)), x, defs)
print(thm)          # |- add(x, 0) = x
print(thm.axioms)   # frozenset()
```
