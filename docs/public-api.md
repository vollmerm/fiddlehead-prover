# Public API guide for simple proofs

This guide covers the part of the public API you need to write the kind of
proofs shown in the `examples/` directory. It focuses on the small set of names
you are most likely to use first.

The recommended import is:

```python
from fiddlehead import *
```

## A typical proof script

Most example scripts follow the same pattern:

1. Build terms with `V(...)`, `Const(...)`, and `App(...)`.
2. Create an engine with `make_engine(rules=builtin_rules())`.
3. Install one or more theories with `install_theory(...)`.
4. State a goal with `Clause(...)`.
5. Prove it with `prove(...)`, passing `var=` for proofs by induction. The
   returned `ProofResult` is truthy on success and carries `trace` and
   `reason` for diagnostics.

Calling `reset_var_interner()` first is optional; it clears remembered
variable sorts when unrelated proof scripts share one interpreter.

That is enough for the natural-number and list proofs in `examples/`.

## Building terms

Fiddlehead goals are built out of first-order terms.

### `V(name, sort=None)`

Creates a variable. Prefer this to constructing `Var(...)` directly.

```python
x = V("x", "Nat")
xs = V("xs", "List")
```

Use the `sort` argument when the variable belongs to a typed theory such as
`Nat`, `List`, `Tree`, or `Map`.

### `Const(name)`

Creates a constant term.

```python
zero = Const("0")
nil = Const("nil")
```

### `App(symbol, *args)`

Creates a function application term.

```python
App("add", x, zero)
```

### Term builders

Fiddlehead exports ready-made builders for the builtin logic symbols
(`eq`, `neq`, `if_`, `not_`, `and_`, `or_`) and the core-theory symbols
(`S`, `zero`, `add`, `mul`, `nil`, `cons`, `append`, `length`), so goals
read naturally without any per-script helper definitions:

```python
goal = Clause((), eq(add(x, zero), x))
```

For your own symbols, `fn(symbol)` returns a builder:

```python
rev = fn("rev")
rev(cons(x, nil))  # same as App("rev", App("cons", x, Const("nil")))
```

## Creating an engine

### `builtin_rules()`

Returns the prover's built-in rewrite rules for equality and basic boolean
simplification. Start here unless you have a specific reason to build an engine
from a different rule set.

### `make_engine(rules=...)`

Creates the engine that owns the rewrite rules, installed theories, caches, and
registered induction schemes for a proof run.

```python
engine = make_engine(rules=builtin_rules())
```

For simple proofs, this is usually all you need.

Every input is copied, so two engines built from the same config or scheme
dicts never affect each other. The exceptions are `ground_cache` and `trace`,
which are shared by reference on purpose: pass one `ground_cache` dict to
several engines to reuse normalized ground terms across proof runs.

## Loading theories

Theories provide rewrite rules, sort information, and induction schemes.

### `install_theory(engine, theory, activate_scopes=True)`

Installs a theory into an engine.

```python
install_theory(engine, nat_theory())
install_theory(engine, list_theory())
```

Reinstalling the same theory version is a no-op, so scripts and notebook
cells can be re-run safely. Installing a different version of an installed
theory raises.

Most of the example scripts use these built-in theories:

| Theory | What it gives you |
| --- | --- |
| `nat_theory()` | natural numbers and arithmetic symbols like `0`, `S`, `add` |
| `int_theory()` | integer-ring symbols like `z0`, `z1`, `zadd`, `zmul`, `zneg` |
| `list_theory()` | list constructors and functions like `nil`, `cons`, `append`, `length` |
| `map_theory()` | finite map operations such as `empty`, `put`, `get` |
| `tree_theory()` | tree constructors used by the tree examples |

## Writing goals with `Clause`

`Clause` is the goal object you pass to the prover:

```python
Clause(assumptions, goal, disequalities=())
```

- `assumptions`: a tuple of local equalities like `((lhs, rhs), ...)`
- `goal`: the term you want to prove
- `disequalities`: optional local disequalities like `((lhs, rhs), ...)`

Most simple examples use no assumptions:

```python
goal = Clause((), eq(add(x, zero), x))
```

The map examples show the third argument in use:

```python
goal = Clause((), eq(get(put(put(m, k1, v1), k2, v2), k1), some(v1)), ((k2, k1),))
```

That means "prove the goal assuming `k2 != k1`."

### Writing goals as text: `parse`

`parse(text, engine)` builds a `Clause`; identifiers with a registered
signature are function symbols, everything else is a variable whose sort is
inferred:

```python
goal = parse("append(append(xs, ys), zs) = append(xs, append(ys, zs))", engine)
goal = parse("x = 0, y != 2 |- add(x, y) = y", engine)   # assumptions |- goal
goal = parse("length(xs) = 0 ==> xs = nil", engine)       # ==>, /\, \/, ~
goal = parse("(xs ++ ys) ++ zs = xs ++ (ys ++ zs)", engine)   # theory notation
term = parse_term("add(x, 3)", engine)                    # 3 is S(S(S(0)))
term = parse_term("x := x + 1", engine)                   # an IMP command
```

Installed theories add notation (`x + y`, `xs ++ ys`, IMP programs and
assertions); `pretty(term, engine)`, `pretty_clause(clause, engine)` and
`pretty_theorem(thm, engine)` print in it, and printed text parses back to
the same term. `parse_term(text, engine, sort="Assn")` says which sort is
expected, which decides between forms like `=` that mean different things
for different sorts. See [notation.md](notation.md).

## Declaring functions and lemmas

For scripts, these one-call helpers declare things in the kernel and keep
the engine in sync (signatures, precedences, induction schemes):

```python
declare_datatype(engine, "Tree", [("leaf", []), ("node", ["Tree", "Nat", "Tree"])])
declare_function(engine, "f", (["Nat"], "Nat"))          # uninterpreted
define(engine, "mirror", (["Tree"], "Tree"), [
    (mirror(leaf), leaf),
    (mirror(node(l, v, r)), node(mirror(r), v, mirror(l))),
])
thm = lemma(engine, "mirror-mirror", "mirror(mirror(t)) = t")
```

`define` checks the definition in the kernel (pass `axiomatic=True` to assert
it instead) and gives it a precedence above the symbols it uses. `lemma`
proves the statement (choosing the induction variable unless `var=` is
given), registers it, and activates it as a rewrite rule; on failure it
raises `ProofFailed` with the full failure report. `make_engine(...,
signatures={...}, precedence={...})` declares symbols before the initial
rules are checked. To package declarations, use `TheoryBuilder` (`datatype`,
`function`, `define`, `lemma`, `rule`, then `build()`).

## Core proof functions

The automated prover now runs a waterfall-style search. In broad terms it
simplifies the clause, splits `if(...)` branches, uses any active
forward-chaining facts, tries goal-level transformations such as fertilization,
and opens induction when you provide or select an induction target.

### `normalize(term, engine)`

Rewrites a term to normal form using the engine's rules and installed theories.

```python
term = add(S(S(zero)), S(zero))
print(normalize(term, engine))  # S(S(S(0)))
```

Use this when you want to see what the rewrite system can already simplify
before turning the term into a proof goal.

### `simplify_clause(clause, engine)`

Simplifies a clause under its local assumptions and disequalities. This is
useful when a goal only reduces after you add local case information.

### `prove(clause, engine, ...)`

Attempts to prove a clause with the default waterfall search and returns a
`ProofResult`. The result is truthy exactly when the proof succeeded, so
`assert prove(...)` and `if prove(...)` work as before.

```python
result = prove(Clause((), eq(zero, zero)), engine, depth=4)
assert result
```

Every result carries the search tree in `result.trace`, and failed results
explain themselves in `result.reason` — in particular, running out of search
depth is reported distinctly from a goal the prover simply could not solve:

```python
result = prove(hard_goal, engine, depth=2)
if not result:
    print(result.reason)  # e.g. "search depth exhausted (depth=2); ..."
    print(render_proof_trace(result.trace))
```

### `render_waterfall_trace(trace)`

Renders a trace in a stage-oriented view.

```python
print(render_waterfall_trace(result.trace))
```

This is especially useful when you want to see where the prover simplified,
forward-chained, split branches, generalized, or introduced induction.

### `render_proof_trace(trace)`

Turns a trace into a readable proof tree.

```python
print(render_proof_trace(result.trace))
```

### `get_induction_scheme(engine, name)`

Looks up a registered induction scheme by name.

```python
nat_scheme = get_induction_scheme(engine, "nat")
list_scheme = get_induction_scheme(engine, "list")
assert nat_scheme is not None
assert list_scheme is not None
```

### `prove(clause, engine, var=..., ...)` — proofs by induction

Passing `var=` to `prove` proves the clause by induction on that variable.
The scheme is looked up from the variable's sort; pass `scheme=` or
`scheme_name=` to override. Without `var=`, `prove` picks an induction
variable itself when the goal has a candidate; `auto_induction=False` turns
that off.

```python
assert prove(goal, engine, var=x, depth=8, induction_depth=1)
```

Invalid induction requests raise `ValueError` instead of failing silently:
an unknown scheme name, a variable whose sort has no registered scheme, a
variable/scheme sort mismatch, or a variable that does not occur in the
clause. A falsy result therefore always means the search itself failed —
check `result.reason` and `result.trace`.

### When a proof fails: `render_failure(result)`

A failed result carries a `counterexample` (when small instances show the
goal is false), the `stuck` goals, and lemma `suggestions`:

```python
result = prove(parse("rev(rev(xs)) = xs", engine), engine)
print(render_failure(result))
# Stuck goal 1: ...
#   IH.0: rev(rev(xs_cons_1)) = xs_cons_1
#   |- rev(append(rev(xs_cons_1), cons(xs_cons_0, nil))) = cons(xs_cons_0, xs_cons_1)
# Lemmas that might help (not refuted by testing):
#   rev(append(u0, cons(xs_cons_0, nil))) = cons(xs_cons_0, rev(u0))

result = prove(goal, engine, speculate=1)  # proves the lemma too
```

`find_counterexample(clause, engine)` runs the counterexample search on its
own. A rule that could never fire raises `RuleError` when registered; a
looping rule makes normalization raise `NormalizationDiverged`.

### `result.theorem`: the kernel theorem

Every successful proof produces a theorem of the trusted kernel (see
[kernel.md](kernel.md)). For an `eq(l, r)` goal it is `H |- l = r`, where
`H` are the clause assumptions the proof used; `theorem.axioms` lists the
axioms it depends on.

```python
result = prove(goal, engine, var=x)
assert result
print(result.theorem)          # |- add(x, 0) = x
assert result.theorem.axioms == frozenset()
```

Proofs over the builtin `nat`, `list`, `map`, and `tree` theories need no
axioms. Rules you register without a proof, axiomatic definitions, and the
`int` theory show up in `axioms` by name.

### Lemmas

A lemma is a named kernel theorem. Register it, then optionally turn it into
a rewrite rule. If the theorem has hypotheses, the rule is conditional.

```python
env = get_theorem_environment(engine)
env.register_lemma(Lemma("my-add-zero", result.theorem))
env.register_lemma_rewrite("my-add-zero", scope="lemmas")
env.activate_scope("lemmas")
```

Simplification unfolds definitions such as `lt(x, y) = leq(S(x), y)`. For a
lemma about `lt(x, y)`, a second rule `lemma-<name>-unfolded` is therefore
registered, which rewrites `leq(S(x), y)`.

## Interactive proof sessions

`ProofSession` is the REPL-oriented wrapper around the same proof machinery. It
keeps track of the active goal and available induction hypotheses. When
`qed()` returns `True`, `session.theorem` holds the kernel theorem. It also
includes small formatting helpers for interactive use:

```python
session = ProofSession(goal, engine)
print(session.describe())
print(session.format_goal())
print(session.format_rules("*core.nat*"))
print(session.format_ihs())
```

Rule registration also auto-generates a usable name when `name=` is omitted,
which makes anonymous REPL registrations available to `rewrite_by_name(...)`.

Beyond `simp`, `induct`, `split`, rewriting and `exact`, sessions offer:

```python
session.induct("xs", names=["h", "t"])    # cases nil and cons(h, t)
session.induct("xs", arbitrary=["acc"])   # generalize acc in the IH
session.cases("k", names=["m"])           # one goal per constructor (also Booleans)
session.cases("x = y")                    # two goals: x = y holds, or it doesn't
session.auto()                            # the automatic prover on this goal
session.have("snoc", "rev(append(u, cons(h, nil))) = cons(h, rev(u))")
session.apply("my-lemma")                 # goal := the lemma's hypotheses
session.intro()                           # implies(a, b): assume a, prove b
session.undo()
print(session.show())                     # named hypotheses and the goal
```

Variables can be given by name (`"xs"`) or as `Var`s. `names=` names the
variables a case introduces: a list across the constructors in order, or a
mapping such as `{"cons": ["h", "t"]}`. Without it, they are named after the
variable and constructor (`xs_cons_0`, `xs_cons_1`).

`cases` on a variable replaces it by each constructor everywhere, including
in the induction hypotheses, so none are lost. `auto` runs the same
search as `prove` (simplification, case splits, and induction) on the
current goal; `auto(depth=..., var=...)` passes options to it.

A tactic that fails, or that would leave the goal unchanged, raises
`TacticError` and leaves the session as it was. The error lists the
hypotheses and the rules that match the current goal; `auto`'s error
carries the full failure report (counterexample, stuck goals, suggested
lemmas).

### Tactics as values

`fiddlehead.tactics` has a function for each tactic and combinators for
chaining them. `session.run(...)` applies tactics as a single step: if any
fails, nothing changes, and `undo()` reverts the whole run.

```python
from fiddlehead.tactics import all_goals, auto, induct, simp, try_

session.run(induct("n") >> auto())             # auto on every case
session.run(induct("n"), all_goals(try_(simp())))
```

- `t1 >> t2` (`then`): apply `t1`, then `t2` to each goal it produced
- `try_(t)`: apply `t`, or do nothing if it fails or makes no progress
- `first(t1, t2, ...)`: the first tactic that succeeds
- `repeat(t)`: apply `t` to the goal and the goals it produces until it fails
- `all_goals(t)`: apply `t` to every open goal

`str(tactic)` is its script text, such as `induct('n') >> auto()`.

### Scripts and the proof tree

`session.script()` is the steps taken so far, one per line, as code that
replays them on a fresh session: `session.induct('xs', names=['h', 't'])`,
`session.run(induct('n') >> auto())`. Steps that failed or were undone are
not in it. `session.tree()` shows each goal of the proof with the tactic
applied to it, marking proved goals and the current one.

In a Jupyter notebook, a session that is the value of a cell shows its
goals formatted, and so do clauses, theorems, proof results and Hoare
triples. `session.widget()` is an interactive panel for the session; see
[notebooks.md](notebooks.md).

## Worked example: natural-number proof

This follows the same basic arithmetic pattern as `README.md` and
`examples/prove_add_associativity.py`.

```python
from fiddlehead import *

reset_var_interner()

x = V("x", "Nat")
zero = Const("0")

engine = make_engine(rules=builtin_rules())
install_theory(engine, nat_theory(), activate_scopes=True)

term = add(S(S(zero)), S(zero))
assert str(normalize(term, engine)) == "S(S(S(0)))"

goal = Clause((), eq(add(x, zero), x))
scheme = get_induction_scheme(engine, "nat")
assert scheme is not None
assert prove(goal, engine, var=x, scheme=scheme, depth=8, induction_depth=1)
```

## Worked example: append associativity with a trace

This is the same shape as `examples/prove_append_associativity.py`.

```python
from fiddlehead import *

reset_var_interner()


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

## How the example scripts map to the API

| Example | Main APIs to look at |
| --- | --- |
| `prove_add_associativity.py` | `V`, `Const`, `App`, `Clause`, `make_engine`, `install_theory`, `prove`, `render_proof_trace` |
| `prove_int_ring_basics.py` | `int_theory`, AC-based proving with `prove`, and contextual equalities via `Clause(assumptions=...)` |
| `prove_append_associativity.py` | `V`, `App`, `Clause`, `list_theory`, `prove`, `render_proof_trace` |
| `prove_length_append.py` | same as above, plus installing both `nat_theory()` and `list_theory()` |
| `prove_map_theorems.py` | `Clause(..., disequalities=...)` and `simplify_clause` |
| `prove_map_aggregation.py` | `register_recursive_definition`, `SortSignature`, `prove` |
| `prove_with_diagnostics.py` | `parse`, `define`, `lemma`, `render_failure`, `speculate=`, session `induct(arbitrary=...)` |

The remaining examples go a step further and extend the prover with custom sort
signatures, rewrite rules, or induction schemes. Those are public APIs too, but
they are not the first things you need to learn to write the simpler proofs in
this repository.

## Recursive function definitions

Use `register_recursive_definition(...)` when you want to add recursive function
equations through the public API instead of manually mutating engine rule lists.

`TypeVar` (a sort variable, used in generic signatures) is not star-exported
because it would shadow `typing.TypeVar`; import it explicitly with
`from fiddlehead.prover import TypeVar`.

```python
register_recursive_definition(
    engine,
    "sum_entries",
    (
        (sum_entries(empty), zero),
        (sum_entries(put(m, k, n)), add(n, sum_entries(m))),
    ),
    signature=SortSignature(
        (TypeConst("Map", (TypeVar("K"), TypeConst("Nat"))),),
        TypeConst("Nat"),
    ),
    precedence=5,
    scope="map_aggregation",
)
```

The equations are validated for sort correctness and required to be decreasing
as rewrite rules under the engine's current ordering. The kernel must also
accept them as a definition: left-hand sides match on datatype constructors,
and recursion is structural on one argument.

`fiddlehead.recursion.define_by_measure(...)` accepts other recursion if a
number computed from the arguments gets smaller in every recursive call. It
proves that, defines the function structurally with an extra argument that
bounds the depth, and derives the equations as theorems without axioms.

For equations that have no such measure (for example an interpreter for a non-terminating loop), pass
`axiomatic=True`. The equations are then asserted, and every theorem using
them lists them in `theorem.axioms`.

If you are already working with the theorem environment directly, you can use
`get_theorem_environment(engine).register_recursive_definition(...)`.

In interactive scripts, the same feature is available through
`ProofSession.register_recursive_definition(...)`.

All three entry points register scoped rules, so you can activate and deactivate
the scope the same way you manage lemma rewrites and non-recursive definitions.

`examples/prove_map_aggregation.py` shows the recommended workflow:

1. Register the symbol signature (`SortSignature`)
2. Register recursive equations with `register_recursive_definition(...)`
3. Prove properties of the new function with `prove(...)`, rendering
   `result.trace` when you want to inspect the search

## Relations defined by inference rules

A relation such as big-step evaluation is declared in a theory by its
rules. Each rule is a clause: premises and side conditions before `|-`, the
conclusion after it, all written without derivations:

```python
from fiddlehead.lib.state import STATE
from fiddlehead.theory import TheoryBuilder

tb = TheoryBuilder("my.bigstep", depends_on=("lang.imp", "lib.bool"))
tb.relation("ceval", ["Com", STATE, STATE], [
    ("E_Skip", "ceval(skip, s, s)"),
    ("E_Assign", "ceval(assign(x, a), s, put(s, x, eval_a(a, s)))"),
    ("E_Seq", "ceval(c1, s, m), ceval(c2, m, t) |- ceval(c1; c2, s, t)"),
    ("E_IfTrue", "eval_b(b, s) = true, ceval(c1, s, t) |- ceval(if b then c1 else c2 end, s, t)"),
    ("E_IfFalse", "eval_b(b, s) = false, ceval(c2, s, t) |- ceval(if b then c1 else c2 end, s, t)"),
    ("E_WhileFalse", "eval_b(b, s) = false |- ceval(while b do c end, s, s)"),
    ("E_WhileTrue", "eval_b(b, s) = true, ceval(c, s, m), ceval(while b do c end, m, t)"
                    " |- ceval(while b do c end, s, t)"),
])
install_library(engine, "lang.imp", "lib.bool")
install_theory(engine, tb.build())
```

Nothing new goes into the kernel. The declaration adds a datatype of
derivations, `CevalDeriv`, with one constructor per rule; each constructor
holds the values of the rule's variables and one derivation per premise. It
also adds a checker `ceval(d, c, s, t)`, defined by recursion on `d`, which
is true when `d` derives `ceval(c, s, t)`.

In statements, the hypothesis `ceval(d, c, s, t) = true` says the judgment
holds. Induction on `d` is rule induction, and `cases("d")` is inversion.
Determinism, for example, is proved automatically:

```python
prove(parse("ceval(d1, c, s, t1) = true, ceval(d2, c, s, t2) = true |- t1 = t2", engine), engine)
```

To show that a judgment holds, build a derivation with `derive`. Write the
judgment without a derivation, with any hypotheses before `|-`:

```python
program = "x := 3; y := 0; while x != 0 do y := y + x; x := x - 1 end"
session = derive(f"ceval({program}, empty, t)", engine, find=["t"])
session.auto()            # search: try hypotheses, then each rule in order
session.qed()             # builds session.derivation and session.theorem
session.found["t"]        # the final state

session = derive("ceval(d, c, s, t) = true |- ceval(skip; c, s, t)", engine)
session.rule("E_Seq")     # goals: ceval(skip, s, ?m_5), ceval(c, ?m_5, t)
session.rule("E_Skip")    # fills the hole: ?m_5 is s
session.assumption()      # ceval(c, s, t) is the hypothesis d
session.qed()             # derivation E_Seq(skip, c, s, t, s, E_Skip(s), d)
```

`rule(name)` proves the first goal by that rule; its premises become the
new goals. Rule variables that the conclusion doesn't fix become holes
(`?m_5`), which later steps fill in; you can also give them,
`rule("E_Seq", m="put(empty, 0, 1)")`. Side conditions such as
`eval_b(b, s) = true` are proved from the hypotheses as soon as they have
no holes. A rule that doesn't apply raises `DerivationError` and leaves the
session unchanged, and `undo()` takes back a step. `find` names variables of
the judgment that the derivation should fill in. At `qed()`, the prover
checks the finished derivation, so `session.theorem` is an ordinary kernel
theorem `hyps |- ceval(D, ...) = true`.

In rules, write program syntax for commands, but `assign(x, a)` for
assignment: inside `x := a`, names are program variables. Premises may use
the relation itself or relations declared earlier in the same theory.

## What to read next

- `README.md` for the shortest project overview
- `examples/` for complete runnable scripts
