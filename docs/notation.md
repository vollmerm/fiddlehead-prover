# Notation: writing and reading terms

Terms can be written the way they would appear on paper:

```python
parse("x + 1 = S(x)", engine)                              # add(x, S(0)) = S(x)
parse("xs ++ ys = h :: t", engine)                         # append, cons
parse_term("x := x + 1; while x != a do x := x + 1 end", engine)
parse_term("x <= y /\\ ~(x = 0)", engine, sort="Assn")     # an IMP assertion
```

and are printed the same way:

```python
pretty(term, engine)                  # x := x + 1; while x != a do x := x + 1 end
pretty(term, engine, unicode=True)    # x ≤ y ∧ ¬(x = 0)
pretty_clause(clause, engine)         # x <= y, x != y |- (x < y) = true
pretty_theorem(theorem, engine)
```

Printed text parses back to the same term. Proof sessions (`session.show()`),
failure reports (`render_failure`), and Hoare-logic messages all use the
engine's notation. `str(term)` still gives the raw term.

Notation comes from the installed theories, so an engine only knows the
syntax of what it has installed. Function-call syntax `f(a, b)` always
works, and is what the printer falls back to.

## The notations in the library

From loosest to tightest:

| Precedence | Form | Meaning | From |
| --- | --- | --- | --- |
| 10 | `c1; c2` (right) | `seq` | `lang.imp` |
| 20 | `x := a` | `assign` | `lang.imp` |
| 25 | `p ==> q` (right) | `implies`, `aimp` | builtin, `lang.assn` |
| 30 | `p \/ q` | `or` | builtin |
| 35 | `p /\ q` | `and`, `band`, `aand` | builtin, `lang.imp`, `lang.assn` |
| 40 | `~p` | `not`, `bnot`, `anot` | builtin, `lang.imp`, `lang.assn` |
| 50 | `a = b`, `a != b` | `eq`/`neq`, `beq`, `aeq` | builtin, `lang.imp`, `lang.assn` |
| 50 | `a <= b`, `a < b` | `leq`, `lt`; `ble`, `aleq` | `lib.nat`; `lang.imp`, `lang.assn` |
| 60 | `xs ++ ys` (right) | `append` | `core.list` |
| 62 | `h :: t` (right) | `cons` | `core.list` |
| 65 | `a + b`, `a - b` | `add`, `sub`; `aplus`, `aminus` | `core.nat`, `lib.nat`; `lang.imp` |
| 70 | `a * b` | `mul`; `atimes` | `core.nat`; `lang.imp` |
| | `if b then c1 else c2 end` | `cif` | `lang.imp` |
| | `while b do c end` | `cwhile` | `lang.imp` |
| | `true`, `false` | `btrue`/`bfalse`, `atrue`/`afalse` | `lang.imp`, `lang.assn` |

Numbers `0`, `1`, `2`, ... are `0`, `S(0)`, `S(S(0))`. Operators are
left-associative unless marked. With `unicode=True`, `/\`, `\/`, `~`, `==>`,
`!=`, `<=` and `|-` print as `∧`, `∨`, `¬`, `⟹`, `≠`, `≤` and `⊢`, and the
parser accepts those symbols too.

## Same form, different meanings

`+` is `add` on numbers and `aplus` on IMP expressions; `=` is `eq` in a
formula, `beq` in an IMP condition, and `aeq` in an assertion. The parser
picks the meaning from the sort expected where the form appears: from the
surrounding notation or function, or from `sort=` at the top. With nothing
expected, it picks the first meaning whose operands fit.

Write `(e : Sort)` to give a sort explicitly: `(e : AExp) + 1` is
`aplus(e, anum(1))`. The printer adds these annotations where a form would
otherwise be read differently, e.g. `(true : BExp)`.

## Program variables and logical variables

Inside IMP syntax (programs, conditions, and assertions), names are of two
kinds:

- A **program variable** names a location in the state. Names that a
  program assigns to (`x := ...`) are program variables, as are names
  declared with `declare_program_variables(engine, "x", "y")`. In the
  kernel they are numbered (`avar(0)`, `avar(1)`, ...); the engine keeps
  the names.
- Any other name is a **logical variable**: a fixed but arbitrary number,
  such as `a` in `{true} x := a {x = a}`.

So in `verify(engine, "{x = a} y := x {y = a}")`, `x` and `y` are program
variables only if something declares them: `y` is assigned, but `x` is not,
so declare it first. `verify` reads the program before the assertions, so
names assigned in the program are program variables in the assertions too.

These conventions apply only inside notation. In function-call syntax
names and numbers mean exactly what they say: `aplus(e, anum(1))` has a
variable `e` of sort `AExp`.

## Declaring notation in a theory

`TheoryBuilder` declares notations alongside definitions:

```python
tb.infix("+", "aplus", 65)                       # left-associative by default
tb.infix(";", "seq", 10, "right")
tb.prefix("~", "bnot", 40, unicode="¬")
tb.notation("while _ do _ end", "cwhile")        # keywords and _ holes
tb.notation("_ != _", Fun("bnot", (Fun("beq", (hole(0), hole(1))),)), 50)
tb.notation("_ := _", "assign", 20, program_variables=[0])
tb.coercion("anum", "Nat", "AExp")               # 1 and a mean anum(1), anum(a)
tb.program_variables("avar", "AExp")             # x means avar(<x's number>)
```

A notation's template is a symbol applied to the holes in order, or any
term over the holes `hole(0)`, `hole(1)`, ... (as for `!=` above). A higher
precedence binds tighter; `assoc` is `"left"`, `"right"` or `"none"`.
Notations that share a form must agree on precedence and associativity.
Forms that begin and end with a keyword, like `while _ do _ end`, need no
precedence. Keywords such as `then`, `do` and `end` are reserved once a
theory that uses them is installed.
