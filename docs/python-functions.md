# Proving theorems about Python functions

Write a recursive function in Python, try it out, and prove things about it:

```python
from typing import TypeVar
from fiddlehead.python import *

A = TypeVar("A")

@define
def rev(xs: list[A]) -> list[A]:
    match xs:
        case []:
            return []
        case [x, *rest]:
            return rev(rest) + [x]

rev([1, 2, 3])          # [3, 2, 1]
```

`@define` returns the function unchanged, so it runs as usual. It also reads
the function's source and turns it into equations, which the kernel checks
like any other definition:

```python
equations(rev)
# rev(nil) = nil
# rev(x :: rest) = rev(rest) ++ x :: nil
```

A theorem is a function that should return `True` for all arguments:

```python
@theorem
def rev_append(xs: list[A], ys: list[A]):
    return rev(xs + ys) == rev(ys) + rev(xs)

@theorem
def rev_rev(xs: list[A]):
    return rev(rev(xs)) == xs

rev_append.prove()
rev_rev.prove()         # uses rev_append
```

`@theorem` first runs the statement on small arguments, so most false
statements are caught before you try to prove them:

```python
@theorem
def wrong(xs: list[A]):
    return rev(xs) == xs
# Refuted: wrong is false for xs = [0, 1]
```

`examples/prove_python_sort.py` proves that an insertion sort sorts.

## Types

Every argument and result needs a type.

| Python | In the logic |
|---|---|
| `Nat` | `Nat`: an `int` that is never negative |
| `bool` | `Bool` |
| `list[A]` | `List[A]` |
| `tuple[A, B]`, `tuple[A, B, C]`, ... | `Prod[A, B]`, `Tuple3[A, B, C]`, ... |
| `Optional[A]` or `A \| None` | `Option[A]` |
| a union of frozen dataclasses | a datatype |
| a `TypeVar` (or `def f[A](...)`) | a type variable |

`int` is not accepted, because the theorems would be about numbers that are
never negative. `x - y` is accepted only where the code has made sure that it
is not negative; `monus(x, y)` stops at zero.

Dataclasses become constructors:

```python
@dataclass(frozen=True)
class Leaf:
    pass

@dataclass(frozen=True)
class Node:
    left: "Tree"
    value: Nat
    right: "Tree"

Tree = Leaf | Node

@define
def mirror(t: Tree) -> Tree:
    match t:
        case Leaf():
            return t
        case Node(left, value, right):
            return Node(mirror(right), value, mirror(left))
```

A field can hold a `Tree` but not a `list[Tree]`, and dataclasses cannot be
generic.

## What functions can use

- `match`, `if`, `return`, conditional expressions, and assignment to
  variables;
- `+`, `-`, `*`, comparisons, `and`, `or`, `not`, `in`, `is None`;
- `[x, *xs]`, `xs + ys`, `xs[0]`, `xs[1:]`, `len(xs)`, `xs.count(x)`;
- `min(x, y)`, `max(x, y)`, `monus(x, y)`, `isinstance`, fields and
  constructors of dataclasses;
- other functions defined with `@define`.

Loops, comprehensions, exceptions, functions as arguments, and anything that
changes a list are not supported. The error says which line is the problem.

A function must return a value for all arguments:

```python
@define
def head(xs: list[Nat]) -> Nat:
    return xs[0]
# TranslationError: head, line 3: the list may be too short here
#     return xs[0]
#   (when xs = [])
```

It must also be clear that recursion ends: there has to be one argument that
gets smaller in every recursive call, because the call is given a part of it,
such as `xs[1:]`, `n - 1` or `t.left`. This rules out functions that take
turns between two arguments, such as the usual `merge`, and functions that
call each other.

## Theorems

`implies(p, q)` states `q` under the hypothesis `p`:

```python
@theorem
def sorted_insert(x: Nat, ys: list[Nat]):
    return implies(is_sorted(ys), is_sorted(insert(x, ys)))
```

To prove a theorem:

- `t.prove()` searches for a proof. `t.prove(induct="xs")` chooses the
  argument to do induction on, and `t.prove(by=tactic)` uses a tactic from
  `fiddlehead.tactics`. Other options are those of `prove`. A failed search
  raises `ProofFailed`, which shows where it got stuck.
- `t.session()` starts an interactive proof (see
  [Working in Jupyter notebooks](notebooks.md)), and `t.qed()` finishes it.

Once proved, a theorem is used automatically in later proofs, from left to
right, if that makes terms simpler in the prover's ordering. `t.proved` says
whether there is a proof, and `t.theorem` is the kernel theorem.

## Changing definitions

Cells can be run again in any order. Running the same definition again
changes nothing. When a function changes, the functions that call it are
translated again, and theorems about any of them have to be proved again;
other theorems are re-proved automatically, the way they were proved
before.

## Modules

`define`, `theorem` and `equations` work on one shared module, which
`reset()` empties. Make a `Module` for a separate set of definitions, or to
use lemmas from [the library](library.md):

```python
m = Module("lib.list", "lib.arith")

@m.define
def twice(n: Nat) -> Nat:
    return n + n

m.engine                # for parse, ProofSession, ...
```

A function whose name the logic already uses, such as `append`, is called
`my_append` there.

## What a proof says

The kernel checks the proof, but it is about the equations. That the
equations describe the Python function depends on the translation, which the
kernel does not check. As a safeguard, `@define` runs the function and its
equations on small arguments and reports any difference. A theorem also says
nothing about running time or Python's recursion limit.
