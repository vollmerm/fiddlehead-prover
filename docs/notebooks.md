# Working in Jupyter notebooks

Fiddlehead works in a notebook without any extra setup: proof sessions,
goals, theorems, proof results and Hoare triples display themselves
formatted when they are the value of a cell. Terms are shown in the
engine's notation with Unicode symbols (`≤`, `≠`, `∧`, `⊢`). Nothing needs
IPython, and outside a notebook these objects print as before.

```python
from fiddlehead import *
from fiddlehead.lib import install_library

engine = make_engine(rules=builtin_rules())
install_library(engine, "lib.list", "lang.assn")

session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
session.induct("xs", names=["h", "t"])
session          # shows the goals
```

## What each object shows

**A proof session** shows its current goal in full: the hypotheses, each
with the name tactics use for it (`H.0`, `IH.0`, ...), above a line, and
the goal below it. The other open goals are listed by their formula.

```text
Goal 1 of 2
rev(rev(nil)) = nil

Remaining goals
2.  rev(rev(h :: t)) = h :: t
```

When no goals are left, it shows the theorem once `qed()` has checked it,
and the axioms the theorem depends on.

**A clause**, such as the value of `parse(...)`, is shown the same way as a
goal.

**A theorem** (`result.theorem`, `session.theorem`) shows its hypotheses
and conclusion, and the axioms it depends on ("No axioms used." for a proof
from definitions alone).

**A proof result** (the value of `prove(...)`) shows the theorem when the
proof succeeded. When it failed, it shows why: the counterexample if there
is one, the goals the prover got stuck on, and lemmas that might help. The
search tree is underneath, folded away under "Proof search".

**A Hoare triple** (the value of `verify(...)` or of a Hoare rule) is shown
as a decorated program: the precondition, the program one statement per
line, each loop's invariant just before the loop, and the postcondition.

```text
{true}
r := 0;
i := 0;
{r = i * a}      invariant
while i ≠ b do
  r := r + a;
  i := i + 1
end
{r = a * b}
```

The same layout is available as text with
`hoare_logic(engine).decorated(triple)`.

## Showing a term

A term on its own doesn't know which engine's notation to use, so a cell
whose value is a term shows the raw term. `view` shows anything in an
engine's notation:

```python
view(parse_term("x := x + 1; while x != a do x := x + 1 end", engine), engine)
view(term, engine, sort="Assn")    # the sort decides between notations
```

`view` also accepts clauses, theorems, triples, results and sessions;
`str(view(...))` is the same thing as text.

## The proof panel

`session.widget()` shows an interactive panel for a session. It needs
`ipywidgets` (`pip install ipywidgets`, or `pip install fiddlehead[notebook]`).

```python
session = ProofSession(parse("rev(rev(xs)) = xs", engine), engine)
session.widget()
```

The panel shows the goals as above, and below them:

- buttons for `simp`, `split`, `intro`, `exact` and `auto`, plus `undo`
  and `qed`
- a choice of the goal's variables, a box for the names of the new
  variables (such as `h t`), and `induct` and `cases` buttons
- a choice of the rules that match the goal, and a `rewrite` button
- a box for any tactic from `fiddlehead.tactics`, such as
  `induct('xs') >> auto()` or `rewrite('IH.0')`
- tabs with the proof tree and the script

A tactic that fails shows its error in red, and the session stays as it
was. The panel works on the session itself, so a later cell can go on
in code. After changing the session in code, `panel.refresh()` updates a
panel that is still on screen.

## Scripts and the proof tree

`session.script()` is the proof so far as code: one line for each step
that wasn't undone, whether it was typed in code or clicked in the panel.

```text
session.induct('xs', names=['h', 't'])
session.simp()
session.run(all_goals(try_(auto())))
```

Paste it into a cell to replay the proof on a new session. A line that uses
a combinator needs `from fiddlehead.tactics import *`.

`session.tree()` shows the proof as a tree: each goal with the tactic that
was applied to it. Proved goals are marked ✓ and the current goal ▶. As
text, the marks are `+`, `>`, `o` (another open goal) and `.` (a goal with
open goals below it):

```text
. rev(rev(xs)) = xs   by induct('xs', names=['h', 't'])
  + rev(rev(nil)) = nil   by simp()
  > rev(rev(h :: t)) = h :: t
```

## How objects find their notation

Clauses made by `parse` remember their engine. Theorems and triples use
the notation of the engine they were proved with, as long as that engine
still exists. A session or a proof result has its engine already.
