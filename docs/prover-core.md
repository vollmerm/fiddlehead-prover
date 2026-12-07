# The Fiddlehead prover core

Fiddlehead is a small first-order theorem prover written to be read as well as
used. The public API comes through `fiddlehead.prover`; the implementation
lives in focused modules under `src/fiddlehead/`: `syntax.py`, `rewrite.py`,
`proof.py`, `theory.py`, `session.py`, `trace.py`, `validation.py`,
`certify.py`, and the trusted kernel in `logic/`.

The design follows one idea: rewrite terms as far as possible, use contextual
equalities when rewriting is not enough, and bring in induction only when the
goal needs it.

None of the machinery described here is trusted. Every successful proof ends
in a theorem of the small LCF-style kernel ([kernel.md](kernel.md)), built
step by step from the kernel's primitive rules. A bug in the search can make
a proof fail, but not make a false statement provable. Section 10 explains
how the search produces kernel theorems.

This guide follows the prover in roughly the order the code runs.

## 1. Terms

Everything in Fiddlehead is a term, in one of two forms:

- `Var(name, sort)` for variables
- `Fun(symbol, args)` for function applications

Constants such as `0`, `nil`, `true`, and `false` are arity-0 functions.

Two implementation details are visible from the API:

1. `Fun` terms are hash-consed, so repeated constructions often share identity.
2. Variables are created through `V(name, sort)` and interned per session,
   which gives them stable identity and consistent sorts.

Hash-consing gives the implementation fast identity checks without making
identity part of the logical meaning of a term.

## 2. Substitution and matching

Rewriting is driven by first-order matching.

- `match(pattern, target)` builds a substitution that makes a rule's left-hand
  side fit a target term, or fails.
- `apply_subst(term, subst)` applies that substitution to produce the rewritten
  result.

When a pattern variable appears more than once, the matcher compares the bound
occurrences by identity first and falls back to semantic equality when identity
is not enough.

## 3. Rewrite orientation

Unconditional rewrites are accepted only when they decrease under a lightweight
LPO-style ordering. The ordering is part of engine configuration, not global
state, and is built from:

- a precedence map from symbol to priority
- AC metadata (`assoc`, `comm`) used during AC normalization

The ordering does not prove termination in any formal sense. It keeps the
rewrite system disciplined enough that normalization makes progress instead of
wandering.

An unconditional rule that does not decrease would never fire, so
registering one raises `RuleError` with the fix, for example
`Give dbl a higher precedence than S: engine.config.precedence['dbl'] = 3`.
Definitions get a precedence above every symbol their equations use, so they
always decrease. A rule marked `skip_decrease_check=True` is trusted to
terminate; if it loops, normalization raises `NormalizationDiverged` naming
the rules that fired most. In proof search that fails the branch, and the
message becomes the result's `reason`. Rules meant only for manual use (such
as unfolding a `while` loop) can be registered with `rule_classes=()`.

## 4. Equality closure in context

Goals are proved under a `Context` that can contain equalities and
disequalities.

When a clause is turned into a `Context`, its equalities are split into three
groups:

1. Substitutions such as `x = 0` or `ys = nil`, where one side is a bare
   variable.
2. Ground equalities such as `0 = S(0)`, where both sides are closed terms.
3. Rewrite equalities such as `f(x) = g(y)`, between non-ground compound
   terms.

Substitutions and ground equalities go into union-find congruence closure
(`EqClasses`). Rewrite equalities are oriented into local rewrite rules whose
variables are all *rigid*. A clause's free variables denote fixed values, so
the assumption `f(y) = 0` says something about that `y`, not about every `y`.
Induction hypotheses are kept separately in `Clause.ihs` (see Induction),
because they are the one kind of hypothesis that may be schematic.

The split lets each kind of equality do the job it is suited for: `x = t` acts
like a local binding, closed equalities feed congruence-based
canonicalization, and non-ground facts stay usable as rewrites.

After loading substitutions and ground equalities, the prover builds
equivalence classes with union-find and closes them under congruence:

- if `a = b`, then `f(a)` and `f(b)` are treated as the same term
- if the context contains `x = y` and `y = 0`, the prover can use `x = 0`

Local assumptions can therefore help with normalization and with checking rule
conditions, while rewrite-style contextual facts remain available as rewrites
rather than being forced into the congruence engine.

### 4.1 Disequality simplification

While simplifying `eq(...)` and `neq(...)`, the prover also consults local
disequalities through congruence closure. This helps in two common situations:

1. Conditional rewrites. If a rule requires `neq(k1, k2) = true`, a
   branch-local disequality can satisfy the condition.
2. Case splits through `if`. The map theory uses terms like
   `if_(eq(k1, k), some(v), get(m, k))`. If the context says `k != k1`, then
   `eq(k1, k)` simplifies to `false` and the term reduces to the else branch.

Two design choices keep this sound:

- Disequalities stay local to the clause being simplified; they never become
  global rewrite rules.
- Disequality checks run after congruence-based canonicalization, so they
  apply to equivalent representatives, not just the original spelling of a
  term.

Timing also matters: contextual equality and disequality information is
consulted before generic rewrite rules. If the context already entails that
two terms are equal, `eq(lhs, rhs)` becomes `true` immediately; if it entails
that they differ, it becomes `false`. `neq(...)` behaves symmetrically.

## 5. The `Engine`

All state that matters for a proof run lives in an `Engine`:

- rewrite rules and the rule index
- the current context
- per-engine configuration for precedence and AC metadata
- a per-run memo cache
- an engine-scoped ground cache
- an engine-scoped induction scheme registry
- optional trace settings and fuel bounds

Because this state is explicit, callers choose between strict isolation and
deliberate sharing. Nothing depends on hidden module-global state.

## 6. Normalization

`normalize(term, engine)` runs the engine's normalization loop:

1. build or extend context equality classes for the current term
2. canonicalize the term with substitutions and ground equalities
3. recursively rewrite subterms
4. AC-normalize where the engine marks a symbol associative or commutative
5. canonicalize again after the subterms have changed
6. simplify `eq(...)` and `neq(...)` directly from contextual equality or
   disequality information when possible, and from constructors:
   `eq(S(x), 0)` is `false` and `eq(S(x), S(y))` is `eq(x, y)`
7. try indexed engine rewrite rules
8. try contextual schematic rewrites from `rewrite_equalities`
9. repeat until fixpoint or until the fuel bound runs out

Ground terms are memoized in the engine-scoped ground cache, so engines that
share cache state can reuse normalization results for closed terms.

The two rewrite sources play different roles. Engine rules form the globally
installed rewrite system and must pass the engine's decrease check unless
explicitly marked otherwise. Contextual schematic rewrites are local facts and
may act as targeted one-off rules.

## 7. Clauses and the waterfall prover

A proof goal is a `Clause(assumptions, goal, disequalities)`. The prover runs
a waterfall over that clause:

1. simplify the goal under its local assumptions
2. check whether the result is `true`
3. close branches whose assumptions are contradictory (an assumption equating
   distinct constructors, or a disequality whose sides are equal); they hold
   vacuously
4. split on an `if(...)` term, at the top of the goal or nested inside it
5. decompose connectives: `implies(a, b)` assumes `a` and proves `b`,
   `and(a, b)` proves both, `or(a, b)` assumes `a` is false and proves `b`,
   and `not(a)` proves `a = false`
6. add local facts from active forward-chaining rules
7. try goal-level transformations such as fertilization
8. if induction is available, try destructor elimination, generalization, and
   then induction
9. recurse with depth control on the resulting obligations

Branching follows two rules:

- `if(eq(a, b), t, e)` adds `a = b` to the then-branch and `a != b` to the
  else-branch
- a general boolean `if(c, t, e)` adds `c = true` or `c = false`

Simplification also tidies the assumptions. It breaks Boolean ones into
literals: `and(a, b) = true` gives `a = true` and `b = true`;
`eq(l, r) = true` gives `l = r`; `eq(l, r) = false` gives the disequality
`l != r`; `C(a) = C(b)` gives `a = b`. It then simplifies each compound
assumption using the others, so a case split's `c = true` can reduce an
assumption `if(c, x, y) = true`. When induction is not available (inside an
induction step, say), the waterfall tries case analysis on a variable that
blocks a definition from unfolding, such as `z` in `leq(S(x), z)`. A stuck
term in such a position, such as `lookup(s, x)` in `leq(lookup(s, x), 0)`,
is first generalized to a fresh variable. It does this at most twice along
a path. A case split on a variable replaces it in the induction hypotheses
too (each substitution is justified in the kernel), so no hypothesis is
lost.

Rule application matches modulo commutativity of `add`/`mul` when plain
matching fails (the swap is a kernel AC step). It also binds variables that
occur only in a rule's conditions by matching those conditions against the
assumptions, as for the IH of `leq-trans`. Matching itself ignores sorts, so a
match that binds a variable of one concrete sort to a term of another is
discarded before the rule fires.

Goals can be written as text with `parse("x = 0 ==> add(x, y) = y", engine)`
(see the public API guide); `==>`, `/\`, `\/` and `~` build the connectives.

### 7.1 When a proof fails

A failed `ProofResult` explains itself (`render_failure(result)` prints it):

- `counterexample`: small ground instances are evaluated
  (`find_counterexample`); if one satisfies the assumptions and falsifies the
  goal, the goal is false and `reason` says so (`xs = cons(0, nil)`).
- `stuck`: the goals where the search stopped, with why, which induction
  hypotheses did not match, and the subterm it got stuck on.
- `suggestions`: lemma conjectures for stuck induction steps, tested for
  counterexamples. They come from *rippling* (for a step goal `O = S` and IH
  `l = r` with `r` in `S`, conjecture `O = S[r := l]` and generalize the
  shared parts of `l`) and from generalizing subterms shared by both sides.
  For `rev(rev(xs)) = xs` this suggests
  `rev(append(u0, cons(h, nil))) = cons(h, rev(u0))`.

`prove(..., speculate=1)` proves suggested lemmas and retries with them as
rewrite rules (bounded ACL2-style speculation); the lemmas used are in
`result.lemmas`. The final theorem is still checked by the kernel, so
speculation cannot prove anything false.

## 8. Induction

Induction is explicit (`arbitrary=` in sessions adds more generalized
variables). The engine's `InductionScheme`s are used to pick a
variable; the cases themselves come from the kernel, which knows each
datatype's constructors:

- `induction_step(...)` asks the kernel for the obligations
  (`induction_obligations`) and turns them back into clauses
  (`induction_branches(...)` returns just the clauses)
- step cases carry induction hypotheses in `Clause.ihs` as conditional
  rewrite rules (see below); each one is backed by a hypothesis of the
  kernel obligation

For a clause `H |- G` and induction variable `x`, the induction motive is
`P(x) = forall y. (H_x -> G)`:

- `H_x` are the assumptions and disequalities that mention `x` or a
  generalized variable. They become *conditions* of the IH, instantiated at
  the recursive argument, so the IH only fires once they are re-established.
- Variables of other induction hypotheses stay fixed (`Rule.rigid`).
- All other variables of the clause (`y`) are generalized. In the IH they
  are bound (`⋆0`, `⋆1`, ...) and act as pattern variables, so the IH can be
  used at a different `y` than the conclusion's. Assumptions mentioning them
  become IH premises.
- The constructor arguments (`x_S_0`, `xs_cons_1`, ...) are fresh and rigid.
  The IH is about the recursive ones only.
- IHs that mention `x` are dropped first (weakening is always sound).

Within the waterfall, induction comes late rather than first.
Passing `var=` (and optionally `scheme=`) to `prove(...)` fixes the induction
target up front; before inducting, the prover may apply:

- destructor elimination, which replaces selector-style terms by fresh
  variables
- generalization, which replaces rigid repeated structure by fresh variables
  tied back to the originals with equalities

Generalization is optional, but it can strengthen a clause enough that the
resulting induction hypotheses become usable. After that, induction expands as
usual and respects the configured induction-depth bound.

Induction schemes are engine-scoped, so different engines can register
different schemes: one engine might know about naturals, another about lists,
another about both.

## 9. Proof traces

Fiddlehead can record a proof-level trace that explains the shape of a proof
rather than individual rewrite steps.

The trace is a `ProofTrace` tree built from `ProofNode` events. The main entry
points are:

- `prove(...)`, whose `ProofResult` carries the tree as `result.trace`
- `render_proof_trace(trace)`, which prints the tree
- `render_waterfall_trace(trace)`, which groups the same run by waterfall stage

The trace records:

- each proof attempt
- the result of simplification
- where forward chaining fired
- where fertilization or generalization changed the clause
- branch splits and branch outcomes
- where induction was introduced
- the subproofs for each induction branch
- whether each node was solved or failed

When a theorem succeeds by induction, the trace shows where the induction
happened and how each branch was closed.

## 10. Kernel theorems

A successful `prove(...)` returns a `ProofResult` whose `theorem` is a kernel
`Theorem`: `H |- l = r` for an `eq(l, r)` goal (`H |- goal = true`
otherwise), where `H` are the clause assumptions the proof actually used.
`theorem.axioms` lists every axiom it depends on.

How the untrusted parts produce it (`certify.py`):

- **Lazy proofs.** Every normalization step builds a `Pf`, a lazy proof of
  `before = after`. Kernel rules only run when a successful proof forces it,
  so failed search branches cost no kernel work.
- **Rules are theorems.** A `Rule` carries a `proof`: a kernel theorem
  (definitions, proved lemmas, datatype facts) or a hypothesis of the goal
  (assumptions, IHs). A rule given without one is justified on first use by
  the engine's `KernelBridge`: derived from the definitions when that is easy
  (all builtin Boolean rules are), otherwise asserted as an axiom named after
  the rule.
- **Congruence closure explains itself.** `EqClasses` keeps a proof forest:
  each merge records the equation or congruence that caused it, and
  `explain(a, b)` turns the path between two terms into a proof.
- **AC normalization** is an `ac_eq` step, justified by associativity and
  commutativity theorems. `nat_theory` proves them for `add`; otherwise they
  are axioms (`<op>-assoc`, `<op>-comm`).
- **Waterfall steps** each come with a way to rebuild the parent's theorem
  from the children's: `trans`/`cut` for simplification, `bool_cases` for
  splits, `cut` for forward chaining, `inst` for generalization and
  destructor elimination, and the kernel's `induct` for induction.

A clause `Clause(assumptions, goal, disequalities, ihs)` stands for the
sequent `l = r, ..., eq(a, b) = false, ..., IH, ... |- goal = true`
(`clause_sequent`). If a step's proof fails to replay in the kernel, which
means a bug in untrusted code, that branch fails. Set
`FIDDLEHEAD_STRICT_REPLAY=1` to raise instead; the test suite does.

## 11. Interactive proving: `ProofSession`

`ProofSession` is the interactive layer for working with clause goals from
Python. It provides:

- core tactics: `simp`, `split` (on `if`, or a connective), `intro` (for
  `implies`), `induct` (with `arbitrary=[...]` to generalize variables in the
  IH), `induct_many`, `cases(term)` (one goal per constructor or Boolean
  value), `have(name, statement)` (prove a fact first, then use it as rule
  `name`), `apply(lemma)` (backward: replace the goal by the lemma's
  hypotheses), `rewrite_*`, `exact`, `apply_lemma`, `undo`, and `qed`
- `show()` prints the current goal with numbered hypotheses; a failing tactic
  lists the rules that match the goal
- theorem-environment hooks: `register_lemma(...)`,
  `register_definition(...)`, `register_recursive_definition(...)`,
  `register_lemma_rewrite(...)`, `activate_scope(...)`, and
  `deactivate_scope(...)`
- assumption helpers: `assumptions()` and `keep_assumptions(...)`, useful when
  you want explicit control over induction hypotheses

Each tactic replaces the current goal by subgoals and records how to build
the goal's kernel theorem from theirs. When `qed()` returns `True`, the
assembled theorem is available as `session.theorem`. Session state is explicit
(`goals`, `engine`, theorem environment, and trace), and tactic behavior stays
close to the prover's ordinary semantics.

`ProofSession` also records a proof-structure trace, so interactive sessions
can be rendered with `render_proof_trace(...)` just like automated runs.

## 12. One trace format across proving modes

Proof explanations come from two paths:

- direct proof search via `prove(...).trace`
- interactive history through `ProofSession.trace`

Both produce the same `ProofTrace` and `ProofNode` model, so there is one
explanation format rather than one per proving mode.

## 13. The theorem environment

`TheoremEnvironment` is engine-scoped state for named facts and definitions.
It supports:

- named lemmas, each a kernel `Theorem` (`Lemma(name, theorem)`); a lemma
  with hypotheses becomes a conditional rewrite rule
- named non-recursive and recursive definitions, checked by the kernel's
  definitional principle (constructor patterns, structural recursion). Pass
  `axiomatic=True` to assert equations the kernel cannot check; they then
  show up in `theorem.axioms`
- rule classes, including rewrite rules and forward-chaining rules
- scoped rule sets that can be activated and deactivated

A `Theory` declares `datatypes` (`DatatypeDecl`), `definitions`
(`DefinitionDecl`), uninterpreted symbols (`sort_signatures`), asserted
`rules` (each a tracked axiom), and `lemmas` (`LemmaDecl`, proved by the
waterfall at install time, or by the tactic in its `proof` field). The builtin `nat`, `list`, `map`, and `tree`
theories are definitional, so proofs about them need no axioms. `int_theory`
is axiomatic, because integers as pairs `zint(a, b)` form a quotient, not a
free datatype.

Theory rules install under `theory.<theory-name>.<rule-name>` (for example
`theory.core.list.append-nil`), falling back to the rule's index in the theory
when a rule has no name. These are the names tactics like `ProofSession.rewrite_first(...)`
accept.

The entry points for recursive definitions are:

- `register_recursive_definition(engine, ...)`
- `get_theorem_environment(engine).register_recursive_definition(...)`
- `ProofSession.register_recursive_definition(...)`

Behavior to be aware of:

- activating a scope rebuilds the engine's active rewrite rules from
  `base_rules` plus the rewrite-class rules in active scopes
- forward-chaining-class rules stay available to the waterfall prover without
  becoming rewrite rules during normalization
- registering a lemma as a rewrite checks orientation safety with
  `_decreases(...)`
- non-orientable equalities are rejected rather than accepted silently

Theorem growth stays explicit; there is no hidden global pool of active facts.

## 14. Induction in the tactic layer

Interactive induction supports three styles:

- explicit scheme selection: `induct(var, scheme=...)`
- named scheme lookup: `induct(var, scheme_name=...)`
- sort-driven auto-selection: `induct(var)` when `var.sort` has a registered
  scheme

`induct_many(...)` performs nested structural induction over multiple
variables and expands all resulting branch obligations.

`induct_call("merge(xs, ys)")` does induction along the recursive calls of a
function. There is one goal for each of its equations, with an induction
hypothesis for each recursive call. The arguments the function recurses on must be
distinct variables.

Induction hypotheses stay under your control: inspect assumptions with
`assumptions()` and keep the ones you want with `keep_assumptions(indices)`.

## 15. Staged simplification

`simplify_clause_with_stages(...)` runs clause simplification as an explicit
pipeline:

1. simplify and canonicalize assumptions
2. normalize the goal using rules only
3. normalize again with contextual reasoning, including congruence closure and
   conditional rewriting
4. close the goal to `true` when the context already entails the needed
   equality

`ProofSession.simp()` records these stages as `stage-*` trace nodes, so you
can see which stage did the work.

## 16. Typing

The prover uses an engine-scoped type-signature registry (`SortSignature`)
with strict typing rules:

- every function or constructor symbol used in terms must have a declared
  signature
- missing variable annotations become inference variables and are solved by
  unification
- parameterized sorts such as `List` come from registered sort-constructor
  arities, not from validation special cases
- `infer_sort(...)` rejects a term whose inferred type remains ambiguous

Symbol schemas can link type variables, for example
`cons : A -> List[A] -> List[A]`.

Typing is checked when:

- rules enter the engine through `make_engine(...)`, rule resets, theorem
  rewrites, or definitions
- clauses enter simplification and proof search through
  `simplify_clause_with_stages(...)`
- interactive tactics introduce or transform goals

The API entry points are:

- `register_sort_signature(engine, symbol, SortSignature(...))`
- `get_sort_signature(engine, symbol)`
- `infer_type(term, engine)` for inferred type terms
- `infer_sort(term, engine)` when you need a concrete, non-ambiguous sort

There is one unification model and no permissive fallback path.
