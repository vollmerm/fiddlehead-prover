from __future__ import annotations

"""Clause-level proof search (untrusted, proof-producing).

The waterfall simplifies goals, splits conditionals, forward-chains,
fertilizes, eliminates destructors, generalizes, and inducts. Every step
also says how to rebuild the parent's kernel theorem from its children's,
so a successful search ends in a :class:`~fiddlehead.logic.Theorem`.

A clause ``Clause(assumptions, goal, disequalities, ihs)`` stands for the
sequent (see :func:`clause_sequent`)::

    l1 = r1, ..., eq(a1, b1) = false, ..., IH1, ... |- goal = true

A theorem *for* a clause concludes ``goal = true`` from a subset of those
hypotheses.
"""

from dataclasses import dataclass, field, replace
import os
from typing import TYPE_CHECKING, Callable, Container, Dict, FrozenSet, Optional, Sequence, Tuple

from .certify import Pf, ReplayError, force, sym as pf_sym, trans as pf_trans
from .logic import kernel as K
from .logic.formula import Eqn, Hyp, Sequent
from .rewrite import (
    Context,
    Engine,
    InductionScheme,
    NormalizationDiverged,
    Rule,
    _term_key,
    get_induction_scheme,
    is_ground,
    match_rule,
    rule_vars,
    term_vars,
    var_matches_scheme,
)
from .syntax import App, Fun, Term, V, Var, apply_subst, false, match, true
from .rule_classes import RuleClass
from .trace import ProofNode, ProofTrace, _new_node
from .validation import _validate_clause_sorts, _validate_rule_sorts
from .generalize import destructor_elim_clause, generalize_clause
from .select_induction import _vars_in_clause, choose_induction_var
from .testing import Counterexample, find_counterexample

if TYPE_CHECKING:
    from .notation import Formatter
    from .rewrite import EngineConfig

Back = Callable[[K.Theorem], K.Theorem]
Combine = Callable[[Sequence[K.Theorem]], K.Theorem]

# Raise (instead of treating as a failed branch) when a proof step cannot be
# replayed in the kernel. Replay failures are bugs in untrusted code.
STRICT_REPLAY = os.environ.get("FIDDLEHEAD_STRICT_REPLAY", "") == "1"

_REPLAY_ERRORS = (ReplayError, ValueError, AssertionError, KeyError)


@dataclass(frozen=True)
class Clause:
    """A goal with local equality and disequality assumptions.

    Free variables are implicitly universally quantified over the whole
    clause: ``assumptions`` and ``disequalities`` constrain the *same* fixed
    values that the ``goal`` talks about.

    ``ihs`` holds induction hypotheses (and applied lemmas) as conditional
    rewrite rules. An IH may be schematic: its non-``rigid`` variables are
    bound by the hypothesis and may be instantiated freely, provided the
    rule's ``conditions`` hold for that instance.

    ``engine``, when set (``parse`` sets it), is only used to display the
    clause in that engine's notation.
    """

    assumptions: Tuple[Tuple[Term, Term], ...]
    goal: Term
    disequalities: Tuple[Tuple[Term, Term], ...] = ()
    ihs: Tuple[Rule, ...] = ()
    engine: Optional[Engine] = field(default=None, repr=False, compare=False)

    def _repr_html_(self) -> str:
        from .display import clause_html

        return clause_html(self, self.engine)


# ---------------------------------------------------------------------------
# Clauses as sequents
# ---------------------------------------------------------------------------


def _ih_hyp(rule: Rule) -> Optional[Hyp]:
    from .certify import HypProof

    if isinstance(rule.proof, HypProof):
        return rule.proof.hyp
    return None


def clause_hyps(clause: Clause) -> FrozenSet[Hyp]:
    """The kernel hypotheses a clause stands for."""

    hyps: set[Hyp] = {Hyp.plain(Eqn(left, right)) for left, right in clause.assumptions}
    hyps |= {
        Hyp.plain(Eqn(App("eq", left, right), false)) for left, right in clause.disequalities
    }
    for ih in clause.ihs:
        hyp = _ih_hyp(ih)
        if hyp is not None:
            hyps.add(hyp)
    return frozenset(hyps)


def clause_sequent(clause: Clause) -> Sequent:
    """``hyps |- goal = true``"""

    return Sequent(clause_hyps(clause), Eqn(clause.goal, true))


def check_clause_theorem(clause: Clause, thm: K.Theorem) -> K.Theorem:
    """Check that ``thm`` proves ``clause`` (raises :class:`ReplayError`)."""

    if thm.concl != Eqn(clause.goal, true):
        raise ReplayError(f"theorem proves {thm.concl}, clause needs {clause.goal} = true")
    extra = thm.hyps - clause_hyps(clause)
    if extra:
        raise ReplayError(
            "theorem uses hypotheses the clause does not have: "
            + ", ".join(str(h) for h in extra)
        )
    return thm


def _discharge(thm: K.Theorem, derivations: Dict[Hyp, Pf]) -> K.Theorem:
    """Cut every hypothesis of ``thm`` that has a derivation.

    A derivation may use hypotheses derived *earlier* in ``derivations``, so
    they are cut latest first.
    """

    for hyp in reversed(list(derivations)):
        if hyp in thm.hyps:
            thm = K.cut(thm, hyp, force(derivations[hyp]))
    return thm


def _discharger(derivations: Dict[Hyp, Pf]) -> Back:
    return lambda thm: _discharge(thm, derivations)


def _goal_back(goal_proof: Pf, derivations: Dict[Hyp, Pf]) -> Back:
    """Back function for a step that rewrote the goal (``goal_proof``) and
    replaced hypotheses (``derivations``: new hypothesis -> its proof from
    the old ones)."""

    def back(thm: K.Theorem) -> K.Theorem:
        if not goal_proof.is_refl:
            thm = K.trans(force(goal_proof), thm)
        return _discharge(thm, derivations)

    return back


def _identity(thm: K.Theorem) -> K.Theorem:
    return thm


def _compose(outer: Back, inner: Back) -> Back:
    return lambda thm: outer(inner(thm))


def solved_theorem(engine: Engine) -> K.Theorem:
    """The theorem for a solved clause: ``|- true = true``."""

    return K.refl(engine.logic, true)


def _clause_context(clause: Clause) -> Context:
    return _build_context(clause.assumptions, clause.disequalities, clause.ihs)


def _build_context(
    assumptions: Tuple[Tuple[Term, Term], ...],
    disequalities: Tuple[Tuple[Term, Term], ...],
    ihs: Tuple[Rule, ...] = (),
) -> Context:
    """Classify clause assumptions into substitutions, ground equalities, and rewrite rules.

    - **substitutions**: where at least one side is a bare variable (e.g., x = nil)
    - **ground_equalities**: between ground (variable-free) terms
    - **rewrite_equalities**: complex equalities like induction hypotheses

    Substitutions and ground equalities go into EqClasses for congruence closure.
    Rewrite equalities become contextual rewrite rules.
    """
    substitutions: list[Tuple[Term, Term]] = []
    ground_equalities: list[Tuple[Term, Term]] = []
    rewrite_equalities: list[Tuple[Term, Term]] = []
    for lhs, rhs in assumptions:
        if isinstance(lhs, Var) or isinstance(rhs, Var):
            substitutions.append((lhs, rhs))
        elif is_ground(lhs) and is_ground(rhs):
            ground_equalities.append((lhs, rhs))
        else:
            rewrite_equalities.append((lhs, rhs))
    return Context(
        substitutions=tuple(substitutions),
        ground_equalities=tuple(ground_equalities),
        rewrite_equalities=tuple(rewrite_equalities),
        disequalities=disequalities,
        ih_rules=ihs,
    )


def _local_engine_for_clause(clause: Clause, engine: Engine) -> Engine:
    return engine.derive(_clause_context(clause))


def vars_in_term(term: Term) -> set[str]:
    """Collect variable names appearing in a term."""

    return {v.name for v in term_vars(term)}


def vars_in_clause(clause: Clause) -> set[str]:
    """Collect variable names appearing in a clause."""

    names = vars_in_term(clause.goal)
    for left, right in clause.assumptions + clause.disequalities:
        names |= vars_in_term(left)
        names |= vars_in_term(right)
    for ih in clause.ihs:
        names |= {v.name for v in rule_vars(ih)}
    return names


def _subst_ih(ih: Rule, subst: dict[Var, Term]) -> Rule:
    """Instantiate the rigid (clause-level) variables of an IH rule.

    Flexible variables are bound by the IH's implicit quantifier and are
    always fresh, so the substitution is restricted to rigid variables.
    """

    from .certify import HypProof

    restricted = {v: t for v, t in subst.items() if v in ih.rigid}
    if not restricted:
        return ih
    rigid: set[Var] = set()
    for v in ih.rigid:
        rigid |= term_vars(apply_subst(v, restricted))
    proof = ih.proof
    if isinstance(proof, HypProof):
        proof = HypProof(proof.hyp.subst_free(restricted), proof.flip, proof.eq_elim)
    return Rule(
        apply_subst(ih.lhs, restricted),
        apply_subst(ih.rhs, restricted),
        tuple(
            (apply_subst(left, restricted), apply_subst(right, restricted))
            for left, right in ih.conditions
        ),
        skip_decrease_check=True,
        name=ih.name,
        rigid=frozenset(rigid),
        proof=proof,
    )


def instantiate_clause(clause: Clause, subst: dict[Var, Term]) -> Clause:
    """Apply a substitution across assumptions, goal, and IH rules."""

    assumptions = tuple(
        (apply_subst(left, subst), apply_subst(right, subst))
        for left, right in clause.assumptions
    )
    disequalities = tuple(
        (apply_subst(left, subst), apply_subst(right, subst))
        for left, right in clause.disequalities
    )
    ihs = tuple(_subst_ih(ih, subst) for ih in clause.ihs)
    return Clause(assumptions, apply_subst(clause.goal, subst), disequalities, ihs)


def goal_equality(goal: Term) -> Optional[Tuple[Term, Term]]:
    """Extract ``(lhs, rhs)`` from an ``eq(lhs, rhs)`` goal."""

    match goal:
        case Fun("eq", (left, right)):
            return left, right
    return None


def fresh_var(base: str, used_names: set[str], sort: Optional[str] = None) -> Var:
    """Create a fresh variable name not present in ``used_names``."""

    counter = 0
    candidate = f"{base}_{counter}"
    while candidate in used_names:
        counter += 1
        candidate = f"{base}_{counter}"
    used_names.add(candidate)
    return V(candidate, sort)


# ---------------------------------------------------------------------------
# Induction
# ---------------------------------------------------------------------------


def _ih_mentions(ih: Rule, names: set[Var]) -> bool:
    hyp = _ih_hyp(ih)
    if hyp is None:
        return False
    return bool(hyp.free_vars() & names)


def _ih_rule(hyp: Hyp, index: int) -> Rule:
    """Turn an induction-hypothesis sequent hypothesis into a rewrite rule."""

    from .certify import HypProof

    conditions = tuple((p.lhs, p.rhs) for p in hyp.premises)
    concl = hyp.concl
    eq_goal = goal_equality(concl.lhs) if concl.rhs == true else None
    if eq_goal is not None:
        lhs, rhs = eq_goal
        proof = HypProof(hyp, eq_elim=True)
    else:
        lhs, rhs = concl.lhs, concl.rhs
        proof = HypProof(hyp)
    return Rule(
        lhs,
        rhs,
        conditions,
        skip_decrease_check=True,
        name=f"IH.{index}",
        rigid=hyp.free_vars(),
        proof=proof,
    )


def induction_step(
    clause: Clause, var: Var, engine: Engine, arbitrary: Sequence[Var] = ()
) -> Optional[Tuple[list[Clause], Combine, K.InductionPlan]]:
    """Structural induction on ``var`` (the kernel computes the cases).

    The motive is ``forall y. (H_x -> goal)`` where ``y`` are all other
    variables of the clause (except those of kept IHs) and ``H_x`` are the
    assumptions and disequalities mentioning ``var`` or ``y``: they become
    IH conditions. IHs mentioning ``var`` are dropped. ``arbitrary`` names
    more variables to generalize (Isabelle's ``arbitrary:``). Returns
    ``None`` when induction on ``var`` does not apply.
    """

    extra = {v for v in arbitrary if v != var}
    kept_ihs = tuple(ih for ih in clause.ihs if not _ih_mentions(ih, {var} | extra))
    base = replace(clause, ihs=kept_ihs)
    # Generalize every other variable of the goal and its assumptions (the
    # strongest IH): assumptions then become IH premises. Variables of kept
    # IHs stay fixed (the kernel requires it).
    ih_vars: set[Var] = set()
    for ih in kept_ihs:
        hyp = _ih_hyp(ih)
        if hyp is not None:
            ih_vars |= hyp.free_vars()
    clause_vars: set[Var] = set(term_vars(base.goal))
    for left, right in base.assumptions + base.disequalities:
        clause_vars |= term_vars(left) | term_vars(right)
    generalized = sorted(
        {v for v in clause_vars if v not in ih_vars and v != var} | (extra - ih_vars),
        key=lambda v: v.name,
    )
    target = clause_sequent(base)
    _sync_symbols(base, engine)
    try:
        plan = K.induction_obligations(engine.logic, target, var, generalized)
    except ValueError:
        return None

    motive = {var, *generalized}
    branches: list[Clause] = []
    for obligation, ctor_term in zip(plan.obligations, plan.constructor_terms):
        step = {var: ctor_term}

        def inst_pairs(pairs: Tuple[Tuple[Term, Term], ...]) -> Tuple[Tuple[Term, Term], ...]:
            return tuple(
                (apply_subst(l, step), apply_subst(r, step))
                if (term_vars(l) | term_vars(r)) & motive
                else (l, r)
                for l, r in pairs
            )

        assumptions = inst_pairs(base.assumptions)
        disequalities = inst_pairs(base.disequalities)
        partial = Clause(assumptions, apply_subst(base.goal, step), disequalities, kept_ihs)
        ih_hyps = sorted(obligation.hyps - clause_hyps(partial), key=str)
        new_ihs = tuple(_ih_rule(h, i) for i, h in enumerate(ih_hyps))
        branch = replace(partial, ihs=kept_ihs + new_ihs)
        if not clause_hyps(branch) <= obligation.hyps:
            raise ReplayError("induction branch does not match the kernel obligation")
        branches.append(branch)

    logic = engine.logic

    def combine(thms: Sequence[K.Theorem]) -> K.Theorem:
        return K.induct(plan, logic, list(thms))

    return branches, combine, plan


def case_split_step(
    clause: Clause, var: Var, engine: Engine
) -> Optional[Tuple[list[Clause], Combine]]:
    """Case analysis on a datatype variable: induction without using the
    induction hypotheses."""

    result = induction_step(clause, var, engine)
    if result is None:
        return None
    branches, combine, _ = result
    kept = set(clause.ihs)
    stripped = [replace(b, ihs=tuple(ih for ih in b.ihs if ih in kept)) for b in branches]
    return stripped, combine


# ---------------------------------------------------------------------------
# Substitution, renaming, and case analysis that keeps hypotheses
# ---------------------------------------------------------------------------


def clause_vars(clause: Clause) -> set[Var]:
    """The free variables of a clause, including those of its hypotheses."""

    out = set(term_vars(clause.goal))
    for left, right in clause.assumptions + clause.disequalities:
        out |= term_vars(left) | term_vars(right)
    for ih in clause.ihs:
        hyp = _ih_hyp(ih)
        if hyp is not None:
            out |= hyp.free_vars()
    return out


def substitute_clause(clause: Clause, subst: Dict[Var, Term]) -> Clause:
    """``clause`` with ``subst`` applied everywhere, induction hypotheses
    included (they keep their names)."""

    def pairs(items: Tuple[Tuple[Term, Term], ...]) -> Tuple[Tuple[Term, Term], ...]:
        return tuple((apply_subst(l, subst), apply_subst(r, subst)) for l, r in items)

    ihs: list[Rule] = []
    for ih in clause.ihs:
        hyp = _ih_hyp(ih)
        if hyp is None or not (hyp.free_vars() & set(subst)):
            ihs.append(ih)
        else:
            ihs.append(replace(_ih_rule(hyp.subst_free(subst), 0), name=ih.name))
    return Clause(
        pairs(clause.assumptions),
        apply_subst(clause.goal, subst),
        pairs(clause.disequalities),
        tuple(ihs),
    )


def rename_case_variables(
    clause: Clause,
    branches: Sequence[Clause],
    combine: Combine,
    constructor_terms: Sequence[Term],
    names: "Sequence[str] | Dict[str, Sequence[str]]",
) -> Tuple[list[Clause], Combine]:
    """Rename the fresh variables of case ``branches`` (the arguments of
    ``constructor_terms``) to ``names``: a flat list (across constructors, in
    order) or a mapping from constructor name to argument names. The
    theorems are mapped back by instantiation, which is exact because the
    new names are fresh."""

    if isinstance(names, dict):
        unknown = set(names) - {t.symbol for t in constructor_terms if isinstance(t, Fun)}
        if unknown:
            raise ValueError(f"Unknown constructor(s) in names: {', '.join(sorted(unknown))}")
    flat = list(names) if not isinstance(names, dict) else []
    total = sum(len(t.args) for t in constructor_terms if isinstance(t, Fun))
    if len(flat) > total:
        raise ValueError(f"{len(flat)} names given, but the cases introduce only {total} variable(s).")
    used = {v.name for v in clause_vars(clause)}
    renamings: list[Dict[Var, Var]] = []
    for ctor in constructor_terms:
        assert isinstance(ctor, Fun)
        wanted = list(names.get(ctor.symbol, ())) if isinstance(names, dict) else []
        renaming: Dict[Var, Var] = {}
        for arg in ctor.args:
            name = wanted.pop(0) if wanted else (flat.pop(0) if flat else None)
            if name is None or not isinstance(arg, Var) or name == arg.name:
                continue
            if name in used:
                raise ValueError(f"The name {name!r} is already used in the goal.")
            used.add(name)
            renaming[arg] = Var(name, arg.sort)
        renamings.append(renaming)
    renamed = [substitute_clause(b, dict(r)) for b, r in zip(branches, renamings)]

    def combine_renamed(thms: Sequence[K.Theorem]) -> K.Theorem:
        back = [
            K.inst(thm, {new: old for old, new in r.items()}) if r else thm
            for thm, r in zip(thms, renamings)
        ]
        return combine(back)

    return renamed, combine_renamed


def _swap_eqn(logic: K.LogicEnv, eqn: Eqn, to_new: K.Theorem, source: K.Theorem) -> K.Theorem:
    """From ``source: l = r`` and ``to_new: x = t``, prove ``l[x:=t] = r[x:=t]``."""

    left = _replace_thm(logic, eqn.lhs, to_new)
    right = _replace_thm(logic, eqn.rhs, to_new)
    return K.trans(K.sym(left), K.trans(source, right))


def _unswap_eqn(logic: K.LogicEnv, eqn: Eqn, to_new: K.Theorem, source: K.Theorem) -> K.Theorem:
    """From ``source: l[x:=t] = r[x:=t]`` and ``to_new: x = t``, prove ``l = r``."""

    left = _replace_thm(logic, eqn.lhs, to_new)
    right = _replace_thm(logic, eqn.rhs, to_new)
    return K.trans(left, K.trans(source, K.sym(right)))


def _transport_hyp(
    logic: K.LogicEnv, old: Hyp, var: Var, term: Term, to_new: K.Theorem, avoid: set[str]
) -> Tuple[K.Theorem, Tuple[Var, ...]]:
    """A proof of ``old[var := term]`` from ``old`` and ``to_new: var = term``,
    in the form :func:`K.cut` expects, with its binding variables."""

    used = set(avoid)
    binding = tuple(fresh_var(f"tr_{v.sort or 'x'}", used, v.sort) for v in old.bound)
    inst = dict(zip(old.bound, binding))
    premises = [p.subst(inst) for p in old.premises]
    old_premise_thms = [
        _unswap_eqn(logic, p, to_new, K.assume(logic, p.subst({var: term}))) for p in premises
    ]
    if old.bound or old.premises:
        concl = K.use_hyp(logic, old, inst, old_premise_thms)
    else:
        concl = K.assume(logic, old)
    return _swap_eqn(logic, old.concl.subst(inst), to_new, concl), binding


def case_analysis(
    clause: Clause, target: Term, engine: Engine
) -> Optional[Tuple[list[Clause], Combine, Tuple[Term, ...]]]:
    """Case analysis on ``target``, a datatype variable or term.

    Returns one branch per constructor ``C(a..)`` and the constructor terms.
    For a variable ``x``, ``x`` is replaced by ``C(a..)`` everywhere,
    induction hypotheses included (none are dropped). For a term, each
    branch assumes ``C(a..) = target``.
    """

    from .generalize import _fresh_var_for_term

    if isinstance(target, Var) and not any(_ih_mentions(ih, {target}) for ih in clause.ihs):
        result = induction_step(clause, target, engine)
        if result is None:
            return None
        branches, combine, plan = result
        kept = set(clause.ihs)
        stripped = [replace(b, ihs=tuple(ih for ih in b.ihs if ih in kept)) for b in branches]
        return stripped, combine, plan.constructor_terms

    with engine.var_context():
        fresh = _fresh_var_for_term(target, engine, {v.name for v in clause_vars(clause)})
    if fresh.sort is None:
        return None
    abstracted = replace(clause, assumptions=clause.assumptions + ((fresh, target),))
    result = induction_step(abstracted, fresh, engine)
    if result is None:
        return None
    branches, combine, plan = result
    kept = set(clause.ihs)
    branches = [replace(b, ihs=tuple(ih for ih in b.ihs if ih in kept)) for b in branches]
    logic = engine.logic

    def finish(thm: K.Theorem) -> K.Theorem:
        thm = K.inst(thm, {fresh: target})
        hyp = Hyp.plain(Eqn(target, target))
        return K.cut(thm, hyp, K.refl(logic, target)) if hyp in thm.hyps else thm

    if not isinstance(target, Var):
        return branches, lambda thms: finish(combine(thms)), plan.constructor_terms

    # Substitute the variable by the constructor term in each branch.
    substituted: list[Clause] = []
    backs: list[Back] = []
    for branch, ctor in zip(branches, plan.constructor_terms):
        eq_pair = (ctor, target)
        rest = replace(
            branch, assumptions=tuple(a for a in branch.assumptions if a != eq_pair)
        )
        new_branch = substitute_clause(rest, {target: ctor})
        substituted.append(new_branch)
        backs.append(_substitution_back(logic, rest, target, ctor, clause_vars(branch)))
    return (
        substituted,
        lambda thms: finish(combine([back(t) for back, t in zip(backs, thms)])),
        plan.constructor_terms,
    )


def _substitution_back(
    logic: K.LogicEnv, original: Clause, var: Var, term: Term, avoid: set[Var]
) -> Back:
    """From a theorem for ``original[var := term]``, a theorem for
    ``original`` plus the hypothesis ``term = var``."""

    eq_hyp = Hyp.plain(Eqn(term, var))
    old_hyps = {h.subst_free({var: term}): h for h in clause_hyps(original)}
    avoid_names = {v.name for v in avoid}

    def back(thm: K.Theorem) -> K.Theorem:
        to_new = K.sym(K.assume(logic, eq_hyp))  # var = term
        out = K.trans(_replace_thm(logic, original.goal, to_new), thm)
        for new_hyp in sorted(thm.hyps, key=str):
            old = old_hyps.get(new_hyp)
            if old is None or old == new_hyp:
                continue
            proof, binding = _transport_hyp(logic, old, var, term, to_new, avoid_names)
            out = K.cut(out, new_hyp, proof, binding)
        return out

    return back


def eliminate_constructor_equation(clause: Clause, engine: Engine) -> Optional[Tuple[Clause, Back]]:
    """For a variable ``x`` with two assumptions ``x = C(y..)`` and
    ``x = D(z..)`` (either way round; constructor patterns, built from
    constructors and variables only, not containing ``x``): the clause with
    ``x`` replaced by the first everywhere and that assumption dropped, and
    how to get back. The other assumption then becomes ``C(y..) = D(z..)``:
    a clash, or equations between the arguments.

    This is what inverting two derivations about the same ``x`` produces
    (``c = seq(c1, c2)`` and ``c = seq(c3, c4)``). A single such equation
    is left to congruence closure, and equations from generalization
    (``S(length(xs)) = d``) are not patterns."""

    logic = engine.logic
    constructors = logic.constructors

    def pattern(term: Term) -> bool:
        if isinstance(term, Var):
            return True
        return isinstance(term, Fun) and term.symbol in constructors and all(pattern(a) for a in term.args)

    candidates: list[Tuple[Tuple[Term, Term], Var, Term]] = []
    for pair in clause.assumptions:
        left, right = pair
        for var, term in ((right, left), (left, right)):
            if isinstance(var, Var) and isinstance(term, Fun) and pattern(term):
                if var not in term_vars(term):
                    candidates.append((pair, var, term))
    counts: Dict[Var, int] = {}
    for _, var, _ in candidates:
        counts[var] = counts.get(var, 0) + 1
    for pair, var, term in candidates:
        if counts[var] < 2:
            continue
        rest = replace(clause, assumptions=tuple(a for a in clause.assumptions if a != pair))
        new_clause = substitute_clause(rest, {var: term})
        back = _substitution_back(logic, rest, var, term, clause_vars(clause))
        if pair == (term, var):
            return new_clause, back

        def flipped(thm: K.Theorem, back: Back = back, var: Var = var, term: Term = term) -> K.Theorem:
            out = back(thm)
            hyp = Hyp.plain(Eqn(term, var))
            if hyp not in out.hyps:
                return out
            return K.cut(out, hyp, K.sym(K.assume(logic, Eqn(var, term))))

        return new_clause, flipped
    return None


def _blocked_on(pattern: Term, term: Term, constructors: Container[str]) -> Optional[set[Term]]:
    """Subterms of ``term`` sitting where ``pattern`` has a constructor but
    ``term`` has a variable or a non-constructor term: instantiating them
    could make ``pattern`` match. ``None`` on a constructor clash."""

    if isinstance(pattern, Var):
        return set()
    assert isinstance(pattern, Fun)
    if isinstance(term, Var):
        return {term}
    assert isinstance(term, Fun)
    if term.symbol not in constructors and pattern.symbol in constructors:
        return {term}
    if pattern.symbol != term.symbol or len(pattern.args) != len(term.args):
        return None
    out: set[Term] = set()
    for p, t in zip(pattern.args, term.args):
        found = _blocked_on(p, t, constructors)
        if found is None:
            return None
        out |= found
    return out


def _blocked_terms(clause: Clause, engine: Engine) -> list[Term]:
    """Variables, then stuck non-constructor terms, that block a
    definitional rule (goal first, then assumptions), each group in order
    of first occurrence."""

    defined = engine.logic.definitions
    constructors = engine.logic.constructors
    terms: list[Term] = [clause.goal]
    for left, right in clause.assumptions:
        terms.extend((left, right))
    found: list[Term] = []
    for term in terms:
        for sub in _subterms(term):
            if not (isinstance(sub, Fun) and sub.symbol in defined):
                continue
            rules = engine.index.get(sub)
            # A conditional rule may match without firing (``leq-total``
            # matches every ``leq`` term), so only unconditional ones count.
            if any(not rule.conditions and match_rule(rule, sub) is not None for rule in rules):
                continue
            for rule in rules:
                if not (isinstance(rule.lhs, Fun) and rule.lhs.symbol == sub.symbol):
                    continue
                blocked = _blocked_on(rule.lhs, sub, constructors)
                for item in sorted(blocked or (), key=str):
                    if item not in found:
                        found.append(item)
    return [t for t in found if isinstance(t, Var)] + [t for t in found if isinstance(t, Fun)]


def _abstract_term(clause: Clause, term: Term, var: Var) -> Clause:
    """``clause`` with every occurrence of ``term`` replaced by ``var``."""

    def swap(pairs: Tuple[Tuple[Term, Term], ...]) -> Tuple[Tuple[Term, Term], ...]:
        return tuple((_subst_term(l, term, var), _subst_term(r, term, var)) for l, r in pairs)

    return replace(
        clause,
        assumptions=swap(clause.assumptions),
        goal=_subst_term(clause.goal, term, var),
        disequalities=swap(clause.disequalities),
    )


def case_analysis_step(
    clause: Clause, target: Term, engine: Engine
) -> Optional[Tuple[list[Clause], Combine]]:
    """Case analysis on a blocking variable or term. A term is first
    generalized to a fresh variable (and instantiated back afterwards)."""

    if isinstance(target, Var):
        analysis = case_analysis(clause, target, engine)
        return None if analysis is None else (analysis[0], analysis[1])
    from .generalize import _fresh_var_for_term

    var = _fresh_var_for_term(target, engine, {v.name for v in clause_vars(clause)})
    if var.sort is None:
        return None
    cases = case_split_step(_abstract_term(clause, target, var), var, engine)
    if cases is None:
        return None
    branches, combine = cases
    return branches, lambda thms: K.inst(combine(thms), {var: target})


def induction_branches(clause: Clause, var: Var, engine: Engine) -> list[Clause]:
    """The base and step goals of structural induction on ``var``."""

    result = induction_step(clause, var, engine)
    return [] if result is None else result[0]


# ---------------------------------------------------------------------------
# Simplification
# ---------------------------------------------------------------------------


def simplify_clause(clause: Clause, engine: Engine) -> Clause:
    """Simplify assumptions and goal in one pass."""

    return simplify_clause_pf(clause, engine)[0]


def simplify_clause_with_stages(
    clause: Clause, engine: Engine
) -> tuple[Clause, list[tuple[str, Clause]]]:
    """Simplify a clause and return intermediate stage snapshots."""

    simplified, _, stages = _simplify(clause, engine)
    return simplified, stages


def simplify_clause_pf(clause: Clause, engine: Engine) -> Tuple[Clause, Back]:
    """Simplify a clause; also return how to prove it from the result."""

    simplified, back, _ = _simplify(clause, engine)
    return simplified, back


def _simplify(
    clause: Clause, engine: Engine
) -> tuple[Clause, Back, list[tuple[str, Clause]]]:
    stages: list[tuple[str, Clause]] = []
    current = clause
    back: Back = _identity
    base_engine = engine.derive()
    bridge = engine.bridge
    for _ in range(4):
        _validate_clause_sorts(current, engine, "clause")

        derivations: Dict[Hyp, Pf] = {}
        assumptions = _simplify_assumptions_pf(current.assumptions, base_engine, derivations)
        disequalities = _simplify_disequalities_pf(
            current.disequalities, base_engine, derivations
        )
        ihs = current.ihs
        literal_derivations: Dict[Hyp, Pf] = {}
        assumptions, disequalities = _split_literals(
            assumptions, disequalities, engine, literal_derivations
        )
        context_derivations: Dict[Hyp, Pf] = {}
        assumptions = _contextual_assumptions(
            assumptions, disequalities, ihs, engine, context_derivations
        )
        hyp_back = _compose(
            _discharger(derivations),
            _compose(_discharger(literal_derivations), _discharger(context_derivations)),
        )
        stage_clause = Clause(assumptions, current.goal, disequalities, ihs)
        stages.append(("assumptions", stage_clause))

        base_goal, goal_proof = base_engine.normalize_pf(stage_clause.goal)
        stage_clause = Clause(assumptions, base_goal, disequalities, ihs)
        stages.append(("rule-goal", stage_clause))

        local_engine = engine.derive(_build_context(assumptions, disequalities, ihs))
        contextual_goal, ctx_proof = local_engine.normalize_pf(base_goal)
        goal_proof = pf_trans(goal_proof, ctx_proof)
        stage_clause = Clause(assumptions, contextual_goal, disequalities, ihs)
        stages.append(("context-goal", stage_clause))

        eq_goal = goal_equality(contextual_goal)
        if eq_goal is not None and contextual_goal != true:
            proof = local_engine.holds(eq_goal[0], eq_goal[1])
            if proof is not None:
                goal_proof = pf_trans(goal_proof, bridge.eq_true(proof))
                stage_clause = Clause(assumptions, true, disequalities, ihs)
                stages.append(("context-solved", stage_clause))

        back = _compose(back, _compose(hyp_back, _goal_back(goal_proof, {})))
        if clause_solved(stage_clause) or stage_clause == current:
            return stage_clause, back, stages
        current = stage_clause

    return current, back, stages


_A = Var("prop_a", "Bool")
_B = Var("prop_b", "Bool")


def _literal_parts(left: Term, right: Term) -> Optional[list[Tuple[Term, Term, Eqn, Eqn]]]:
    """Simpler literals implied by a Boolean assumption ``left = right``.

    Returns ``(a, value, premise_pattern, concl_pattern)`` per part, where
    the patterns over ``_A``/``_B`` give the propositional lemma.
    """

    if left in (true, false) and isinstance(right, Fun):
        left, right = right, left
    if right not in (true, false) or not isinstance(left, Fun):
        return None
    value = right
    other = false if value == true else true
    symbol, args = left.symbol, left.args
    if symbol == "and" and value == true:
        premise = Eqn(App("and", _A, _B), true)
        return [(args[0], true, premise, Eqn(_A, true)), (args[1], true, premise, Eqn(_B, true))]
    if symbol == "or" and value == false:
        premise = Eqn(App("or", _A, _B), false)
        return [(args[0], false, premise, Eqn(_A, false)), (args[1], false, premise, Eqn(_B, false))]
    if symbol == "implies" and value == false:
        premise = Eqn(App("implies", _A, _B), false)
        return [(args[0], true, premise, Eqn(_A, true)), (args[1], false, premise, Eqn(_B, false))]
    if symbol == "not":
        return [(args[0], other, Eqn(App("not", _A), value), Eqn(_A, other))]
    return None


def _split_literals(
    assumptions: Tuple[Tuple[Term, Term], ...],
    disequalities: Tuple[Tuple[Term, Term], ...],
    engine: Engine,
    derivations: Dict[Hyp, Pf],
) -> Tuple[Tuple[Tuple[Term, Term], ...], Tuple[Tuple[Term, Term], ...]]:
    """Break Boolean assumptions into literals: ``and(a, b) = true`` gives
    ``a = true`` and ``b = true``; ``eq(l, r) = true`` gives ``l = r`` and
    ``eq(l, r) = false`` the disequality ``l != r``; likewise for ``or``,
    ``not``, and ``implies``."""

    from .certify import prop_lemma

    logic = engine.logic
    out: list[Tuple[Term, Term]] = []
    diseqs = list(disequalities)
    pending = list(assumptions)
    while pending:
        left, right = pending.pop(0)
        source = Hyp.plain(Eqn(left, right))
        flipped = left in (true, false) and isinstance(right, Fun)
        lhs, value = (right, left) if flipped else (left, right)
        if isinstance(lhs, Fun) and lhs.symbol == "eq" and value in (true, false):
            a, b = lhs.args
            oriented = _oriented_builder(logic, source, flipped)
            if value == true:
                derivations.setdefault(Hyp.plain(Eqn(a, b)), Pf(a, b, _eq_elim_of(oriented)))
                pending.append((a, b))
            else:
                if (a, b) not in diseqs:
                    diseqs.append((a, b))
                derivations.setdefault(Hyp.plain(Eqn(lhs, false)), Pf(lhs, false, oriented))
            continue
        if (
            isinstance(left, Fun)
            and isinstance(right, Fun)
            and left.symbol == right.symbol
            and left.symbol in logic.constructors
            and left.args
        ):
            # C(a..) = C(b..): the arguments are equal.
            for index, (a, b) in enumerate(zip(left.args, right.args)):
                if a == b:
                    continue
                derivations.setdefault(
                    Hyp.plain(Eqn(a, b)), Pf(a, b, _injective_of(logic, source, index))
                )
                pending.append((a, b))
            continue
        parts = _literal_parts(left, right)
        if parts is None:
            if (left, right) not in out:
                out.append((left, right))
            continue
        assert isinstance(lhs, Fun)
        for term, part_value, premise, concl in parts:
            subst: Dict[Var, Term] = {_A: lhs.args[0]}
            if len(lhs.args) > 1:
                subst[_B] = lhs.args[1]

            def build(
                premise: Eqn = premise,
                concl: Eqn = concl,
                subst: Dict[Var, Term] = subst,
                s: Hyp = source,
                f: bool = flipped,
            ) -> K.Theorem:
                lemma = K.inst(prop_lemma(logic, [premise], concl), subst)
                return K.cut(lemma, Hyp.plain(premise.subst(subst)), _oriented_thm(logic, s, f))

            derivations.setdefault(Hyp.plain(Eqn(term, part_value)), Pf(term, part_value, build))
            pending.append((term, part_value))
    return tuple(out), tuple(diseqs)


def _injective_of(logic: K.LogicEnv, hyp: Hyp, index: int) -> Callable[[], K.Theorem]:
    return lambda: K.injective(K.assume(logic, hyp), index)


def _eq_elim_of(build: Callable[[], K.Theorem]) -> Callable[[], K.Theorem]:
    return lambda: K.eq_elim(build())


def _oriented_builder(
    logic: K.LogicEnv, hyp: Hyp, flipped: bool
) -> Callable[[], K.Theorem]:
    return lambda: _oriented_thm(logic, hyp, flipped)


def _oriented_thm(logic: K.LogicEnv, hyp: Hyp, flipped: bool) -> K.Theorem:
    """``hyp |- l = r`` (or ``r = l`` when ``flipped``)."""

    thm = K.assume(logic, hyp)
    return K.sym(thm) if flipped else thm


def _contextual_assumptions(
    assumptions: Tuple[Tuple[Term, Term], ...],
    disequalities: Tuple[Tuple[Term, Term], ...],
    ihs: Tuple[Rule, ...],
    engine: Engine,
    derivations: Dict[Hyp, Pf],
) -> Tuple[Tuple[Term, Term], ...]:
    """Simplify each compound assumption using the others (processed in
    order; earlier results serve as context for later ones). Assumptions
    that become trivial are dropped."""

    if len(assumptions) < 2:
        return assumptions
    out: list[Tuple[Term, Term]] = []
    for index, (left, right) in enumerate(assumptions):
        if isinstance(left, Var) or isinstance(right, Var):
            out.append((left, right))
            continue
        others = tuple(out) + assumptions[index + 1 :]
        local = engine.derive(_build_context(others, disequalities, ihs))
        left_nf, left_pf = local.normalize_pf(left)
        right_nf, right_pf = local.normalize_pf(right)
        if left_nf == right_nf:
            continue
        if (left_nf, right_nf) == (left, right):
            out.append((left, right))
            continue
        a, b, swapped = _oriented(left_nf, right_nf)
        proof = pf_trans(pf_sym(left_pf), pf_trans(engine.bridge.assume(left, right), right_pf))
        derivations.setdefault(Hyp.plain(Eqn(a, b)), pf_sym(proof) if swapped else proof)
        out.append((a, b))
    return tuple(out)


def _normalize_with_rules_only(term: Term, engine: Engine) -> Term:
    return engine.derive().normalize(term)


def _oriented(left: Term, right: Term) -> Tuple[Term, Term, bool]:
    if _term_key(left) <= _term_key(right):
        return left, right, False
    return right, left, True


def _simplify_assumptions_pf(
    assumptions: Tuple[Tuple[Term, Term], ...],
    base_engine: Engine,
    derivations: Dict[Hyp, Pf],
) -> Tuple[Tuple[Term, Term], ...]:
    bridge = base_engine.bridge
    seen: set[tuple[Term, Term]] = set()
    out: list[tuple[Term, Term]] = []
    for left, right in assumptions:
        left_nf, left_pf = base_engine.normalize_pf(left)
        right_nf, right_pf = base_engine.normalize_pf(right)
        if left_nf == right_nf:
            continue
        a, b, swapped = _oriented(left_nf, right_nf)
        if (a, b) in seen:
            continue
        seen.add((a, b))
        out.append((a, b))
        hyp = Hyp.plain(Eqn(a, b))
        if hyp != Hyp.plain(Eqn(left, right)) and hyp not in derivations:
            proof = pf_trans(pf_sym(left_pf), pf_trans(bridge.assume(left, right), right_pf))
            derivations[hyp] = pf_sym(proof) if swapped else proof
    return tuple(out)


def _simplify_disequalities_pf(
    disequalities: Tuple[Tuple[Term, Term], ...],
    base_engine: Engine,
    derivations: Dict[Hyp, Pf],
) -> Tuple[Tuple[Term, Term], ...]:
    """Normalize both sides. ``C(..a..) != C(..b..)`` becomes ``a != b`` if
    the other arguments are the same; ``C(..) != D(..)`` says nothing."""

    bridge = base_engine.bridge
    seen: set[tuple[Term, Term]] = set()
    out: list[tuple[Term, Term]] = []
    for left, right in disequalities:
        left_nf, left_pf = base_engine.normalize_pf(left)
        right_nf, right_pf = base_engine.normalize_pf(right)
        to_nf = bridge.cong("eq", [left_pf, right_pf])
        while (injected := bridge.injective_eq(left_nf, right_nf)) is not None:
            assert isinstance(injected.rhs, Fun)
            left_nf, right_nf = injected.rhs.args
            to_nf = pf_trans(to_nf, injected)
        if bridge.distinct(left_nf, right_nf) is not None:
            continue
        a, b, swapped = _oriented(left_nf, right_nf)
        if (a, b) in seen:
            continue
        seen.add((a, b))
        out.append((a, b))
        hyp = Hyp.plain(Eqn(App("eq", a, b), false))
        if hyp != Hyp.plain(Eqn(App("eq", left, right), false)) and hyp not in derivations:
            proof = pf_trans(pf_sym(to_nf), bridge.assume(App("eq", left, right), false))
            if swapped:
                proof = pf_trans(bridge.eq_comm(a, b), proof)
            derivations[hyp] = proof
    return tuple(out)


def clause_solved(clause: Clause) -> bool:
    """Return whether the clause is discharged (goal is ``true``)."""

    return clause.goal == true


def clause_is_unsatisfiable(clause: Clause, engine: Engine) -> bool:
    """Return True if clause contains a contradiction between assumptions and disequalities.

    A contradiction occurs when a disequality (lhs ≠ rhs) is provably true
    under the contextual equalities from assumptions.
    """
    return _contradiction(clause, engine) is not None


def _contradiction(clause: Clause, engine: Engine) -> Optional[Callable[[], K.Theorem]]:
    """If a disequality ``a != b`` is contradicted by the assumptions, a way
    to prove the clause (anything follows from ``true = false``)."""

    logic = engine.logic
    for left, right in clause.assumptions:
        # An assumption equating distinct constructors is absurd.
        if engine.bridge.distinct(left, right) is not None:

            def from_clash(left: Term = left, right: Term = right) -> K.Theorem:
                return K.explode(K.assume(logic, Eqn(left, right)), Eqn(clause.goal, true))

            return from_clash
    if not clause.disequalities:
        return None
    # Decide the equality from the assumptions alone (with the disequality in
    # context, ``holds`` would refuse to equate its two sides).
    local = engine.derive(_build_context(clause.assumptions, (), clause.ihs))
    for left, right in clause.disequalities:
        proof = local.holds(left, right)
        if proof is None:
            continue
        diseq = engine.bridge.assume(App("eq", left, right), false)
        is_true = engine.bridge.eq_true(proof)

        def build(is_true: Pf = is_true, diseq: Pf = diseq) -> K.Theorem:
            absurd = K.trans(K.sym(force(is_true)), force(diseq))
            return K.explode(absurd, Eqn(clause.goal, true))

        return build
    return None


# ---------------------------------------------------------------------------
# Replacing subterms
# ---------------------------------------------------------------------------


def _term_contains(term: Term, sub: Term) -> bool:
    """Return True if ``sub`` appears structurally anywhere inside ``term``."""
    if term == sub:
        return True
    match term:
        case Fun(_, args):
            return any(_term_contains(arg, sub) for arg in args)
        case _:
            return False


def _subst_term(term: Term, from_term: Term, to_term: Term) -> Term:
    """Replace every structural occurrence of ``from_term`` in ``term`` with ``to_term``."""
    if term == from_term:
        return to_term
    match term:
        case Var():
            return term
        case Fun(symbol, args):
            new_args = tuple(_subst_term(arg, from_term, to_term) for arg in args)
            if new_args == args:
                return term
            return Fun(symbol, new_args)
    raise TypeError(f"Unsupported term type: {type(term)!r}")


def _subst_term_pf(term: Term, proof: Pf, engine: Engine) -> Pf:
    """``term = term[proof.lhs := proof.rhs]`` (every occurrence)."""

    if term == proof.lhs:
        return proof
    if isinstance(term, Fun) and _term_contains(term, proof.lhs):
        return engine.bridge.cong(
            term.symbol, [_subst_term_pf(arg, proof, engine) for arg in term.args]
        )
    return engine.bridge.refl(term)


def _replace_matching_pf(
    term: Term, rule: Rule, local: Optional[Engine], engine: Engine
) -> Pf:
    """Replace every subterm matching ``rule`` (outermost first)."""

    subst = match_rule(rule, term)
    if subst is not None and (rule.proof is None or rule.proof.can_apply(subst)):
        conditions: Optional[list[Pf]] = []
        if rule.conditions:
            conditions = (
                local.conditions_hold(rule.conditions, subst) if local is not None else None
            )
        if conditions is not None:
            return engine.bridge.rule_step(
                rule, subst, conditions, term, apply_subst(rule.rhs, subst)
            )
    if isinstance(term, Fun):
        return engine.bridge.cong(
            term.symbol, [_replace_matching_pf(arg, rule, local, engine) for arg in term.args]
        )
    return engine.bridge.refl(term)


# ---------------------------------------------------------------------------
# Fertilization, forward chaining, splitting
# ---------------------------------------------------------------------------


def fertilize_clause(clause: Clause, engine: Engine) -> Optional[Clause]:
    """Apply fertilization: substitute a hypothesis equality structurally into the goal."""

    result = fertilize_clause_pf(clause, engine)
    return None if result is None else result[0]


def fertilize_clause_pf(clause: Clause, engine: Engine) -> Optional[Tuple[Clause, Back]]:
    """Fertilization with a proof.

    For each assumption ``eq(lhs, rhs)``, try replacing every occurrence of
    ``lhs`` with ``rhs`` in the goal (forward), and every occurrence of ``rhs``
    with ``lhs`` (backward). Then try the induction hypotheses in either
    direction. Returns the first simplified clause where the goal changed.

    This complements contextual rewriting, which only orients each
    assumption one way, and replaces all occurrences at once.
    """
    if goal_equality(clause.goal) is None and clause.goal != true and clause.goal != false:
        return None
    bridge = engine.bridge

    def finish(goal_proof: Pf) -> Optional[Tuple[Clause, Back]]:
        candidate = replace(clause, goal=goal_proof.rhs)
        simplified, back = simplify_clause_pf(candidate, engine)
        if clause_solved(simplified) or simplified.goal != clause.goal:
            return simplified, _compose(_goal_back(goal_proof, {}), back)
        return None

    for lhs, rhs in clause.assumptions:
        if lhs == rhs:
            continue
        # Skip pure variable substitutions — already handled by simplification.
        if isinstance(lhs, Var) or isinstance(rhs, Var):
            continue
        fact = bridge.assume(lhs, rhs)
        for proof in (fact, pf_sym(fact)):
            if not _term_contains(clause.goal, proof.lhs):
                continue
            goal_proof = _subst_term_pf(clause.goal, proof, engine)
            if goal_proof.rhs == clause.goal:
                continue
            found = finish(goal_proof)
            if found is not None:
                return found

    # Cross-fertilization with induction hypotheses: use the IH equation in
    # either direction, instantiating its flexible variables by matching.
    local: Optional[Engine] = None
    for ih in clause.ihs:
        for directed in (ih, ih.flipped()):
            if isinstance(directed.lhs, Var):
                continue
            if ih.conditions and local is None:
                local = _local_engine_for_clause(clause, engine)
            goal_proof = _replace_matching_pf(clause.goal, directed, local, engine)
            if goal_proof.rhs == clause.goal:
                continue
            found = finish(goal_proof)
            if found is not None:
                return found
    return None


def _matching_subterms(
    pattern: Term, term: Term
) -> list[tuple[Term, dict[Var, Term]]]:
    """Return every subterm of ``term`` that matches ``pattern``."""

    matches: list[tuple[Term, dict[Var, Term]]] = []
    subst = match(pattern, term)
    if subst is not None:
        matches.append((term, subst))
    if isinstance(term, Fun):
        for arg in term.args:
            matches.extend(_matching_subterms(pattern, arg))
    return matches


def forward_chain_clause(clause: Clause, engine: Engine) -> Optional[Clause]:
    """Add local equalities from forward-chaining-class rules."""

    result = forward_chain_clause_pf(clause, engine)
    return None if result is None else result[0]


def _forward_hypotheses(clause: Clause, engine: Engine) -> list[Tuple[Tuple[Term, Term], Pf]]:
    """Conclusions of conditional hypotheses (induction hypotheses and
    applied lemmas) whose conditions all match assumptions.

    A hypothesis such as ``t1 = t2 if ceval(d, c, s, t1), ceval(d', c, s, t2)``
    can't rewrite (its left-hand side is a variable); it is used forwards:
    when both conditions are assumptions, ``t1 = t2`` (instantiated) is
    added."""

    out: list[Tuple[Tuple[Term, Term], Pf]] = []
    assumptions = list(clause.assumptions)

    def extend(
        rule: Rule, conditions: Sequence[Tuple[Term, Term]], subst: Dict[Var, Term], proofs: list[Pf]
    ) -> None:
        if len(out) >= 20:
            return
        if not conditions:
            if not rule_vars(rule) <= set(subst):
                return
            left, right = apply_subst(rule.lhs, subst), apply_subst(rule.rhs, subst)
            out.append(((left, right), engine.bridge.rule_step(rule, subst, proofs, left, right)))
            return
        (cond_left, cond_right), rest = conditions[0], conditions[1:]
        for hyp_left, hyp_right in assumptions:
            found = match(cond_left, hyp_left, dict(subst))
            if found is not None:
                found = match(cond_right, hyp_right, found)
            if found is not None:
                extend(rule, rest, found, proofs + [engine.bridge.assume(hyp_left, hyp_right)])

    for rule in clause.ihs:
        if rule.conditions:
            extend(rule, rule.conditions, {v: v for v in rule.rigid}, [])
    return out


def forward_chain_clause_pf(
    clause: Clause, engine: Engine
) -> Optional[Tuple[Clause, Back]]:
    """Forward chaining with a proof.

    When a forward-chaining rule's left-hand side matches the goal or any
    assumption subterm, add the instantiated equality as a new assumption.
    """

    theory = engine.theory
    entries = (
        theory.list_named_rule_entries(rule_class=RuleClass.FORWARD_CHAINING)
        if theory is not None
        else {}
    )

    seen = set(clause.assumptions)
    additions: list[tuple[Term, Term]] = []
    derivations: Dict[Hyp, Pf] = {}
    for pair, proof in _forward_hypotheses(clause, engine):
        if pair[0] == pair[1] or pair in seen:
            continue
        seen.add(pair)
        additions.append(pair)
        derivations[Hyp.plain(Eqn(*pair))] = proof
    targets = [clause.goal]
    for left, right in clause.assumptions:
        targets.extend((left, right))
    local: Optional[Engine] = None

    for entry in entries.values():
        rule = entry.rule
        for target in targets:
            for matched_term, subst in _matching_subterms(rule.lhs, target):
                conditions: Optional[list[Pf]] = []
                if rule.conditions:
                    if local is None:
                        local = _local_engine_for_clause(clause, engine)
                    conditions = local.conditions_hold(rule.conditions, subst)
                if conditions is None:
                    continue
                derived = apply_subst(rule.rhs, subst)
                pair = (matched_term, derived)
                if pair[0] == pair[1] or pair in seen:
                    continue
                seen.add(pair)
                additions.append(pair)
                derivations[Hyp.plain(Eqn(matched_term, derived))] = engine.bridge.rule_step(
                    rule, subst, conditions, matched_term, derived
                )

    if not additions:
        return None
    out = replace(clause, assumptions=clause.assumptions + tuple(additions))
    return out, _goal_back(engine.bridge.refl(clause.goal), derivations)


def _find_if(term: Term) -> Optional[Fun]:
    """The outermost-leftmost ``if`` subterm with an undecided condition."""

    if isinstance(term, Fun):
        if term.symbol == "if" and len(term.args) == 3 and term.args[0] not in (true, false):
            return term
        for arg in term.args:
            found = _find_if(arg)
            if found is not None:
                return found
    return None


def split_clause(clause: Clause) -> list[Clause]:
    """Split on an ``if`` in the goal (at the top or nested): one branch
    assumes the condition and takes the then-part, the other assumes its
    negation and takes the else-part."""

    ite = _find_if(clause.goal)
    if ite is None:
        return [clause]
    cond, then_branch, else_branch = ite.args
    then_goal = _subst_term(clause.goal, ite, then_branch)
    else_goal = _subst_term(clause.goal, ite, else_branch)
    match cond:
        case Fun("eq", (left, right)):
            return [
                replace(
                    clause,
                    assumptions=clause.assumptions + ((left, right),),
                    goal=then_goal,
                ),
                replace(
                    clause,
                    goal=else_goal,
                    disequalities=clause.disequalities + ((left, right),),
                ),
            ]
    return [
        replace(clause, assumptions=clause.assumptions + ((cond, true),), goal=then_goal),
        replace(clause, assumptions=clause.assumptions + ((cond, false),), goal=else_goal),
    ]


def _replace_thm(logic: K.LogicEnv, term: Term, eqthm: K.Theorem) -> K.Theorem:
    """``term = term[a := b]`` (every occurrence) from ``eqthm: a = b``."""

    if term == eqthm.lhs:
        return eqthm
    if isinstance(term, Fun) and _term_contains(term, eqthm.lhs):
        return K.cong(logic, term.symbol, [_replace_thm(logic, a, eqthm) for a in term.args])
    return K.refl(logic, term)


def split_combine(clause: Clause, engine: Engine) -> Combine:
    """How to prove an ``if`` goal from the two :func:`split_clause` branches."""

    logic = engine.logic
    goal = clause.goal
    ite = _find_if(goal)
    assert ite is not None
    cond, then_branch, else_branch = ite.args
    defs = logic.definition_theorems("if")
    x, y = Var("x"), Var("y")

    def case(thm: K.Theorem, value: Term, index: int) -> K.Theorem:
        hyp = K.assume(logic, Eqn(cond, value))
        to_branch = K.trans(
            K.cong(logic, "if", [hyp, K.refl(logic, then_branch), K.refl(logic, else_branch)]),
            K.inst(defs[index], {x: then_branch, y: else_branch}),
        )
        return K.trans(_replace_thm(logic, goal, to_branch), thm)

    def combine(thms: Sequence[K.Theorem]) -> K.Theorem:
        on_true, on_false = thms
        if isinstance(cond, Fun) and cond.symbol == "eq":
            left, right = cond.args
            eq_hyp = Hyp.plain(Eqn(left, right))
            if eq_hyp in on_true.hyps:
                on_true = K.cut(
                    on_true, eq_hyp, K.eq_elim(K.assume(logic, Eqn(cond, true)))
                )
        return K.bool_cases(cond, case(on_true, true, 0), case(on_false, false, 1))

    return combine


def _def_step(logic: K.LogicEnv, symbol: str, index: int, target: Term) -> K.Theorem:
    """The ``index``-th defining equation of ``symbol``, instantiated so its
    left-hand side is ``target``."""

    thm = logic.definition_theorems(symbol)[index]
    subst = match(thm.lhs, target)
    if subst is None:
        raise ReplayError(f"{target} is not an instance of {thm.lhs}")
    return K.inst(thm, subst)


def _hyp_pair(term: Term, value: Term) -> Tuple[str, Tuple[Term, Term]]:
    """How the clause records ``term = value`` for a Boolean ``term``:
    ``eq(l, r) = true`` as the assumption ``l = r``, ``eq(l, r) = false``
    as the disequality ``l != r``, anything else as an assumption."""

    if isinstance(term, Fun) and term.symbol == "eq" and len(term.args) == 2:
        left, right = term.args
        return ("assumption" if value == true else "disequality", (left, right))
    return ("assumption", (term, value))


def _with_hyp(clause: Clause, term: Term, value: Term, goal: Term) -> Clause:
    kind, pair = _hyp_pair(term, value)
    if kind == "assumption":
        return replace(clause, assumptions=clause.assumptions + (pair,), goal=goal)
    return replace(clause, disequalities=clause.disequalities + (pair,), goal=goal)


def _as_bool_hyp(logic: K.LogicEnv, thm: K.Theorem, term: Term) -> K.Theorem:
    """Replace a hypothesis ``l = r`` (recorded for ``eq(l, r) = true``) by
    ``eq(l, r) = true`` itself, so ``bool_cases`` can discharge it."""

    if isinstance(term, Fun) and term.symbol == "eq" and len(term.args) == 2:
        hyp = Hyp.plain(Eqn(term.args[0], term.args[1]))
        if hyp in thm.hyps:
            thm = K.cut(thm, hyp, K.eq_elim(K.assume(logic, Eqn(term, true))))
    return thm


def decompose_clause(
    clause: Clause, engine: Engine
) -> Optional[Tuple[list[Clause], Combine]]:
    """Break a goal built from ``implies``/``and``/``or``/``not``:

    * ``implies(a, b)``: prove ``b`` assuming ``a``;
    * ``and(a, b)``: prove ``a`` and ``b``;
    * ``or(a, b)``: prove ``b`` assuming ``a`` is false;
    * ``not(a)``: prove ``a = false``.
    """

    goal = clause.goal
    if not (isinstance(goal, Fun) and goal.symbol in ("implies", "and", "or", "not")):
        return None
    logic = engine.logic

    def cong_first(value: Term) -> K.Theorem:
        """``goal = goal[arg0 := value]`` from the hypothesis ``arg0 = value``."""

        assert isinstance(goal, Fun)
        first = goal.args[0]
        args = [K.assume(logic, Eqn(first, value))] + [K.refl(logic, a) for a in goal.args[1:]]
        return K.cong(logic, goal.symbol, args)

    if goal.symbol == "implies":
        premise, conclusion = goal.args

        def combine_implies(thms: Sequence[K.Theorem]) -> K.Theorem:
            (thm,) = thms
            on_true = K.trans(
                K.trans(cong_first(true), _def_step(logic, "implies", 0, Fun("implies", (true, conclusion)))),
                _as_bool_hyp(logic, thm, premise),
            )
            on_false = K.trans(
                cong_first(false), _def_step(logic, "implies", 1, Fun("implies", (false, conclusion)))
            )
            return K.bool_cases(premise, on_true, on_false)

        return [_with_hyp(clause, premise, true, conclusion)], combine_implies

    if goal.symbol == "and":
        left, right = goal.args

        def combine_and(thms: Sequence[K.Theorem]) -> K.Theorem:
            both = K.cong(logic, "and", list(thms))
            return K.trans(both, _def_step(logic, "and", 0, Fun("and", (true, true))))

        return [replace(clause, goal=left), replace(clause, goal=right)], combine_and

    if goal.symbol == "or":
        left, right = goal.args

        def combine_or(thms: Sequence[K.Theorem]) -> K.Theorem:
            (thm,) = thms
            on_true = K.trans(cong_first(true), _def_step(logic, "or", 0, Fun("or", (true, right))))
            on_false = K.trans(
                K.trans(cong_first(false), _def_step(logic, "or", 1, Fun("or", (false, right)))),
                thm,
            )
            return K.bool_cases(left, on_true, on_false)

        return [_with_hyp(clause, left, false, right)], combine_or

    (inner,) = goal.args

    def combine_not(thms: Sequence[K.Theorem]) -> K.Theorem:
        (thm,) = thms
        is_false = K.eq_elim(thm)
        return K.trans(
            K.cong(logic, "not", [is_false]), _def_step(logic, "not", 1, Fun("not", (false,)))
        )

    return [replace(clause, goal=App("eq", inner, false))], combine_not


# ---------------------------------------------------------------------------
# Generalization and destructor elimination
# ---------------------------------------------------------------------------


def _abstraction_back(clause: Clause, abstracted: Clause, engine: Engine) -> Back:
    """Back function for a step that replaced terms ``t`` by fresh variables
    ``v`` and added ``v = t`` assumptions: instantiate ``v := t``."""

    original_vars: set[Var] = set(term_vars(clause.goal))
    for left, right in clause.assumptions + clause.disequalities:
        original_vars |= term_vars(left) | term_vars(right)
    subst: Dict[Var, Term] = {}
    for left, right in abstracted.assumptions:
        if isinstance(left, Var) and left not in original_vars:
            subst.setdefault(left, right)
    logic = engine.logic

    def back(thm: K.Theorem) -> K.Theorem:
        thm = K.inst(thm, subst)
        for term in subst.values():
            hyp = Hyp.plain(Eqn(term, term))
            if hyp in thm.hyps:
                thm = K.cut(thm, hyp, K.refl(logic, term))
        return thm

    return back


# ---------------------------------------------------------------------------
# Tactic steps (used by ProofSession)
# ---------------------------------------------------------------------------


def exact_step(clause: Clause, engine: Engine) -> K.Theorem:
    """A theorem for ``clause`` when its goal is ``true`` or follows from the
    assumptions by rewriting and congruence closure."""

    if clause_solved(clause):
        return solved_theorem(engine)
    eq_goal = goal_equality(clause.goal)
    if eq_goal is not None:
        proof = _local_engine_for_clause(clause, engine).holds(*eq_goal)
        if proof is not None:
            return force(engine.bridge.eq_true(proof))
    raise ValueError("Goal is not solved and does not follow from assumptions.")


def _rewrite_first_pf(term: Term, rule: Rule, engine: Engine) -> Optional[Pf]:
    step = engine.rewrite_once(term, rule)
    if step is not None:
        return step[1]
    if isinstance(term, Fun):
        for index, arg in enumerate(term.args):
            inner = _rewrite_first_pf(arg, rule, engine)
            if inner is not None:
                proofs = [engine.bridge.refl(a) for a in term.args]
                proofs[index] = inner
                return engine.bridge.cong(term.symbol, proofs)
    return None


def _rewrite_all_pf(term: Term, rule: Rule, engine: Engine) -> Pf:
    proof = engine.bridge.refl(term)
    for _ in range(engine.fuel):
        step = engine.rewrite_once(term, rule)
        if step is not None:
            proof = pf_trans(proof, step[1])
            term = step[0]
            continue
        if isinstance(term, Fun) and term.args:
            inner = [_rewrite_all_pf(arg, rule, engine) for arg in term.args]
            if any(not p.is_refl for p in inner):
                step_pf = engine.bridge.cong(term.symbol, inner)
                proof = pf_trans(proof, step_pf)
                term = step_pf.rhs
                continue
        break
    return proof


def rewrite_step(
    clause: Clause, rule: Rule, engine: Engine, mode: str = "root"
) -> Tuple[Clause, Back]:
    """Rewrite the goal with ``rule``: at the root (``"root"``), at the first
    matching subterm (``"first"``), or everywhere (``"all"``)."""

    _validate_rule_sorts(rule, engine, "rewrite step")
    local = _local_engine_for_clause(clause, engine)
    if mode == "root":
        step = local.rewrite_once(clause.goal, rule)
        proof = None if step is None else step[1]
    elif mode == "first":
        proof = _rewrite_first_pf(clause.goal, rule, local)
    elif mode == "all":
        proof = _rewrite_all_pf(clause.goal, rule, local)
    else:
        raise ValueError(f"Unknown rewrite mode {mode!r}.")
    if proof is None:
        raise ValueError("Rewrite rule does not apply to current goal or its subterms.")
    out = replace(clause, goal=proof.rhs)
    _validate_clause_sorts(out, engine, "rewrite result")
    return out, _goal_back(proof, {})


# ---------------------------------------------------------------------------
# Waterfall
# ---------------------------------------------------------------------------


def _select_induction_scheme(
    engine: Engine,
    var: Var,
    scheme: Optional[InductionScheme] = None,
    scheme_name: Optional[str] = None,
) -> InductionScheme:
    """Resolve the induction scheme for ``var``, raising on caller errors."""

    chosen = scheme
    if chosen is None and scheme_name is not None:
        chosen = get_induction_scheme(engine, scheme_name)
        if chosen is None:
            raise ValueError(
                f"Unknown induction scheme {scheme_name!r}. "
                f"Registered schemes: {sorted(engine.schemes) or '<none>'}."
            )
    if chosen is None and var.sort is not None:
        chosen = _get_scheme_for_sort(engine, var.sort)
    if chosen is None:
        registered = ", ".join(
            f"{s.name!r} (sort {s.sort!r})" for s in engine.schemes.values()
        )
        raise ValueError(
            f"No induction scheme found for variable {var.name!r} with sort "
            f"{var.sort!r}. Registered schemes: {registered or '<none>'}. "
            "Install a theory providing one, or pass scheme=/scheme_name=."
        )
    if not var_matches_scheme(var, chosen):
        raise ValueError(
            f"Induction variable {var.name!r} has sort {var.sort!r} but scheme "
            f"{chosen.name!r} expects sort {chosen.sort!r}."
        )
    return chosen


def _require_var_in_clause(clause: Clause, var: Var) -> None:
    occurring = set(_vars_in_clause(clause))
    if var in occurring:
        return
    other_sorts = sorted({repr(v.sort) for v in occurring if v.name == var.name})
    if other_sorts:
        raise ValueError(
            f"Induction variable {var.name!r} with sort {var.sort!r} does not occur "
            f"in the clause; the clause uses {var.name!r} with sort "
            f"{', '.join(other_sorts)}. Rebuild the goal after changing a "
            "variable's sort."
        )
    raise ValueError(
        f"Induction variable {var.name!r} does not occur in the clause."
    )


def _validate_induction_request(
    clause: Clause,
    engine: Engine,
    var: Optional[Var],
    scheme: Optional[InductionScheme],
    scheme_name: Optional[str],
    auto_induction: bool,
) -> Optional[InductionScheme]:
    """Check explicit induction arguments up front so mistakes raise instead of
    silently proving nothing. Returns the resolved scheme when ``var`` is given."""

    if var is None:
        if (scheme is not None or scheme_name is not None) and not auto_induction:
            raise ValueError(
                "An induction scheme was provided without var=; pass the "
                "induction variable as well."
            )
        if auto_induction:
            choose_induction_var(clause, engine)
        return None
    chosen = _select_induction_scheme(engine, var, scheme, scheme_name)
    _require_var_in_clause(clause, var)
    return chosen


def _resolve_waterfall_induction_target(
    clause: Clause,
    engine: Engine,
    var: Optional[Var],
    scheme: Optional[InductionScheme],
    auto_induction: bool,
    proof_node: Optional[ProofNode],
) -> tuple[Optional[Var], Optional[InductionScheme]]:
    if var is not None and scheme is not None:
        if var in set(_vars_in_clause(clause)):
            return var, scheme
        # The variable was consumed by an earlier induction or case split.
        var = None
    if not auto_induction:
        return None, None
    try:
        auto_var = choose_induction_var(clause, engine)
    except ValueError:
        return None, None
    auto_scheme = _get_scheme_for_sort(engine, auto_var.sort or "")
    if auto_scheme is None:
        return None, None
    if proof_node is not None:
        proof_node.children.append(
            _new_node(
                "waterfall-auto-induction-select",
                clause,
                note=f"var={auto_var.name}, scheme={auto_scheme.name}",
            )
        )
    return auto_var, auto_scheme


@dataclass
class _SearchStats:
    """Mutable flags collected during one proof search, for diagnostics."""

    depth_exhausted: bool = False
    replay_errors: list[str] = field(default_factory=list)
    divergences: list[str] = field(default_factory=list)
    stuck: list["StuckGoal"] = field(default_factory=list)


def _failure_reason(stats: _SearchStats, depth: int) -> str:
    if stats.divergences:
        return stats.divergences[0]
    if stats.depth_exhausted:
        return f"search depth exhausted (depth={depth}); retry with a larger depth"
    if stats.replay_errors:
        return "proof steps failed kernel replay: " + "; ".join(stats.replay_errors[:3])
    return "no proof found within the search space"


@dataclass(frozen=True)
class ProofResult:
    """Outcome of a proof search.

    Truthy exactly when the proof succeeded, so ``assert prove(...)`` works.
    ``theorem`` is the kernel theorem on success: ``H |- l = r`` for an
    ``eq(l, r)`` goal (``H |- goal = true`` otherwise), where ``H`` are the
    clause's assumptions that the proof used. ``theorem.axioms`` lists the
    axioms it depends on. ``trace`` holds the search tree (render it with
    ``render_proof_trace``); ``reason`` explains a failure.
    ``clause_theorem`` is the theorem in clause form (``H |- goal = true``).
    """

    ok: bool
    trace: ProofTrace
    reason: Optional[str] = None
    theorem: Optional[K.Theorem] = None
    stuck: Tuple["StuckGoal", ...] = ()
    counterexample: Optional[Counterexample] = None
    suggestions: Tuple[Clause, ...] = ()
    lemmas: Tuple[K.Theorem, ...] = ()
    clause_theorem: Optional[K.Theorem] = None
    engine: Optional[Engine] = field(default=None, repr=False, compare=False)

    def __bool__(self) -> bool:
        return self.ok

    def __repr__(self) -> str:
        if self.ok:
            return f"ProofResult(ok=True, theorem={self.theorem})"
        return f"ProofResult(ok=False, reason={self.reason!r})"

    def _repr_html_(self) -> str:
        from .display import result_html

        return result_html(self)


def statement_theorem(thm: K.Theorem) -> K.Theorem:
    """Present a clause theorem ``H |- eq(l, r) = true`` as ``H |- l = r``."""

    if thm.rhs == true and goal_equality(thm.lhs) is not None:
        return K.eq_elim(thm)
    return thm


class _Search:
    """One waterfall search: settings plus failure bookkeeping."""

    def __init__(
        self,
        engine: Engine,
        generalize: bool,
        destructor_elim: bool,
        auto_induction: bool,
        stats: _SearchStats,
    ) -> None:
        self.engine = engine
        self.generalize = generalize
        self.destructor_elim = destructor_elim
        self.auto_induction = auto_induction
        self.stats = stats

    def finish(
        self, clause: Clause, build: Callable[[], K.Theorem], node: Optional[ProofNode]
    ) -> Optional[K.Theorem]:
        """Build (and check) the theorem for ``clause``; a kernel failure
        marks the branch as failed."""

        try:
            return check_clause_theorem(clause, build())
        except _REPLAY_ERRORS as exc:
            if STRICT_REPLAY:
                raise
            self.stats.replay_errors.append(str(exc))
            if node is not None:
                node.note += f" [replay failed: {exc}]"
            return None


def _mark(node: Optional[ProofNode], solved: bool) -> None:
    if node is not None:
        node.solved = solved


def _prove_with_waterfall_impl(
    clause: Clause,
    search: _Search,
    depth: int,
    var: Optional[Var],
    scheme: Optional[InductionScheme],
    induction_depth: int,
    generalize: bool,
    destructor_elim: bool,
    auto_induction: bool,
    proof_node: Optional[ProofNode],
    case_budget: int = 2,
) -> Optional[K.Theorem]:
    """Prove ``clause``; return its theorem or ``None``.

    A normalization that diverges fails this branch (and is reported)."""

    try:
        return _waterfall_node(
            clause,
            search,
            depth,
            var,
            scheme,
            induction_depth,
            generalize,
            destructor_elim,
            auto_induction,
            proof_node,
            case_budget,
        )
    except NormalizationDiverged as exc:
        if str(exc) not in search.stats.divergences:
            search.stats.divergences.append(str(exc))
        if proof_node is not None:
            proof_node.note += " [normalization diverged]"
            proof_node.solved = False
        return None


def _waterfall_node(
    clause: Clause,
    search: _Search,
    depth: int,
    var: Optional[Var],
    scheme: Optional[InductionScheme],
    induction_depth: int,
    generalize: bool,
    destructor_elim: bool,
    auto_induction: bool,
    proof_node: Optional[ProofNode],
    case_budget: int = 2,
) -> Optional[K.Theorem]:
    """Prove ``clause``; return its theorem or ``None``."""

    engine = search.engine
    stats = search.stats
    if proof_node is not None:
        proof_node.note = f"depth={depth}"
    if depth <= 0:
        stats.depth_exhausted = True
        stats.stuck.append(StuckGoal(clause, "search depth exhausted"))
        _mark(proof_node, False)
        return None

    def recurse(
        child: Clause,
        node: Optional[ProofNode],
        child_depth: int,
        **overrides: object,
    ) -> Optional[K.Theorem]:
        settings: dict[str, object] = dict(
            var=var,
            scheme=scheme,
            induction_depth=induction_depth,
            generalize=generalize,
            destructor_elim=destructor_elim,
            auto_induction=auto_induction,
            case_budget=case_budget,
        )
        settings.update(overrides)
        return _prove_with_waterfall_impl(
            child, search, child_depth, proof_node=node, **settings  # type: ignore[arg-type]
        )

    def succeed(build: Callable[[], K.Theorem]) -> Optional[K.Theorem]:
        thm = search.finish(clause, build, proof_node)
        _mark(proof_node, thm is not None)
        return thm

    simplified, simplify_back = simplify_clause_pf(clause, engine)
    if proof_node is not None:
        proof_node.children.append(_new_node("waterfall-simplify", simplified))
    if clause_solved(simplified):
        return succeed(lambda: simplify_back(solved_theorem(engine)))
    contradiction = _contradiction(simplified, engine)
    if contradiction is not None:
        # Contradictory assumptions: the branch holds vacuously.
        if proof_node is not None:
            proof_node.children.append(_new_node("waterfall-contradiction", simplified))
        return succeed(lambda: simplify_back(contradiction()))

    eliminated = eliminate_constructor_equation(simplified, engine)
    if eliminated is not None:
        # x = C(..): replace x by C(..) everywhere (as case analysis does).
        elim_clause, elim_back = eliminated
        elim_node = _new_node("waterfall-substitute", elim_clause)
        if proof_node is not None:
            proof_node.children.append(elim_node)
        elim_thm = recurse(elim_clause, elim_node, depth - 1)
        if elim_thm is not None:
            result = succeed(lambda: simplify_back(elim_back(elim_thm)))
            if result is not None:
                return result
        # Substituting can remove a variable a later induction needs: go on
        # with the clause as it was.

    branches = split_clause(simplified)
    if len(branches) > 1:
        split_node = _new_node(
            "waterfall-split", simplified, note=f"branches={len(branches)}"
        )
        if proof_node is not None:
            proof_node.children.append(split_node)
        branch_thms: list[K.Theorem] = []
        for index, branch in enumerate(branches):
            child = _new_node("waterfall-branch", branch, note=f"index={index}")
            split_node.children.append(child)
            thm = recurse(branch, child, depth - 1)
            if thm is None:
                break
            branch_thms.append(thm)
        if len(branch_thms) != len(branches):
            split_node.solved = False
            _mark(proof_node, False)
            return None
        combine = split_combine(simplified, engine)
        result = succeed(lambda: simplify_back(combine(branch_thms)))
        split_node.solved = result is not None
        return result

    decomposed = decompose_clause(simplified, engine)
    if decomposed is not None:
        parts, combine_parts = decomposed
        dec_node = _new_node("waterfall-decompose", simplified, note=f"parts={len(parts)}")
        if proof_node is not None:
            proof_node.children.append(dec_node)
        part_thms: list[K.Theorem] = []
        for index, part in enumerate(parts):
            child = _new_node("waterfall-branch", part, note=f"index={index}")
            dec_node.children.append(child)
            part_thm = recurse(part, child, depth - 1)
            if part_thm is None:
                break
            part_thms.append(part_thm)
        if len(part_thms) == len(parts):
            result = succeed(lambda: simplify_back(combine_parts(part_thms)))
            dec_node.solved = result is not None
            return result
        dec_node.solved = False
        _mark(proof_node, False)
        return None

    forward = forward_chain_clause_pf(simplified, engine)
    if forward is not None and forward[0] != simplified:
        forward_clause, forward_back = forward
        fc_node = _new_node("waterfall-forward-chain", forward_clause)
        if proof_node is not None:
            proof_node.children.append(fc_node)
        fc_thm = recurse(forward_clause, fc_node, depth - 1)
        if fc_thm is not None:
            result = succeed(lambda: simplify_back(forward_back(fc_thm)))
            if result is not None:
                return result

    fertilized = fertilize_clause_pf(simplified, engine)
    if fertilized is not None and fertilized[0] != simplified:
        fert_clause, fert_back = fertilized
        fert_node = _new_node("waterfall-fertilize", fert_clause)
        if proof_node is not None:
            proof_node.children.append(fert_node)
        fert_thm = recurse(fert_clause, fert_node, depth - 1)
        if fert_thm is not None:
            result = succeed(lambda: simplify_back(fert_back(fert_thm)))
            if result is not None:
                return result

    chosen_var, chosen_scheme = _resolve_waterfall_induction_target(
        simplified, engine, var, scheme, auto_induction, proof_node
    )

    if (chosen_var is None or induction_depth <= 0) and case_budget > 0:
        # No induction here: try case analysis on a variable or stuck term
        # that blocks a definition from unfolding (z in leq(S(x), z), or
        # lookup(s, x) in leq(lookup(s, x), 0)).
        for blocked in _blocked_terms(simplified, engine)[:2]:
            cases = case_analysis_step(simplified, blocked, engine)
            if cases is None:
                continue
            case_goals, case_combine = cases
            case_node = _new_node("waterfall-cases", simplified, note=f"on={blocked}")
            if proof_node is not None:
                proof_node.children.append(case_node)
            split_thms: list[K.Theorem] = []
            for index, branch in enumerate(case_goals):
                child = _new_node("waterfall-branch", branch, note=f"index={index}")
                case_node.children.append(child)
                case_thm = recurse(branch, child, depth - 1, case_budget=case_budget - 1)
                if case_thm is None:
                    break
                split_thms.append(case_thm)
            if len(split_thms) == len(case_goals):
                result = succeed(lambda: simplify_back(case_combine(split_thms)))
                case_node.solved = result is not None
                if result is not None:
                    return result
            case_node.solved = False
    if chosen_var is not None and chosen_scheme is not None and induction_depth > 0:
        note = f"var={chosen_var.name}, scheme={chosen_scheme.name}"
        if destructor_elim:
            de_result = destructor_elim_clause(simplified, chosen_var, chosen_scheme, engine)
            if de_result is not None and de_result != simplified:
                de_node = _new_node("waterfall-destructor-elim", de_result, note=note)
                if proof_node is not None:
                    proof_node.children.append(de_node)
                de_thm = recurse(
                    de_result,
                    de_node,
                    depth - 1,
                    var=chosen_var,
                    scheme=chosen_scheme,
                    destructor_elim=False,
                )
                if de_thm is not None:
                    de_back = _abstraction_back(simplified, de_result, engine)
                    result = succeed(lambda: simplify_back(de_back(de_thm)))
                    if result is not None:
                        return result

        if generalize:
            gen_result = generalize_clause(simplified, engine, induction_var=chosen_var)
            if gen_result is not None and gen_result[0] != simplified:
                generalized_clause = gen_result[0]
                gen_node = _new_node("waterfall-generalize", generalized_clause, note=note)
                if proof_node is not None:
                    proof_node.children.append(gen_node)
                gen_thm = recurse(
                    generalized_clause,
                    gen_node,
                    depth - 1,
                    var=chosen_var,
                    scheme=chosen_scheme,
                    generalize=False,
                )
                if gen_thm is not None:
                    gen_back = _abstraction_back(simplified, generalized_clause, engine)
                    result = succeed(lambda: simplify_back(gen_back(gen_thm)))
                    if result is not None:
                        return result

        induction = induction_step(simplified, chosen_var, engine)
        if induction is not None:
            induction_goals, combine, _ = induction
            induction_node = _new_node("waterfall-induction", simplified, note=note)
            if proof_node is not None:
                proof_node.children.append(induction_node)
            case_thms: list[K.Theorem] = []
            for index, branch in enumerate(induction_goals):
                child = _new_node("waterfall-induction-branch", branch, note=f"index={index}")
                induction_node.children.append(child)
                thm = recurse(
                    branch,
                    child,
                    depth,
                    var=chosen_var,
                    scheme=chosen_scheme,
                    induction_depth=induction_depth - 1,
                    generalize=False,
                    destructor_elim=False,
                    auto_induction=False,
                )
                if thm is None:
                    break
                case_thms.append(thm)
            if len(case_thms) == len(induction_goals):
                result = succeed(lambda: simplify_back(combine(case_thms)))
                induction_node.solved = result is not None
                return result
            induction_node.solved = False
            _mark(proof_node, False)
            return None

    if chosen_var is None:
        why = "no rule applies, and no induction variable was given or chosen"
    elif induction_depth <= 0:
        why = "no rule applies (inside an induction case; induction_depth exhausted)"
    else:
        why = f"no rule applies, and induction on {chosen_var} does not apply"
    stats.stuck.append(_stuck_goal(simplified, why))
    _mark(proof_node, False)
    return None


def prove(
    clause: Clause,
    engine: Engine,
    depth: int = 12,
    var: Optional[Var] = None,
    scheme: Optional[InductionScheme] = None,
    scheme_name: Optional[str] = None,
    induction_depth: int = 1,
    generalize: bool = True,
    destructor_elim: bool = True,
    auto_induction: Optional[bool] = None,
    speculate: int = 0,
    diagnose: bool = True,
) -> ProofResult:
    """Prove a clause with the waterfall search.

    Returns a truthy :class:`ProofResult` on success, whose ``theorem`` is the
    kernel theorem; ``result.trace`` holds the search tree and
    ``result.reason`` explains a failure. Pass ``var=`` to prove by induction
    on that variable; the scheme is looked up from the variable's sort unless
    ``scheme=`` or ``scheme_name=`` is given. Without ``var=``, the prover
    picks an induction variable itself when the clause has a candidate
    (``auto_induction=False`` turns this off; ``True`` requires a
    candidate). Invalid induction requests (unknown
    scheme, sort mismatch, variable not in the clause) raise ``ValueError``
    rather than failing silently.

    On failure (with ``diagnose``), the result carries stuck goals, a
    counterexample if small instances refute the goal, and lemma
    suggestions. With ``speculate=n``, up to ``n`` levels of suggested
    lemmas are proved and used (ACL2-style lemma speculation); they are
    reported in ``result.lemmas``.
    """

    if auto_induction is None:
        auto_induction = (
            var is None
            and scheme is None
            and scheme_name is None
            and has_induction_candidate(clause, engine)
        )
    chosen_scheme = _validate_induction_request(
        clause, engine, var, scheme, scheme_name, auto_induction
    )
    _validate_clause_sorts(clause, engine, "clause")
    _sync_symbols(clause, engine)
    trace = ProofTrace()
    root = _new_node("prove", clause)
    trace.roots.append(root)
    stats = _SearchStats()
    search = _Search(engine, generalize, destructor_elim, auto_induction, stats)
    with engine.var_context():
        thm = _prove_with_waterfall_impl(
            clause,
            search,
            depth,
            var,
            chosen_scheme,
            induction_depth,
            generalize,
            destructor_elim,
            auto_induction,
            root,
        )
    if thm is not None:
        return ProofResult(
            ok=True,
            trace=trace,
            theorem=statement_theorem(thm),
            clause_theorem=thm,
            engine=engine,
        )
    reason = _failure_reason(stats, depth)
    if not diagnose:
        return ProofResult(
            ok=False, trace=trace, reason=reason, stuck=tuple(stats.stuck), engine=engine
        )
    counterexample = _safe_counterexample(clause, engine)
    if counterexample is not None:
        reason = f"the goal is false: {counterexample}"
        suggestions: Tuple[Clause, ...] = ()
    else:
        suggestions = tuple(suggest_lemmas(stats.stuck, engine))
    failed = ProofResult(
        ok=False,
        trace=trace,
        reason=reason,
        stuck=_dedupe_stuck(stats.stuck),
        counterexample=counterexample,
        suggestions=suggestions,
        engine=engine,
    )
    if speculate > 0 and suggestions:
        retried = _speculate(
            clause,
            engine,
            suggestions,
            speculate,
            dict(
                depth=depth,
                var=var,
                scheme=scheme,
                scheme_name=scheme_name,
                induction_depth=induction_depth,
                generalize=generalize,
                destructor_elim=destructor_elim,
                auto_induction=auto_induction,
            ),
        )
        if retried is not None:
            return retried
    return failed


def has_induction_candidate(clause: Clause, engine: Engine) -> bool:
    """Whether the prover can pick an induction variable for ``clause``."""

    try:
        choose_induction_var(clause, engine)
    except ValueError:
        return False
    return True


def _sync_symbols(clause: Clause, engine: Engine) -> None:
    """Declare the symbols a proof of ``clause`` may mention in the kernel."""

    terms: list[Term] = [clause.goal]
    for pair in clause.assumptions + clause.disequalities:
        terms.extend(pair)
    for rule in engine.rules:
        terms.extend((rule.lhs, rule.rhs))
        for pair in rule.conditions:
            terms.extend(pair)
    engine.bridge.sync(terms=terms)


def _get_scheme_for_sort(engine: Engine, sort: str) -> Optional[InductionScheme]:
    """Get the induction scheme for a given sort."""
    for scheme in engine.schemes.values():
        if scheme.sort == sort:
            return scheme
    return None


# ---------------------------------------------------------------------------
# Diagnostics: stuck goals, lemma suggestions, speculation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class StuckGoal:
    """A goal where the search stopped.

    ``blocking`` is the subterm the proof got stuck on, when one can be
    identified (for an induction step: where the IH failed to apply), and
    ``notes`` say which induction hypotheses did not apply.
    """

    clause: Clause
    reason: str
    blocking: Optional[Term] = None
    notes: Tuple[str, ...] = ()


def _subterms(term: Term) -> list[Term]:
    out = [term]
    if isinstance(term, Fun):
        for arg in term.args:
            out.extend(_subterms(arg))
    return out


def _matches_somewhere(rule: Rule, term: Term) -> bool:
    return any(match_rule(rule, sub) is not None for sub in _subterms(term))


def _stuck_goal(clause: Clause, reason: str) -> StuckGoal:
    notes: list[str] = []
    blocking: Optional[Term] = None
    for index, ih in enumerate(clause.ihs):
        if ih.name is not None and ih.name.startswith("lemma."):
            continue
        name = ih.name or f"IH.{index}"
        if _matches_somewhere(ih, clause.goal):
            continue
        if not isinstance(ih.rhs, Var) and _matches_somewhere(ih.flipped(), clause.goal):
            continue
        notes.append(f"{name} ({ih.lhs} = {ih.rhs}) does not match the goal")
        if blocking is None:
            blocking = _blocking_term(clause.goal, ih)
    return StuckGoal(clause, reason, blocking, tuple(notes))


def _blocking_term(goal: Term, ih: Rule) -> Optional[Term]:
    """The outermost non-constructor subterm of a goal side that contains a
    piece of the IH's left-hand side: where a lemma is needed so the IH can
    apply."""

    pieces = [
        t
        for t in _subterms(ih.lhs)[1:]
        if isinstance(t, Fun) and term_vars(t) and not term_vars(t) - ih.rigid
    ]
    sides = goal.args if isinstance(goal, Fun) and goal.symbol == "eq" else (goal,)
    for side in sides:
        for sub in _subterms(side):
            if isinstance(sub, Fun) and any(_term_contains(sub, p) and sub != p for p in pieces):
                return sub
    return None


def _dedupe_stuck(stuck: Sequence[StuckGoal]) -> Tuple[StuckGoal, ...]:
    seen: set[Term] = set()
    out: list[StuckGoal] = []

    # Most informative first: induction steps (goals with IHs), then goals
    # that are not just ``false`` (a failed contradiction), then those with
    # fewer hypotheses from case splits, then smaller ones.
    def rank(goal: StuckGoal) -> Tuple[bool, bool, bool, int, int]:
        clause = goal.clause
        hyps = len(clause.assumptions) + len(clause.disequalities)
        return (not clause.ihs, not goal.notes, clause.goal == false, hyps, len(_subterms(clause.goal)))

    for goal in sorted(stuck, key=rank):
        key = clause_sequent(goal.clause).concl.lhs
        if key in seen:
            continue
        seen.add(key)
        out.append(goal)
    return tuple(out)


def _safe_counterexample(clause: Clause, engine: Engine) -> Optional[Counterexample]:
    try:
        return find_counterexample(clause, engine)
    except Exception:  # diagnostics must never turn a failure into a crash
        return None


def _sort_name(term: Term, engine: Engine) -> Optional[str]:
    from .validation import infer_type
    from .syntax import TypeConst

    try:
        inferred = infer_type(term, engine)
    except ValueError:
        return None
    return inferred.name if isinstance(inferred, TypeConst) else None


def _is_constructor_app(term: Term, engine: Engine) -> bool:
    return isinstance(term, Fun) and term.symbol in engine.logic.constructors


def _generalize_terms(
    left: Term, right: Term, targets: Sequence[Term], engine: Engine
) -> Tuple[Term, Term]:
    """Replace each target term by a fresh variable on both sides."""

    used = {v.name for v in term_vars(left) | term_vars(right)}
    for index, target in enumerate(targets):
        name = f"u{index}"
        while name in used:
            name += "'"
        used.add(name)
        fresh = V(name, _sort_name(target, engine))
        left = _subst_term(left, target, fresh)
        right = _subst_term(right, target, fresh)
    return left, right


def _maximal(terms: Sequence[Term]) -> list[Term]:
    out: list[Term] = []
    for term in sorted(set(terms), key=lambda t: -len(str(t))):
        if not any(_term_contains(other, term) for other in out):
            out.append(term)
    return out


def _ripple_candidates(goal: StuckGoal, engine: Engine) -> list[Tuple[Term, Term]]:
    """Lemmas that would let an IH apply.

    For a step goal ``O = S`` and IH ``l = r`` where ``r`` occurs in ``S``,
    conjecture ``O = S[r := l]`` (proving it lets the IH rewrite back), then
    generalize the parts of ``l`` shared by both sides. For ``rev(rev(xs))``
    this proposes ``rev(append(u, cons(h, nil))) = cons(h, rev(u))``.
    """

    eq_goal = goal_equality(goal.clause.goal)
    if eq_goal is None:
        return []
    out: list[Tuple[Term, Term]] = []
    for ih in goal.clause.ihs:
        if ih.conditions:
            continue
        for directed in (ih, ih.flipped()):
            back = Rule(directed.rhs, directed.lhs, rigid=directed.rigid)
            for other, side in (eq_goal, eq_goal[::-1]):
                for sub in _subterms(side):
                    subst = match_rule(back, sub)
                    if subst is None:
                        continue
                    replacement = apply_subst(directed.lhs, subst)
                    if any(v.name.startswith("⋆") for v in term_vars(replacement)):
                        continue
                    rippled = _subst_term(side, sub, replacement)
                    shared = [
                        t
                        for t in _subterms(replacement)[1:]
                        if isinstance(t, Fun)
                        and not _is_constructor_app(t, engine)
                        and term_vars(t)
                        and _term_contains(other, t)
                    ]
                    targets = _maximal(shared)
                    if targets:
                        out.append(_generalize_terms(other, rippled, targets, engine))
                    break
    return out


def _common_subterm_candidates(goal: StuckGoal, engine: Engine) -> list[Tuple[Term, Term]]:
    """Generalize maximal non-constructor subterms shared by both sides."""

    eq_goal = goal_equality(goal.clause.goal)
    if eq_goal is None:
        return []
    left, right = eq_goal
    left_subs = {
        t
        for t in _subterms(left)[1:]
        if isinstance(t, Fun) and not _is_constructor_app(t, engine) and term_vars(t)
    }
    shared = [t for t in _subterms(right)[1:] if t in left_subs]
    targets = _maximal(shared)
    if not targets:
        return []
    return [_generalize_terms(left, right, targets, engine)]


def suggest_lemmas(
    stuck: Sequence[StuckGoal], engine: Engine, limit: int = 3
) -> list[Clause]:
    """Lemma conjectures that might unblock ``stuck`` goals.

    Candidates come from rippling the induction hypothesis and from
    generalizing shared subterms; each is simplified and tested on small
    instances, and refuted ones are dropped.
    """

    out: list[Clause] = []
    seen: set[Term] = set()
    base = engine.derive()
    for goal in _dedupe_stuck(stuck):
        if not goal.clause.ihs:
            continue
        candidates = _ripple_candidates(goal, engine) + _common_subterm_candidates(goal, engine)
        for left, right in candidates:
            try:
                left_nf = base.normalize(left)
                right_nf = base.normalize(right)
            except (NormalizationDiverged, RecursionError):
                continue
            if left_nf == right_nf:
                continue
            clause = Clause((), App("eq", left, right))
            key = App("eq", left_nf, right_nf)
            if key in seen:
                continue
            seen.add(key)
            try:
                _validate_clause_sorts(clause, engine, "suggestion")
            except ValueError:
                continue
            if _safe_counterexample(clause, engine) is not None:
                continue
            out.append(clause)
            if len(out) >= limit:
                return out
    return out


def rule_from_theorem(
    thm: K.Theorem,
    config: "EngineConfig",
    orientation: str = "auto",
    name: Optional[str] = None,
) -> Rule:
    """A rewrite rule from a theorem ``H |- l = r`` (plain ``H`` become
    conditions). ``orientation`` is ``"auto"`` (by the term order),
    ``"lhs_to_rhs"``, ``"rhs_to_lhs"``, or ``"none"`` (as stated, no order
    check)."""

    from .certify import TheoremProof
    from .rewrite import _decreases

    if any(not h.is_plain for h in thm.hyps):
        raise ValueError("A theorem with schematic hypotheses is not a rewrite rule.")
    lhs, rhs = thm.lhs, thm.rhs
    conditions = tuple((h.concl.lhs, h.concl.rhs) for h in sorted(thm.hyps, key=str))
    if orientation == "auto":
        if _decreases(config, lhs, rhs):
            flip = False
        elif _decreases(config, rhs, lhs):
            flip = True
        else:
            raise ValueError(_orientation_hint(config, lhs, rhs))
    elif orientation == "lhs_to_rhs":
        if not _decreases(config, lhs, rhs):
            raise ValueError("Requested orientation lhs_to_rhs is not decreasing.")
        flip = False
    elif orientation == "rhs_to_lhs":
        if not _decreases(config, rhs, lhs):
            raise ValueError("Requested orientation rhs_to_lhs is not decreasing.")
        flip = True
    elif orientation == "none":
        flip = False
    else:
        raise ValueError(f"Unknown orientation: {orientation}")
    if flip:
        lhs, rhs = rhs, lhs
    return Rule(
        lhs,
        rhs,
        conditions,
        skip_decrease_check=orientation == "none" or bool(conditions),
        name=name,
        proof=TheoremProof(thm, flip),
    )


def _orientation_hint(config: "EngineConfig", lhs: Term, rhs: Term) -> str:
    from .rewrite import RuleError, check_rule_decreasing

    text = (
        f"Lemma {lhs} = {rhs} cannot be oriented into a decreasing rewrite rule "
        "(neither side is greater in the term order)."
    )
    try:
        check_rule_decreasing(Rule(lhs, rhs), config)
    except RuleError as exc:
        hint = str(exc).split("would never fire.", 1)[-1].strip()
        if hint.startswith("Give"):
            return f"{text} To use it left to right: {hint}"
    return f"{text} Register it with rewrite=False, or orientation='none' for manual use."


def _speculate(
    clause: Clause,
    engine: Engine,
    suggestions: Sequence[Clause],
    speculate: int,
    settings: dict[str, object],
) -> Optional[ProofResult]:
    """Prove suggested lemmas, then retry ``clause`` with them as rules."""

    from .rewrite import make_engine

    for suggestion in suggestions:
        lemma = prove(
            suggestion,
            engine,
            depth=int(settings["depth"]),  # type: ignore[call-overload]
            auto_induction=True,
            speculate=speculate - 1,
        )
        if not lemma or lemma.theorem is None:
            continue
        try:
            rule = rule_from_theorem(lemma.theorem, engine.config, name="speculated")
        except ValueError:
            continue
        extended = make_engine(
            rules=engine.rules + list(lemma_rules(lemma)) + [rule],
            config=engine.config,
            fuel=engine.fuel,
            ground_cache={},
            schemes=engine.schemes,
            sort_signatures=engine.sort_signatures,
            sort_arities=engine.sort_arities,
            bridge=engine.bridge,
            validate_rules=False,
        )
        extended.theory = engine.theory
        retry = prove(clause, extended, speculate=speculate - 1, **settings)  # type: ignore[arg-type]
        if retry:
            return replace(retry, lemmas=lemma.lemmas + (lemma.theorem,) + retry.lemmas)
    return None


def lemma_rules(result: ProofResult) -> Tuple[Rule, ...]:
    """Rules for the speculated lemmas a proof relied on."""

    from .rewrite import default_engine_config

    out = []
    for thm in result.lemmas:
        try:
            out.append(rule_from_theorem(thm, default_engine_config(), name="speculated"))
        except ValueError:
            continue
    return tuple(out)


def render_failure(result: ProofResult, max_goals: int = 3, unicode: bool = False) -> str:
    """Explain a failed proof: reason, counterexample, stuck goals, and
    lemma suggestions (in the notation of the engine that ran it)."""

    from .notation import Formatter

    fmt = Formatter(result.engine, unicode)
    if result.ok:
        return f"Proved: {result.theorem}"
    lines = [f"Proof failed: {result.reason}"]
    if result.counterexample is not None:
        example = result.counterexample
        values = ", ".join(f"{var.name} = {fmt.term(value)}" for var, value in example.assignment)
        lines.append(f"Counterexample: {values or example}")
        lines.append(f"  (the goal evaluates to {fmt.term(example.goal_value)})")
    for index, goal in enumerate(result.stuck[:max_goals]):
        lines.append(f"Stuck goal {index + 1}: {goal.reason}")
        lines.append(_indent(_format_clause(goal.clause, fmt), "  "))
        for note in goal.notes:
            lines.append(f"  - {note}")
        if goal.blocking is not None:
            lines.append(f"  - stuck at: {fmt.term(goal.blocking)}")
    if len(result.stuck) > max_goals:
        lines.append(f"(and {len(result.stuck) - max_goals} more stuck goals)")
    if result.suggestions:
        lines.append("Lemmas that might help (not refuted by testing):")
        for clause in result.suggestions:
            lines.append(f"  {fmt.formula(clause.goal)}")
        lines.append("Prove one and register it as a rewrite rule, or pass speculate=1.")
    return "\n".join(lines)


def _indent(text: str, prefix: str) -> str:
    return "\n".join(prefix + line for line in text.splitlines())


def _format_goal(goal: Term, fmt: "Optional[Formatter]" = None) -> str:
    from .notation import Formatter

    return (fmt or Formatter()).formula(goal)


def ih_names(clause: Clause) -> list[str]:
    """The names proof sessions use for the clause's induction hypotheses
    and applied lemmas: their own name, or ``IH.0``, ``IH.1``, ..."""

    names: list[str] = []
    counter = 0
    for ih in clause.ihs:
        if ih.name is not None and not ih.name.startswith("IH."):
            names.append(ih.name)
        else:
            names.append(f"IH.{counter}")
            counter += 1
    return names


def clause_hypotheses(clause: Clause, fmt: "Optional[Formatter]" = None) -> list[tuple[str, str]]:
    """The clause's hypotheses as ``(name, text)``: assumptions ``H.i``,
    disequalities ``D.i``, then induction hypotheses and lemmas."""

    from .notation import Formatter

    fmt = fmt or Formatter()
    out = []
    for index, (left, right) in enumerate(clause.assumptions):
        out.append((f"H.{index}", fmt.equation(left, right)))
    for index, (left, right) in enumerate(clause.disequalities):
        out.append((f"D.{index}", fmt.disequation(left, right)))
    for name, ih in zip(ih_names(clause), clause.ihs):
        cond = ""
        if ih.conditions:
            cond = " if " + ", ".join(fmt.equation(l, r) for l, r in ih.conditions)
        out.append((name, f"{fmt.equation(ih.lhs, ih.rhs)}{cond}"))
    return out


def _format_clause(clause: Clause, fmt: "Optional[Formatter]" = None) -> str:
    """Named hypotheses and the goal, one per line."""

    from .notation import Formatter

    fmt = fmt or Formatter()
    lines = [f"{name}: {text}" for name, text in clause_hypotheses(clause, fmt)]
    turnstile = "⊢" if fmt.unicode else "|-"
    lines.append(f"{turnstile} {fmt.formula(clause.goal)}")
    return "\n".join(lines)
