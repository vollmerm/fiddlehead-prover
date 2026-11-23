"""The trusted logical core of Fiddlehead.

* :mod:`.formula`: equations, (schematic) hypotheses, sequents.
* :mod:`.kernel`: the trusted kernel: :class:`Theorem`, the environment of
  declarations, and the primitive inference rules. **Only this module and
  ``formula`` (plus term syntax and type inference) need to be trusted.**
* :mod:`.conv`: untrusted, proof-producing rewriting built on the kernel.
"""

from . import kernel
from .conv import Rewriter, RewriteError, prove_by_induction, prove_by_rewriting
from .formula import BOUND_PREFIX, Eqn, Hyp, Sequent
from .kernel import (
    Constructor,
    Datatype,
    Definition,
    InductionPlan,
    KernelError,
    LogicEnv,
    Theorem,
    ac_eq,
    assume,
    bool_cases,
    cong,
    cut,
    eq_elim,
    eq_false,
    eq_true,
    explode,
    induct,
    induction_obligations,
    injective,
    inst,
    refl,
    sym,
    trans,
    use_hyp,
    weaken,
)

__all__ = [
    "BOUND_PREFIX",
    "Constructor",
    "Datatype",
    "Definition",
    "Eqn",
    "Hyp",
    "InductionPlan",
    "KernelError",
    "LogicEnv",
    "RewriteError",
    "Rewriter",
    "Sequent",
    "Theorem",
    "ac_eq",
    "assume",
    "bool_cases",
    "cong",
    "cut",
    "eq_elim",
    "eq_false",
    "eq_true",
    "explode",
    "induct",
    "induction_obligations",
    "injective",
    "inst",
    "kernel",
    "prove_by_induction",
    "prove_by_rewriting",
    "refl",
    "sym",
    "trans",
    "use_hyp",
    "weaken",
]
