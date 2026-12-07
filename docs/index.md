# Fiddlehead

Fiddlehead is a small theorem prover written in Python.

## What it does

Fiddlehead works with first-order terms and equality goals:

- Normalize terms with rewrite rules
- Reason about equalities in context
- Prove simple clauses with a waterfall of simplification, forward chaining, branching, and induction
- Infer and check sorts
- Load small theories with scoped rewrites and induction schemes
- Check every proof in a small trusted kernel: a successful proof is a kernel
  theorem that lists the axioms it depends on

## Quick Start

```python
from fiddlehead import *

x = V("x", "Nat")

engine = make_engine(rules=builtin_rules())
install_theory(engine, nat_theory())

goal = Clause((), eq(add(x, zero), x))
result = prove(goal, engine, var=x)  # induction scheme inferred from x's sort
print(result.theorem)                # |- add(x, 0) = x
```

## Installation

```bash
git clone https://github.com/vollmerm/fiddlehead-prover.git
cd fiddlehead-prover
python -m venv .venv
source .venv/bin/activate
pip install -e .
```

## Documentation

- [Public API Guide](public-api.md)
- [The Trusted Kernel](kernel.md)
- [The Library: theories, IMP, and Hoare logic](library.md)
- [Notation: writing and reading terms](notation.md)
- [Working in Jupyter notebooks](notebooks.md)
- [Proving theorems about Python functions](python-functions.md)
- [Integer Arithmetic Tutorial](integer-theory.md)
- [Hoare Logic Tutorial](hoare-logic-tutorial.md)
- `examples/` directory for larger proof scripts
