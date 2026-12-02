"""Adding a table of lemma statements to a theory under construction."""

from typing import Any, Callable, Sequence, Tuple, Union

from ..proof import clause_vars
from ..rewrite import Engine
from ..theory import TheoryBuilder, parse_statement

# (name, statement, rewrite?), optionally followed by the name of the
# induction variable or by a tactic that proves the lemma.
LemmaRow = Union[
    Tuple[str, str, bool], Tuple[str, str, bool, Union[str, Callable[[Any], None]]]
]


def add_lemmas(
    tb: TheoryBuilder, rows: Sequence[LemmaRow], signatures: Engine, induction_depth: int = 1
) -> None:
    """Add each row's lemma to ``tb``: the prover proves them in order when
    the theory is installed, each using the ones before it. A fourth entry
    names the variable to do induction on, when the prover's choice is a
    poor one, or is a tactic (:mod:`fiddlehead.tactics`) that proves the
    lemma."""

    for row in rows:
        name, text, rewrite = row[0], row[1], row[2]
        clause = parse_statement(text, signatures)
        var = None
        proof = None
        if len(row) > 3 and callable(row[3]):
            proof = row[3]
        elif len(row) > 3:
            named = [v for v in clause_vars(clause) if v.name == row[3]]
            if not named:
                raise ValueError(f"Lemma {name}: no variable {row[3]!r} in {text!r}")
            var = named[0]
        tb.lemma(
            name, clause, var=var, rewrite=rewrite, induction_depth=induction_depth, proof=proof
        )
