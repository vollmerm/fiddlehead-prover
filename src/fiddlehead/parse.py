from __future__ import annotations

"""A small parser for terms, equations, and clauses.

Syntax::

    clause  := [hyps "|-"] formula
    hyps    := hyp ("," hyp)*
    hyp     := term "=" term | term "!=" term | term
    formula := disj ["==>" formula]
    disj    := conj ("\\/" conj)*
    conj    := unary ("/\\" unary)*
    unary   := "~" unary | atom
    atom    := term ["=" term | "!=" term]
    term    := NUMBER | IDENT ["(" term ("," term)* ")"] | "(" formula ")"

Identifiers with a registered signature are function symbols (constants need
no parentheses); every other identifier is a variable. Variable sorts are
inferred from the symbols' signatures, so ``xs`` in ``append(xs, nil)``
becomes a ``List`` variable. A number ``n`` is ``S(...S(0))``.

In a goal, ``a = b`` is ``eq(a, b)``, ``a != b`` is ``neq(a, b)``,
``~p`` is ``not(p)``, ``/\\`` / ``\\/`` / ``==>`` are ``and``, ``or`` and
``implies``. A hypothesis ``a = b`` is an assumption, ``a != b`` a
disequality, and a bare Boolean term ``p`` the assumption ``p = true``.
"""

import re
from typing import TYPE_CHECKING, Dict, List, Mapping, Optional, Tuple

from .syntax import Fun, Term, TypeConst, TypeVar, V, Var, apply_subst
from .validation import EngineLike, _apply_type_subst, _infer_type_inner

if TYPE_CHECKING:
    from .proof import Clause

_TOKEN = re.compile(
    r"\s*(?:(?P<op>\|-|==>|!=|/\\|\\/|[=(),~])|(?P<num>\d+)|(?P<id>[A-Za-z_][A-Za-z0-9_.']*))"
)


class ParseError(ValueError):
    """The text could not be parsed (or typed)."""


def _tokenize(text: str) -> List[str]:
    tokens: List[str] = []
    pos = 0
    text = text.rstrip()
    while pos < len(text):
        match = _TOKEN.match(text, pos)
        if match is None or match.end() == pos:
            raise ParseError(f"Unexpected character {text[pos:].strip()[:1]!r} at {pos}: {text}")
        tokens.append(match.group("op") or match.group("num") or match.group("id"))
        pos = match.end()
    return tokens


class _Parser:
    def __init__(self, text: str, engine: EngineLike) -> None:
        self.text = text
        self.tokens = _tokenize(text)
        self.pos = 0
        self.engine = engine

    # -- token helpers --------------------------------------------------------

    def peek(self) -> Optional[str]:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self, expected: Optional[str] = None) -> str:
        token = self.peek()
        if token is None:
            raise ParseError(f"Unexpected end of input: {self.text}")
        if expected is not None and token != expected:
            raise ParseError(f"Expected {expected!r} but found {token!r}: {self.text}")
        self.pos += 1
        return token

    def done(self) -> None:
        if self.peek() is not None:
            raise ParseError(f"Unexpected {self.peek()!r}: {self.text}")

    # -- grammar --------------------------------------------------------------

    def formula(self) -> Term:
        left = self.disj()
        if self.peek() == "==>":
            self.take()
            return Fun("implies", (left, self.formula()))
        return left

    def disj(self) -> Term:
        out = self.conj()
        while self.peek() == "\\/":
            self.take()
            out = Fun("or", (out, self.conj()))
        return out

    def conj(self) -> Term:
        out = self.unary()
        while self.peek() == "/\\":
            self.take()
            out = Fun("and", (out, self.unary()))
        return out

    def unary(self) -> Term:
        if self.peek() == "~":
            self.take()
            return Fun("not", (self.unary(),))
        return self.atom()

    def atom(self) -> Term:
        left = self.term()
        if self.peek() == "=":
            self.take()
            return Fun("eq", (left, self.term()))
        if self.peek() == "!=":
            self.take()
            return Fun("neq", (left, self.term()))
        return left

    def term(self) -> Term:
        token = self.take()
        if token == "(":
            inner = self.formula()
            self.take(")")
            return inner
        if token.isdigit():
            out: Term = Fun("0", ())
            for _ in range(int(token)):
                out = Fun("S", (out,))
            return out
        if not (token[0].isalpha() or token[0] == "_"):
            raise ParseError(f"Unexpected {token!r}: {self.text}")
        signature = self.engine.sort_signatures.get(token)
        args: List[Term] = []
        if self.peek() == "(":
            self.take()
            if self.peek() != ")":
                args.append(self.formula())
                while self.peek() == ",":
                    self.take()
                    args.append(self.formula())
            self.take(")")
            if signature is None:
                raise ParseError(
                    f"Unknown function symbol {token!r}; register its signature first."
                )
        if signature is None:
            return Var(token)
        if len(args) != len(signature.arg_sorts):
            raise ParseError(
                f"{token} takes {len(signature.arg_sorts)} argument(s), got {len(args)}."
            )
        return Fun(token, tuple(args))

    def hyp(self) -> Tuple[str, Term, Term]:
        left = self.term()
        if self.peek() == "=":
            self.take()
            return ("eq", left, self.term())
        if self.peek() == "!=":
            self.take()
            return ("neq", left, self.term())
        return ("eq", left, Fun("true", ()))

    def has_turnstile(self) -> bool:
        return "|-" in self.tokens


def _sorted_vars(
    terms: List[Term], engine: EngineLike, fixed: Mapping[str, Var]
) -> Dict[Var, Term]:
    """Map each parsed (unsorted) variable to a sorted, interned variable."""

    var_env: Dict[Var, object] = {}
    subst: Dict[TypeVar, object] = {}
    counter = [0]
    for name, var in fixed.items():
        raw = Var(name)
        if var.sort is not None:
            from .validation import _type_from_sort_annotation

            var_env[raw] = _type_from_sort_annotation(var.sort, engine, counter)
    try:
        for term in terms:
            _infer_type_inner(term, engine, var_env, subst, counter)  # type: ignore[arg-type]
    except ValueError as exc:
        raise ParseError(str(exc)) from exc
    out: Dict[Var, Term] = {}
    for raw, type_term in var_env.items():
        if raw.name in fixed:
            out[raw] = fixed[raw.name]
            continue
        resolved = _apply_type_subst(type_term, subst)  # type: ignore[arg-type]
        sort = resolved.name if isinstance(resolved, TypeConst) else None
        out[raw] = V(raw.name, sort) if sort is not None else V(raw.name)
    return out


def parse_term(
    text: str, engine: EngineLike, vars: Mapping[str, Var] | None = None
) -> Term:
    """Parse a term or formula (``a = b`` becomes ``eq(a, b)``)."""

    parser = _Parser(text, engine)
    term = parser.formula()
    parser.done()
    mapping = _sorted_vars([term], engine, vars or {})
    return apply_subst(term, mapping)


def parse_clause(
    text: str, engine: EngineLike, vars: Mapping[str, Var] | None = None
) -> "Clause":
    """Parse ``hyp, ... |- goal`` (or just ``goal``) into a :class:`Clause`."""

    from .proof import Clause

    parser = _Parser(text, engine)
    hyps: List[Tuple[str, Term, Term]] = []
    if parser.has_turnstile():
        if parser.peek() != "|-":
            hyps.append(parser.hyp())
            while parser.peek() == ",":
                parser.take()
                hyps.append(parser.hyp())
        parser.take("|-")
    goal = parser.formula()
    parser.done()
    all_terms: List[Term] = [goal] + [Fun("eq", (l, r)) for _, l, r in hyps]
    mapping = _sorted_vars(all_terms, engine, vars or {})
    goal = apply_subst(goal, mapping)
    assumptions = tuple(
        (apply_subst(l, mapping), apply_subst(r, mapping)) for kind, l, r in hyps if kind == "eq"
    )
    disequalities = tuple(
        (apply_subst(l, mapping), apply_subst(r, mapping)) for kind, l, r in hyps if kind == "neq"
    )
    return Clause(assumptions, goal, disequalities)


def parse(text: str, engine: EngineLike, vars: Mapping[str, Var] | None = None) -> "Clause":
    """Parse a clause (see :func:`parse_clause`)."""

    return parse_clause(text, engine, vars)
