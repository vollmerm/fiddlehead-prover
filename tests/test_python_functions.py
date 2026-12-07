"""Python functions as definitions: translation, agreement with Python,
theorems, and running definitions again."""

import linecache
import warnings
from dataclasses import dataclass
from typing import Optional, TypeVar, Union

import pytest

from fiddlehead import ProofFailed, TacticError
from fiddlehead.python import Module, Nat, Refuted, TranslationError, implies, monus
from fiddlehead.python.types import Values
from fiddlehead.syntax import TypeConst
from fiddlehead.tactics import auto, induct

A = TypeVar("A")
B = TypeVar("B")


@dataclass(frozen=True)
class Leaf:
    pass


@dataclass(frozen=True)
class Node:
    left: "Tree"
    value: Nat
    right: "Tree"


Tree = Union[Leaf, Node]


@pytest.fixture
def m():
    return Module()


def lines(module, function):
    return list(module.equations(function))


# -- translation -----------------------------------------------------------------


def test_match_on_a_list(m):
    @m.define
    def rev(xs: list[A]) -> list[A]:
        """Reverse a list."""
        match xs:
            case []:
                return []
            case [x, *rest]:
                return rev(rest) + [x]

    assert rev([1, 2, 3]) == [3, 2, 1]
    assert lines(m, rev) == ["rev(nil) = nil", "rev(x :: rest) = rev(rest) ++ x :: nil"]


def test_if_and_indexing_give_the_same_equations_as_match(m):
    @m.define
    def total(xs: list[Nat]) -> Nat:
        if len(xs) == 0:
            return 0
        x, rest = xs[0], xs[1:]
        return x + total(rest)

    assert lines(m, total) == ["total(nil) = 0", "total(x :: rest) = x + total(rest)"]


def test_first_matching_case_wins(m):
    @m.define
    def both(a: Nat, b: Nat) -> Nat:
        match a, b:
            case 0, _:
                return 1
            case _, 0:
                return 2
            case _:
                return 3

    assert lines(m, both) == ["both(0, b) = 1", "both(S(a), 0) = 2", "both(S(a), S(b)) = 3"]


def test_numbers_split_at_comparisons(m):
    @m.define
    def fib(n: Nat) -> Nat:
        return n if n < 2 else fib(n - 1) + fib(n - 2)

    assert lines(m, fib) == ["fib(0) = 0", "fib(1) = 1", "fib(S(S(n))) = fib(S(n)) + fib(n)"]


def test_subtraction_under_a_test(m):
    @m.define
    def distance(x: Nat, y: Nat) -> Nat:
        if x < y:
            return y - x
        return x - y

    assert lines(m, distance) == ["distance(x, y) = if(x < y, y - x, x - y)"]


def test_dataclasses(m):
    @m.define
    def mirror(t: Tree) -> Tree:
        match t:
            case Leaf():
                return t
            case Node(left, v, right=r):
                return Node(mirror(r), v, right=mirror(left))

    @m.define
    def size(t: Tree) -> Nat:
        if isinstance(t, Leaf):
            return 0
        return size(t.left) + 1 + size(t.right)

    assert lines(m, mirror)[1] == "mirror(Node(left, v, r)) = Node(mirror(r), v, mirror(left))"

    @m.theorem
    def mirror_mirror(t: Tree):
        return mirror(mirror(t)) == t

    @m.theorem
    def size_mirror(t: Tree):
        return size(mirror(t)) == size(t)

    assert mirror_mirror.prove().theorem.axioms == frozenset()
    assert size_mirror.prove()


def test_case_analysis_on_a_computed_value_uses_a_helper(m):
    @m.define
    def lookup(k: Nat, table: list[tuple[Nat, B]]) -> Optional[B]:
        match table:
            case []:
                return None
            case [(j, v), *rest]:
                return v if j == k else lookup(k, rest)

    @m.define
    def next_value(k: Nat, table: list[tuple[Nat, Nat]]) -> Nat:
        v = lookup(k, table)
        if v is None:
            return 0
        return v + 1

    assert lines(m, next_value) == [
        "next_value_case(none) = 0",
        "next_value_case(some(v)) = S(v)",
        "next_value(k, table) = next_value_case(lookup(k, table))",
    ]


def test_recursive_call_in_the_branches_of_a_helper(m):
    @m.define
    def first(xs: list[Optional[Nat]]) -> Optional[Nat]:
        match xs:
            case []:
                return None
            case [x, *rest]:
                return first(rest) if x is None else x

    @m.define
    def head(xs: list[Nat]) -> Optional[Nat]:
        return xs[0] if xs else None

    @m.define
    def collect(xss: list[list[Nat]]) -> list[Nat]:
        match xss:
            case []:
                return []
            case [xs, *rest]:
                match head(xs):
                    case None:
                        return collect(rest)
                    case x:
                        return [x] + collect(rest)

    assert first([None, 3, 4]) == 3
    assert collect([[1, 2], [], [3]]) == [1, 3]
    assert lines(m, collect)[-1].startswith("collect(xs :: rest) = collect_case(head(xs), ")


def test_tuples_keep_their_shape(m):
    @m.define
    def swap(p: tuple[A, B]) -> tuple[B, A]:
        x, y = p
        return y, x

    @m.define
    def rotate(p: tuple[Nat, bool, Nat]) -> tuple[bool, Nat, Nat]:
        return p[1], p[2], p[0]

    @m.define
    def inner(p: tuple[Nat, tuple[bool, Nat]]) -> bool:
        return swap(p)[0][0]

    @m.define
    def rotated_flag(p: tuple[Nat, bool, Nat]) -> bool:
        flag, _, _ = rotate(p)
        return flag

    assert rotate((1, True, 2)) == (True, 2, 1)

    @m.theorem
    def swap_swap(p: tuple[A, B]):
        return swap(swap(p)) == p

    assert swap_swap.prove()


def test_guards_or_patterns_and_fallthrough(m):
    # Python keeps x from a case whose guard failed.
    @m.define
    def odd_one(x: Nat, xs: list[Nat]) -> Nat:
        match xs:
            case [x, y] if x <= y:
                return y
            case [_] | [_, _]:
                pass
            case _:
                x = x + 7
        return x

    assert odd_one(9, [5, 3]) == 5  # compared with the equations by define


def test_features_do_not_depend_on_names(m):
    @m.define
    def count(x: Nat, xs: list[Nat]) -> Nat:
        return xs.count(x) if x in xs else 0

    @m.define
    def append(xs: list[A], ys: list[A]) -> list[A]:
        return ys if not xs else [xs[0], *append(xs[1:], ys)]

    @m.define
    def add(x: Nat, y: Nat) -> Nat:
        return max(x, y) + min(y, x)

    @m.define
    def some(x: Nat) -> Optional[Nat]:
        return x

    @m.theorem
    def same(xs: list[A], ys: list[A]):
        return append(xs, ys) == xs + ys

    assert same.prove()
    assert lines(m, append)[0] == "my_append(nil, ys) = ys"


def test_booleans_and_monus(m):
    @m.define
    def xor(a: bool, b: bool) -> bool:
        match a:
            case True:
                return not b
            case False:
                return b

    @m.define
    def between(x: Nat, y: Nat, z: Nat) -> bool:
        return x <= y < z or (x > 3 and not y != z)

    @m.define
    def pred(n: Nat) -> Nat:
        return monus(n, 1)


def test_equal_lists_from_functions_of_every_input_shape(m):
    @m.define
    def weave(xs: list[A], ys: list[A]) -> list[A]:
        match xs, ys:
            case [], _:
                return ys
            case _, []:
                return xs
            case [x, *xt], [y, *yt]:
                return [x, y] + weave(xt, yt)

    assert m._compare_with_python("weave", limit=400, seconds=60) == 400


def test_libraries():
    m = Module("lib.list", "lib.prod", "lib.option")

    @m.define
    def rev(xs: list[A]) -> list[A]:
        return rev(xs[1:]) + [xs[0]] if xs else []

    @m.define
    def index(x: Nat, xs: list[Nat]) -> Optional[tuple[Nat, Nat]]:
        return (x, xs.count(x)) if x in xs else None

    @m.theorem
    def count_rev(x: Nat, xs: list[Nat]):
        return rev(xs).count(x) == xs.count(x)

    assert count_rev.prove()


# -- rejected functions -----------------------------------------------------------


def rejected(m, function, *parts):
    with pytest.raises(TranslationError) as info:
        m.define(function)
    for part in parts:
        assert part in str(info.value)


def test_partial_functions(m):
    def head(xs: list[Nat]) -> Nat:
        return xs[0]

    def no_case(xs: list[Nat]) -> Nat:
        match xs:
            case [x]:
                return x

    def falls_off(n: Nat) -> Nat:
        if n == 0:
            return 1

    def pred(n: Nat) -> Nat:
        return n - 1

    def minus(x: Nat, y: Nat) -> Nat:
        return x - y

    rejected(m, head, "may be too short", "when xs = []", "return xs[0]")
    rejected(m, no_case, "no case matches", "when xs = []")
    rejected(m, falls_off, "without returning", "when n = n + 1")
    rejected(m, pred, "below zero", "monus", "when n = 0")
    rejected(m, minus, "below zero")


def test_unsupported_code(m):
    def loop(xs: list[Nat]) -> Nat:
        total = 0
        for x in xs:
            total = total + x
        return total

    def mutate(xs: list[Nat]) -> list[Nat]:
        xs.append(1)
        return xs

    def comprehension(xs: list[Nat]) -> list[Nat]:
        return [x + 1 for x in xs]

    def builtin(xs: list[Nat]) -> list[Nat]:
        return sorted(xs)

    def apply(x: Nat) -> Nat:
        return x(1)

    def default(x: Nat = 1) -> Nat:
        return x

    def truth(x: Optional[Nat]) -> bool:
        return True if x else False

    def unassigned(x: Nat) -> Nat:
        if x == 0:
            y = 1
        return y

    rejected(m, loop, "use recursion")
    rejected(m, mutate, "changes the list")
    rejected(m, comprehension, "comprehensions")
    rejected(m, builtin, "built-in sorted")
    rejected(m, apply, "functions as arguments")
    rejected(m, default, "defaults")
    rejected(m, truth, "is not None")
    rejected(m, unassigned, "y may not have a value")


def test_types(m):
    def integer(x: int) -> Nat:
        return 0

    def missing(x) -> Nat:
        return 0

    def wrong(x: Nat) -> bool:
        return x + 1

    def not_general(x: A) -> A:
        return 0

    def nested(x: Optional[A]) -> list[Optional[A]]:
        return [x]

    def wrap(x: A) -> Optional[A]:
        return x

    def doubly(x: Optional[Nat]) -> bool:
        return wrap(x) is None

    rejected(m, integer, "use Nat")
    rejected(m, missing, "argument x needs a type annotation")
    rejected(m, wrong, "expected bool, found Nat")
    rejected(m, not_general, "expected A, found Nat")
    m.define(nested)
    m.define(wrap)
    rejected(m, doubly, "Optional[Optional")


def test_dataclasses_that_cannot_be_datatypes(m):
    @dataclass
    class Mutable:
        x: Nat

    @dataclass(frozen=True)
    class Rose:
        children: "list[Rose]"

    def f(x: Mutable) -> Nat:
        return 0

    def g(x: Rose) -> Nat:
        return 0

    rejected(m, f, "frozen=True")
    rejected(m, g, "Rose cannot be declared")


def test_recursion_must_end(m):
    def forever(n: Nat) -> Nat:
        return forever(n)

    def up(n: Nat) -> Nat:
        return up(n + 1) if n > 0 else 0

    def nested(n: Nat) -> Nat:
        return 0 if n == 0 else nested(nested(n - 1))

    def even(n: Nat) -> bool:
        return True if n == 0 else odd(n - 1)  # noqa: F821

    rejected(m, forever, "recursion ends", "decreases=")
    rejected(m, up, "recursion ends")
    rejected(m, nested, "recursion ends", "argument of another")
    rejected(m, even, "odd is not defined yet")

    def wrong(i: Nat, n: Nat) -> Nat:
        return wrong(i + 1, n) if i < n else 0

    with pytest.raises(TranslationError, match="n does not get smaller in the call"):
        m.define(decreases="n")(wrong)
    with pytest.raises(TranslationError, match="not a Python expression"):
        m.define(decreases="n -")(wrong)


def test_a_rejected_definition_leaves_the_module_as_it_was(m):
    @m.define
    def double(n: Nat) -> Nat:
        return 0 if n == 0 else double(n - 1) + 2

    engine = m.engine

    def half(n: Nat) -> Nat:
        return half(n)

    rejected(m, half)
    assert m.engine is engine

    @m.define
    def half(n: Nat) -> Nat:  # noqa: F811
        return 0 if n < 2 else half(n - 2) + 1

    assert lines(m, half)[0] == "half(0) = 0"

    @m.theorem
    def half_double(n: Nat):
        return half(double(n)) == n

    assert half_double.prove()


def test_a_wrong_translation_is_caught(m, monkeypatch):
    from fiddlehead.python import translate

    monkeypatch.setattr(translate._Run, "_append", staticmethod(lambda a, b: translate.append(b, a)))

    def twice(xs: list[A], ys: list[A]) -> list[A]:
        return xs + ys

    rejected(m, twice, "the translation is wrong")


# -- theorems -----------------------------------------------------------------------


@pytest.fixture
def sorting():
    m = Module()

    @m.define
    def ins(x: Nat, ys: list[Nat]) -> list[Nat]:
        match ys:
            case []:
                return [x]
            case [y, *rest]:
                return [x] + ys if x <= y else [y] + ins(x, rest)

    @m.define
    def isort(xs: list[Nat]) -> list[Nat]:
        return ins(xs[0], isort(xs[1:])) if xs else []

    @m.define
    def is_sorted(xs: list[Nat]) -> bool:
        match xs:
            case [x, y, *rest]:
                return x <= y and is_sorted([y, *rest])
            case _:
                return True

    return m, ins, isort, is_sorted


def test_insertion_sort(sorting):
    m, ins, isort, is_sorted = sorting

    @m.theorem
    def len_ins(x: Nat, xs: list[Nat]):
        return len(ins(x, xs)) == len(xs) + 1

    @m.theorem
    def len_isort(xs: list[Nat]):
        return len(isort(xs)) == len(xs)

    @m.theorem
    def count_ins(x: Nat, y: Nat, xs: list[Nat]):
        return ins(x, xs).count(y) == ([x] + xs).count(y)

    @m.theorem
    def count_isort(y: Nat, xs: list[Nat]):
        return isort(xs).count(y) == xs.count(y)

    @m.theorem
    def sorted_cons_ins(h: Nat, x: Nat, t: list[Nat]):
        return implies(is_sorted([h] + t) and h <= x, is_sorted([h] + ins(x, t)))

    @m.theorem
    def sorted_ins(x: Nat, xs: list[Nat]):
        return implies(is_sorted(xs), is_sorted(ins(x, xs)))

    @m.theorem
    def sorted_isort(xs: list[Nat]):
        return is_sorted(isort(xs))

    for theorem in (len_ins, len_isort, count_ins, count_isort):
        assert theorem.prove()
    sorted_cons_ins.prove(by=induct("t", names=["k", "u"], arbitrary=["h"]) >> auto())
    assert sorted_ins.prove(induct="xs")
    assert sorted_isort.prove()
    assert sorted_isort.theorem.axioms == frozenset()


def test_false_statements_are_refuted_in_python(sorting):
    m, ins, isort, _ = sorting
    with pytest.raises(Refuted) as info:

        @m.theorem
        def wrong(xs: list[Nat]):
            return isort(xs) == xs

    assert info.value.arguments == {"xs": [1, 0]}
    assert str(info.value) == "wrong is false for xs = [1, 0]"


def test_hypotheses(m):
    @m.theorem
    def transitive(x: Nat, y: Nat, z: Nat):
        return implies(x <= y and y <= z, implies(x != z, x < z))

    clause = transitive.clause
    assert len(clause.assumptions) == 2 and len(clause.disequalities) == 1
    assert transitive(3, 1, 2) is True


def test_a_theorem_cannot_split_its_variables(m):
    with pytest.raises(TranslationError, match="define a function"):

        @m.theorem
        def bad(xs: list[Nat]):
            return xs[0] == xs[0]


def test_failed_and_interactive_proofs(m):
    @m.define
    def rev(xs: list[A]) -> list[A]:
        return rev(xs[1:]) + [xs[0]] if xs else []

    @m.theorem
    def rev_rev(xs: list[A]):
        return rev(rev(xs)) == xs

    with pytest.raises(ProofFailed):
        rev_rev.prove()
    assert not rev_rev.proved and "[not proved]" in str(rev_rev)

    @m.theorem
    def rev_append(xs: list[A], ys: list[A]):
        return rev(xs + ys) == rev(ys) + rev(xs)

    session = rev_append.session()
    session.induct("xs", names=["h", "t"])
    with pytest.raises(TacticError, match="goals remain"):
        rev_append.qed()
    session.auto()
    session.auto()
    rev_append.qed()
    assert rev_rev.prove() and rev_rev.prove()
    assert "[proved]" in str(rev_rev)
    assert "rev" in rev_rev._repr_html_()

    # Changing an unrelated function keeps both, replaying the session.
    @m.define
    def other(n: Nat) -> Nat:
        return n

    @m.define
    def other(n: Nat) -> Nat:  # noqa: F811
        return n + 1

    assert rev_append.proved and rev_rev.proved


# -- running cells again ----------------------------------------------------------------


def test_the_same_definition_again_changes_nothing(m):
    def cell():
        @m.define
        def double(n: Nat) -> Nat:
            return 0 if n == 0 else double(n - 1) + 2

        @m.theorem
        def double_add(n: Nat):
            return double(n) == n + n

        return double, double_add

    _, first = cell()
    first.prove()
    engine = m.engine
    _, second = cell()
    assert m.engine is engine
    assert second is first and second.proved


def test_changing_a_function(m):
    @m.define
    def step(n: Nat) -> Nat:
        return n + 1

    @m.define
    def twice(n: Nat) -> Nat:
        return step(step(n))

    @m.define
    def same(n: Nat) -> Nat:
        return 0 if n == 0 else same(n - 1) + 1

    @m.theorem
    def twice_two(n: Nat):
        return twice(n) == n + 2

    @m.theorem
    def same_same(n: Nat):
        return same(n) == n

    twice_two.prove()
    same_same.prove()

    @m.define
    def step(n: Nat) -> Nat:  # noqa: F811
        return n + 2

    assert lines(m, step) == ["step(n) = S(S(n))"]
    assert same_same.proved
    assert not twice_two.proved
    assert "twice changed" in str(twice_two)
    with pytest.raises(ProofFailed):
        twice_two.prove()


def test_changing_a_type_warns_about_functions_that_relied_on_it(m):
    @m.define
    def f(n: Nat) -> Nat:
        return n

    @m.define
    def g(n: Nat) -> Nat:
        return f(n) + 1

    with pytest.warns(UserWarning, match="g no longer translates"):

        @m.define
        def f(n: Nat) -> bool:  # noqa: F811
            return n == 0


def test_changing_a_dataclass(m):
    def version(extra):
        if extra:

            @dataclass(frozen=True)
            class Point:
                x: Nat
                y: Nat

        else:

            @dataclass(frozen=True)
            class Point:
                x: Nat

        @m.define
        def get_x(p: Point) -> Nat:
            return p.x

        @m.theorem
        def get(p: Point):
            return get_x(p) == get_x(p)

        return get_x

    with warnings.catch_warnings():
        warnings.simplefilter("error")
        assert lines(m, version(False)) == ["get_x(Point(x)) = x"]
        engine = m.engine
        version(False)
        assert m.engine is engine
        assert lines(m, version(True)) == ["get_x(Point(x, y)) = x"]


def test_shared_module():
    import fiddlehead.python as fp

    fp.reset()

    @fp.define
    def inc(n: Nat) -> Nat:
        return n + 1

    @fp.theorem
    def inc_lt(n: Nat):
        return n < inc(n)

    assert inc_lt.prove()
    assert str(fp.equations(inc)) == "inc(n) = S(n)"
    fp.reset()
    with pytest.raises(ValueError):
        fp.equations(inc)


def test_values_are_enumerated_once():
    state = Module()._state
    sorts = (TypeConst("List", (TypeConst("Nat"),)), TypeConst("Nat"))
    seen = [pair for size in range(6) for pair in Values(state.logic).tuples(sorts, size)]
    assert len(seen) == len(set(seen)) > 50


def test_tests_settled_by_an_enclosing_test(m):
    @m.define
    def compare(x: Nat, y: Nat) -> Nat:
        if x <= y:
            return 0
        elif y < x:
            return x - y

    assert lines(m, compare) == ["compare(x, y) = if(x <= y, 0, x - y)"]


def test_running_a_dataclass_cell_again():
    """Cells run in one namespace, as in a notebook."""

    cells = {
        "types": """
@dataclass(frozen=True)
class Tip: pass
@dataclass(frozen=True)
class Fork:
    left: "Bush"
    right: "Bush"
Bush = Union[Tip, Fork]
""",
        "size": """
@m.define
def size(t: Bush) -> Nat:
    match t:
        case Tip(): return 1
        case Fork(a, b): return size(a) + size(b)
""",
        "theorem": """
@m.theorem
def size_positive(t: Bush):
    return 0 < size(t)
""",
    }
    space = {"m": Module(), "dataclass": dataclass, "Union": Union, "Nat": Nat, "__name__": __name__}

    def run(name, text):
        filename = f"<cell {name} {len(linecache.cache)}>"
        linecache.cache[filename] = (len(text), None, text.splitlines(True), filename)
        exec(compile(text, filename, "exec"), space)

    for name in ("types", "size", "theorem", "types", "size"):
        run(name, cells[name])
    # The theorem's annotation still refers to the first classes.
    assert space["size_positive"].test() > 10
    run("size", cells["size"].replace("+ size(b)", "+ size(b) + 1"))
    assert space["size_positive"].test() > 10
    assert lines(space["m"], space["size"])[1] == "size(Fork(a, b)) = S(size(a) + size(b))"


# -- recursion that is not structural ------------------------------------------------------


def define_merge(m):
    @m.define
    def merge(xs: list[Nat], ys: list[Nat]) -> list[Nat]:
        match xs, ys:
            case [], _:
                return ys
            case _, []:
                return xs
            case [x, *xt], [y, *yt]:
                return [x] + merge(xt, ys) if x <= y else [y] + merge(xs, yt)

    return merge


def test_merge_sort(m):
    merge = define_merge(m)

    @m.define
    def split(xs: list[A]) -> tuple[list[A], list[A]]:
        match xs:
            case [x, y, *rest]:
                a, b = split(rest)
                return [x, *a], [y, *b]
            case _:
                return xs, []

    @m.define
    def sort(xs: list[Nat]) -> list[Nat]:
        if len(xs) < 2:
            return xs
        a, b = split(xs)
        return merge(sort(a), sort(b))

    @m.define
    def is_sorted(xs: list[Nat]) -> bool:
        match xs:
            case [x, y, *rest]:
                return x <= y and is_sorted([y, *rest])
            case _:
                return True

    assert lines(m, merge)[2] == (
        "merge(x :: xt, y :: yt) = if(x <= y, x :: merge(xt, y :: yt), y :: merge(x :: xt, yt))"
    )
    assert m._compare_with_python("sort", limit=100, seconds=60) == 100

    @m.theorem
    def count_merge(n: Nat, xs: list[Nat], ys: list[Nat]):
        return merge(xs, ys).count(n) == xs.count(n) + ys.count(n)

    @m.theorem
    def count_split(n: Nat, xs: list[Nat]):
        return split(xs)[0].count(n) + split(xs)[1].count(n) == xs.count(n)

    @m.theorem
    def count_sort(n: Nat, xs: list[Nat]):
        return sort(xs).count(n) == xs.count(n)

    @m.theorem
    def sorted_merge(xs: list[Nat], ys: list[Nat]):
        return implies(is_sorted(xs) and is_sorted(ys), is_sorted(merge(xs, ys)))

    @m.theorem
    def sorted_sort(xs: list[Nat]):
        return is_sorted(sort(xs))

    for theorem in (count_merge, count_split, count_sort, sorted_merge, sorted_sort):
        assert theorem.prove().theorem.axioms == frozenset()


def test_choosing_the_call_to_follow(m):
    merge = define_merge(m)

    @m.theorem
    def length(xs: list[Nat], ys: list[Nat]):
        return len(merge(xs, ys)) == len(xs) + len(ys)

    assert length.prove(induct="merge(xs, ys)")
    assert length.prove(induct=merge)
    with pytest.raises(ValueError, match="has no argument zs"):
        length.prove(induct="zs")
    with pytest.raises(ValueError, match="variable of its own"):
        length.prove(induct="merge(xs, xs)")
    session = length.session()
    session.induct_call("merge(xs, ys)")
    assert len(session.goals) == 3
    while session.goals:
        session.auto()
    assert length.qed()


def test_gcd_and_datatypes(m):
    @m.define
    def gcd(a: Nat, b: Nat) -> Nat:
        if a == 0:
            return b
        if b == 0:
            return a
        return gcd(a, b - a) if a <= b else gcd(a - b, b)

    assert gcd(12, 18) == 6

    @m.define
    def zigzag(a: Tree, b: Tree) -> Tree:
        match a:
            case Leaf():
                return b
            case Node(left, v, right):
                return Node(zigzag(b, left), v, right)

    @m.define
    def size(t: Tree) -> Nat:
        return 0 if isinstance(t, Leaf) else size(t.left) + 1 + size(t.right)

    @m.theorem
    def size_zigzag(a: Tree, b: Tree):
        return size(zigzag(a, b)) == size(a) + size(b)

    assert size_zigzag.prove()


@pytest.mark.parametrize("shape", ["outer", "inner", "and"])
def test_counting_up(m, shape):
    """Equations that apply to their own recursive calls."""

    if shape == "outer":

        @m.define(decreases="monus(n, i)")
        def upto(i: Nat, n: Nat) -> list[Nat]:
            return [i] + upto(i + 1, n) if i < n else []

    elif shape == "inner":

        @m.define(decreases="monus(n, i)")
        def upto(i: Nat, n: Nat) -> list[Nat]:
            return [i] + (upto(i + 1, n) if i < n else [])

    else:

        @m.define(decreases="monus(n, i)")
        def found(i: Nat, n: Nat) -> bool:
            return i == n or (i < n and found(i + 1, n))

        @m.theorem
        def less(i: Nat, n: Nat):
            return implies(i <= n and i != n, i + 1 <= n)

        assert less.prove()

        @m.theorem
        def found_if(i: Nat, n: Nat):
            return implies(i <= n, found(i, n))

        @m.theorem
        def found_only_if(i: Nat, n: Nat):
            return implies(found(i, n), i <= n)

        assert found_if.prove()
        assert found_only_if.prove()
        return

    @m.theorem
    def step(i: Nat, n: Nat):
        return implies(i < n, monus(n, i + 1) + 1 == monus(n, i))

    assert step.prove()
    if shape == "outer":

        @m.theorem
        def length(i: Nat, n: Nat):
            return len(upto(i, n)) == monus(n, i)

    else:

        @m.theorem
        def length(i: Nat, n: Nat):
            return len(upto(i, n)) == monus(n, i) + 1

    assert length.prove()


def test_a_definition_that_needs_a_theorem_survives_rebuilding(m):
    @m.define
    def other(n: Nat) -> Nat:
        return n

    @m.define
    def shrink(xs: list[Nat]) -> list[Nat]:
        match xs:
            case [x, *rest]:
                return shrink(rest) if x == 0 else [x] + shrink(rest)
            case []:
                return []

    @m.theorem
    def shrink_len(xs: list[Nat]):
        return len(shrink(xs)) <= len(xs)

    shrink_len.prove()

    @m.define
    def peel(xs: list[Nat]) -> Nat:
        return 0 if not xs else peel(shrink(xs[1:])) + 1

    @m.theorem
    def peel_positive(xs: list[Nat]):
        return implies(len(xs) > 0, peel(xs) > 0)

    peel_positive.prove()

    with warnings.catch_warnings():
        warnings.simplefilter("error")

        @m.define
        def other(n: Nat) -> Nat:  # noqa: F811
            return n + 1

        @m.define
        def other(n: Nat) -> Nat:  # noqa: F811
            return n + 2

    assert shrink_len.proved and peel_positive.proved
    assert [name for _, name in m._history] == ["shrink", "shrink_len", "peel", "peel_positive", "other"]

    # An edit that is rejected changes nothing, proofs included.
    engine = m.engine

    def shrink(xs: list[Nat]) -> list[Nat]:  # noqa: F811
        return shrink(xs)

    rejected(m, shrink, "recursion ends")
    assert m.engine is engine and shrink_len.proved and peel_positive.proved
    assert len(lines(m, peel)) == 2
