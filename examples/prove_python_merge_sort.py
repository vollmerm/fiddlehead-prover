"""Merge sort as a Python function, and a proof that it sorts.

Neither ``merge`` nor ``sort`` recurses on a part of one argument. That they
end is proved from the lengths of the lists.
"""

from typing import TypeVar

from fiddlehead.python import Nat, define, equations, implies, theorem

A = TypeVar("A")


@define
def merge(xs: list[Nat], ys: list[Nat]) -> list[Nat]:
    match xs, ys:
        case [], _:
            return ys
        case _, []:
            return xs
        case [x, *xt], [y, *yt]:
            return [x] + merge(xt, ys) if x <= y else [y] + merge(xs, yt)


@define
def split(xs: list[A]) -> tuple[list[A], list[A]]:
    match xs:
        case [x, y, *rest]:
            a, b = split(rest)
            return [x, *a], [y, *b]
        case _:
            return xs, []


@define
def sort(xs: list[Nat]) -> list[Nat]:
    if len(xs) < 2:
        return xs
    a, b = split(xs)
    return merge(sort(a), sort(b))


@define
def is_sorted(xs: list[Nat]) -> bool:
    match xs:
        case [x, y, *rest]:
            return x <= y and is_sorted([y, *rest])
        case _:
            return True


# The result has the same elements, each as many times.


@theorem
def count_merge(n: Nat, xs: list[Nat], ys: list[Nat]):
    return merge(xs, ys).count(n) == xs.count(n) + ys.count(n)


@theorem
def count_split(n: Nat, xs: list[Nat]):
    return split(xs)[0].count(n) + split(xs)[1].count(n) == xs.count(n)


@theorem
def count_sort(n: Nat, xs: list[Nat]):
    return sort(xs).count(n) == xs.count(n)


# The result is in order.


@theorem
def sorted_merge(xs: list[Nat], ys: list[Nat]):
    return implies(is_sorted(xs) and is_sorted(ys), is_sorted(merge(xs, ys)))


@theorem
def sorted_sort(xs: list[Nat]):
    return is_sorted(sort(xs))


if __name__ == "__main__":
    print(sort([3, 1, 2]))
    print(equations(merge))
    count_merge.prove(induct=merge)
    count_split.prove(induct=split)
    count_sort.prove(induct=sort)
    sorted_merge.prove(induct=merge)
    sorted_sort.prove(induct=sort)
    for result in (count_sort, sorted_sort):
        print(result)
        assert result.theorem is not None and not result.theorem.axioms
