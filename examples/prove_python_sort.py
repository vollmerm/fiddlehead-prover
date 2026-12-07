"""Insertion sort as a Python function, and a proof that it sorts."""

from fiddlehead.python import Nat, define, equations, implies, theorem
from fiddlehead.tactics import auto, induct


@define
def insert(x: Nat, ys: list[Nat]) -> list[Nat]:
    match ys:
        case []:
            return [x]
        case [y, *rest]:
            if x <= y:
                return [x, y, *rest]
            return [y] + insert(x, rest)


@define
def sort(xs: list[Nat]) -> list[Nat]:
    match xs:
        case []:
            return []
        case [x, *rest]:
            return insert(x, sort(rest))


@define
def is_sorted(xs: list[Nat]) -> bool:
    match xs:
        case [x, y, *rest]:
            return x <= y and is_sorted([y, *rest])
        case _:
            return True


# The result has the same elements, each as many times.


@theorem
def count_insert(x: Nat, y: Nat, ys: list[Nat]):
    return insert(x, ys).count(y) == ([x] + ys).count(y)


@theorem
def count_sort(y: Nat, xs: list[Nat]):
    return sort(xs).count(y) == xs.count(y)


# The result is in order.


@theorem
def sorted_cons_insert(h: Nat, x: Nat, t: list[Nat]):
    return implies(is_sorted([h] + t) and h <= x, is_sorted([h] + insert(x, t)))


@theorem
def sorted_insert(x: Nat, ys: list[Nat]):
    return implies(is_sorted(ys), is_sorted(insert(x, ys)))


@theorem
def sorted_sort(xs: list[Nat]):
    return is_sorted(sort(xs))


if __name__ == "__main__":
    print(sort([3, 1, 2]))
    print(equations(insert))
    count_insert.prove()
    count_sort.prove()
    sorted_cons_insert.prove(by=induct("t", arbitrary=["h"]) >> auto())
    sorted_insert.prove()
    sorted_sort.prove()
    for result in (count_sort, sorted_sort):
        print(result)
        assert result.theorem is not None and not result.theorem.axioms
