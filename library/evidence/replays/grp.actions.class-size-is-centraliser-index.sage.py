"""Replay the class-size assertions on every element of small finite groups."""

from itertools import product

from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap


def check_group(group):
    elements = list(group.Elements())
    inverses = {x: x**-1 for x in elements}
    class_sizes = {}

    for a in elements:
        centraliser = {x for x in elements if x * a == a * x}
        assert centraliser == set(group.Centralizer(a).Elements())
        coset = {x: frozenset(x * c for c in centraliser) for x in elements}
        conjugate = {x: x * a * inverses[x] for x in elements}
        for x, y in product(elements, repeat=2):
            assert (conjugate[x] == conjugate[y]) == (inverses[y] * x in centraliser)
            assert (inverses[y] * x in centraliser) == (coset[x] == coset[y])

        coset_to_conjugate = {coset[x]: conjugate[x] for x in elements}
        conjugacy_class = frozenset(conjugate.values())
        assert set(coset_to_conjugate) == set(coset.values())
        assert set(coset_to_conjugate.values()) == conjugacy_class
        assert len(coset_to_conjugate) == len(conjugacy_class)
        assert conjugacy_class == frozenset(group.ConjugacyClass(a).Elements())
        assert len(conjugacy_class) == len(elements) // len(centraliser)
        assert len(conjugacy_class) * len(centraliser) == len(elements)
        assert len(elements) % len(conjugacy_class) == 0
        class_sizes[conjugacy_class] = len(conjugacy_class)

    assert sum(class_sizes.values()) == len(elements)
    return sorted(class_sizes.values())


def main():
    print(f"Sage {SAGE_VERSION}")
    small_count = 0
    element_count = 0
    for order in range(1, 13):
        for index in range(1, int(gap.NumberSmallGroups(order)) + 1):
            check_group(gap.SmallGroup(order, index))
            small_count += 1
            element_count += order
    print(f"Exhaustive through order 12: {small_count} groups, {element_count} elements".replace("R-order", "order"))

    heisenberg = gap.SmallGroup(27, 3)
    assert not heisenberg.IsAbelian() and int(heisenberg.Exponent()) == 3
    larger_groups = (
        ("S4", gap.SymmetricGroup(4), [1, 3, 6, 6, 8]),
        ("A5", gap.AlternatingGroup(5), [1, 12, 12, 15, 20]),
        ("nonabelian group of order 27 and exponent 3", heisenberg, [1] * 3 + [3] * 8),
    )
    for name, group, expected in larger_groups:
        sizes = check_group(group)
        assert sizes == expected
        print(f"{name}: verified class sizes {sizes}")


if __name__ == "__main__":
    main()
