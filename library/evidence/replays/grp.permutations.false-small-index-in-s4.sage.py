"""Finite replay of the small-index witness and its neighboring degrees."""

from sage.all import AlternatingGroup, SymmetricGroup
from sage.version import version


def pairing_stabilizer(group, partition):
    return frozenset(
        g for g in group
        if frozenset(frozenset(g(x) for x in block) for block in partition)
        == partition
    )


def main():
    group = SymmetricGroup(4)
    identity = group.one()
    partitions = [
        frozenset((frozenset((1, partner)), frozenset({2, 3, 4} - {partner})))
        for partner in (2, 3, 4)
    ]
    stabilizers = [pairing_stabilizer(group, partition) for partition in partitions]
    elements = stabilizers[1]
    listed = {
        group(cycles) for cycles in (
            (), (1, 3), (2, 4), [(1, 3), (2, 4)], [(1, 2), (3, 4)],
            [(1, 4), (2, 3)], (1, 2, 3, 4), (1, 4, 3, 2),
        )
    }
    assert len(listed) == 8
    assert elements == listed
    assert identity in elements
    assert all(g**-1 in elements for g in elements)
    assert all(g * h in elements for g in elements for h in elements)
    subgroup = group.subgroup(list(elements))
    assert set(subgroup) == elements
    assert group.order() == 3 * subgroup.order()
    alternating = frozenset(group(g) for g in AlternatingGroup(4))
    assert elements != alternating
    assert not subgroup.is_normal(group)
    swap = group((1, 2))
    conjugate = swap * group((1, 3)) * swap**-1
    assert conjugate == group((2, 3))
    assert conjugate not in elements
    print("S_4 witness: the eight listed elements form the pairing stabilizer of index 3, distinct from A_4 and non-normal by the stated conjugation")

    small = {
        frozenset(h) for h in group.subgroups()
        if h.order() < group.order() < 4 * h.order()
    }
    assert len(set(stabilizers)) == 3
    assert all(len(stabilizer) == 8 for stabilizer in stabilizers)
    assert small == {alternating, *stabilizers}
    print("S_4 subgroups: exhaustive enumeration gives A_4 and the three order-8 pairing stabilizers at proper index below 4")

    cosets = list({frozenset(g * h for h in elements) for g in group})
    assert len(cosets) == 3
    actions = {
        g: tuple(cosets.index(frozenset(g * x for x in coset)) for coset in cosets)
        for g in group
    }
    klein_four = {
        identity, group([(1, 2), (3, 4)]), group([(1, 3), (2, 4)]),
        group([(1, 4), (2, 3)]),
    }
    assert {g for g, action in actions.items() if action == (0, 1, 2)} == klein_four
    assert len(set(actions.values())) == 6
    print("S_4 left coset action: kernel is the double-transposition Klein four group and image order is 6")

    for degree in (3, 5, 6, 7):
        group = SymmetricGroup(degree)
        alternating = frozenset(group(g) for g in AlternatingGroup(degree))
        if degree == 3:
            subgroups = group.subgroups()
            enumeration = "all subgroups"
        else:
            subgroups = group.conjugacy_classes_subgroups()
            enumeration = "one representative per subgroup conjugacy class"
        small = {
            frozenset(h) for h in subgroups
            if h.order() < group.order() < degree * h.order()
        }
        assert small == {alternating}
        print(f"S_{degree}: A_{degree} is the unique proper subgroup of index below {degree} ({enumeration})")


if __name__ == "__main__":
    print(f"Sage {version}")
    main()
