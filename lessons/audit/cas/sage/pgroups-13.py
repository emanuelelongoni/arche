"""Cross-check extraspecial examples with SageMath linear algebra and GAP."""
from collections import Counter

from sage.all import GF, VectorSpace, libgap, matrix


def extraspecial_groups(p, n):
    return [group for group in libgap.AllSmallGroups(p**(1+2*n))
            if int(group.Centre().Size()) == p and int(group.DerivedSubgroup().Size()) == p]


def number_with_trivial_power(group, p):
    identity = group.One()
    return sum(1 for g in group.Elements() if g**p == identity)


def subgroup_types(groups, order):
    return Counter(tuple(map(int, h.IdGroup())) for h in groups if int(h.Size()) == order)


for p, n in [(2, 1), (2, 2), (3, 1), (3, 2), (5, 1), (11, 1)]:
    groups = extraspecial_groups(p, n)
    assert len(groups) == 2
    expected = [4**n-2**n, 4**n+2**n] if p == 2 else [p**(2*n), p**(1+2*n)]
    assert sorted(number_with_trivial_power(group, p) for group in groups) == expected
    for group in groups:
        assert int(group.FrattiniSubgroup().Size()) == p
        assert int(group.NrConjugacyClasses()) == p**(2*n)+p-1
        maximal_abelian = [h for h in group.AllSubgroups()
                           if h.IsAbelian() and int(group.Centralizer(h).Size()) == int(h.Size())]
        assert {int(h.Size()) for h in maximal_abelian} == {p**(n+1)}
        assert len(maximal_abelian) == (p+1 if n == 1 else (p+1)*(p*p+1))

plus, minus = sorted(extraspecial_groups(2, 2),
                     key=lambda group: number_with_trivial_power(group, 2), reverse=True)
assert len(plus.AllSubgroups()) == 110 and len(minus.AllSubgroups()) == 78
d4 = libgap.DihedralGroup(8)
q8 = libgap.QuaternionGroup(8)
c2 = libgap.CyclicGroup(2)
d4_id = tuple(map(int, d4.IdGroup()))
q8_id = tuple(map(int, q8.IdGroup()))
assert {key: count for key, count in subgroup_types(plus.AllSubgroups(), 8).items()
        if key in {d4_id, q8_id}} == {d4_id: 18, q8_id: 2}
assert {key: count for key, count in subgroup_types(minus.AllSubgroups(), 8).items()
        if key in {d4_id, q8_id}} == {d4_id: 10, q8_id: 10}
plus_16 = subgroup_types(plus.AllSubgroups(), 16)
minus_16 = subgroup_types(minus.AllSubgroups(), 16)
assert len(plus_16) == len(minus_16) == 2
assert sorted(plus_16.values()) == [6, 9] and sorted(minus_16.values()) == [5, 10]
assert plus_16[tuple(map(int, libgap.DirectProduct(c2, d4).IdGroup()))] == 9
assert minus_16[tuple(map(int, libgap.DirectProduct(c2, q8).IdGroup()))] == 5

for p in [2, 3, 5]:
    field = GF(p)
    space = VectorSpace(field, 4)
    form = matrix(field, [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
    assert sum(1 for plane in space.subspaces(2)
               if (plane.basis()[0] * form * plane.basis()[1]) == 0) == (p+1)*(p*p+1)

print("Extraspecial group, subgroup, and symplectic plane checks passed.")
