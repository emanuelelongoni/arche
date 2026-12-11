"""Cross-check finite direct decompositions with GAP's normal subgroup lattice."""
from itertools import combinations

from sage.all import ZZ, Zmod, libgap


def direct_decompositions(group):
    order = int(group.Size())
    normal = [sub for sub in libgap.NormalSubgroups(group) if 1 < sub.Size() < order]
    return [
        (left, right)
        for left, right in combinations(normal, 2)
        if left.Size() * right.Size() == order and libgap.Intersection(left, right).Size() == 1
    ]


for n in range(3, 25):
    dihedral = libgap.DihedralGroup(2 * n)
    decompositions = direct_decompositions(dihedral)
    assert len(decompositions) == (2 if n % 4 == 2 else 0)
    for left, right in decompositions:
        assert sorted([int(left.Size()), int(right.Size())]) == [2, n]

for n in range(2, 13):
    for group in libgap.AllSmallGroups(n):
        if direct_decompositions(group):
            continue
        nontrivial = [sub for sub in libgap.NormalSubgroups(group) if sub.Size() > 1]
        disjoint = [(left, right) for left, right in combinations(nontrivial, 2)
                    if libgap.Intersection(left, right).Size() == 1]
        if n < 12:
            assert not disjoint

dic = libgap.SmallGroup(12, 1)
assert sum(element.Order() == 2 for element in dic.AsList()) == 1
assert not direct_decompositions(dic)
assert sorted(int(sub.Size()) for sub in libgap.NormalSubgroups(dic)) == [1, 2, 3, 6, 12]

for prime in (2, 3, 5, 7):
    group = libgap.AbelianGroup([prime, prime**2])
    assert len(direct_decompositions(group)) == prime**2

assert len(direct_decompositions(libgap.DirectProduct(libgap.SymmetricGroup(3),
                                                     libgap.SymmetricGroup(3)))) == 1
quaternion_product = libgap.DirectProduct(libgap.QuaternionGroup(8), libgap.CyclicGroup(2))
decompositions = direct_decompositions(quaternion_product)
order_two_factors = {tuple(sorted(map(str, factor.AsList())))
                     for pair in decompositions for factor in pair if factor.Size() == 2}
assert len(order_two_factors) == 2

for n in range(3, 515):
    ring = Zmod(n)
    order = ring.unit_group_order()
    expected = n == 4 or (
        (ZZ(n).is_prime() and ZZ(n - 1).is_power_of(2))
        or (n % 2 == 0 and ZZ(n // 2).is_prime() and ZZ(n // 2 - 1).is_power_of(2))
    )
    actual = order > 1 and ZZ(order).is_prime_power() and ring.multiplicative_group_is_cyclic()
    assert actual == expected
print("Indecomposability checks passed")
