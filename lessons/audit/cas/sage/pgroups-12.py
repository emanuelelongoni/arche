"""Enumerate prime-order subgroup and quaternion examples with sage -python."""
from collections import Counter

from sage.all import ZZ, libgap


def order_counts(group):
    return Counter(int(element.Order()) for element in group.Elements())


def abelian_normal_rank_two(group, p):
    return any(int(h.Size()) == p*p and not h.IsCyclic() for h in group.NormalSubgroups())


for n in range(1, 7):
    N = 2**(n-1)
    quaternion_count = 0
    three_involution_count = 0
    for group in libgap.AllSmallGroups(2**n):
        orders = order_counts(group)
        is_cyclic = group.IsCyclic()
        is_quaternion = not is_cyclic and orders[2] == 1
        if n == 4 and orders[2] == 3:
            three_involution_count += 1
        if is_quaternion:
            quaternion_count += 1
            counts = Counter(int(h.Size()) for h in group.AllSubgroups())
            assert counts == {1: 1, 2: 1, 2**n: 1, **{
                2**m: 2**(n-m)+1 for m in range(2, n)
            }}
            assert len(group.NormalSubgroups()) == n+3
            derived_quotient = group.FactorGroup(group.DerivedSubgroup())
            assert order_counts(derived_quotient) == {1: 1, 2: 3}
            class_sizes = Counter(int(c.Size()) for c in group.ConjugacyClasses())
            assert class_sizes == Counter([1, 1] + [2]*(N//2-1) + [N//2]*2)
        dihedral_or_semidihedral = n >= 4 and orders[N] and orders[2] in {N+1, N//2+1}
        assert abelian_normal_rank_two(group, 2) != bool(
            is_cyclic or is_quaternion or dihedral_or_semidihedral
        )
    assert quaternion_count == int(n >= 3)
    if n == 4:
        assert three_involution_count == 5

for p, n in [(3, 2), (3, 3), (3, 4), (5, 3), (7, 3)]:
    for group in libgap.AllSmallGroups(p**n):
        assert (order_counts(group)[p] == p-1) == bool(group.IsCyclic())
        assert abelian_normal_rank_two(group, p) != bool(group.IsCyclic())

for q in [3, 5, 7, 9, 11, 13, 17, 25, 27]:
    group = libgap.SL(2, q)
    sylow = group.SylowSubgroup(2)
    assert int(sylow.Size()) == 2**ZZ(q*q-1).valuation(2)
    assert not sylow.IsAbelian()
    assert order_counts(sylow)[2] == 1

print("Unique prime-order subgroups, quaternion counts, and special linear checks passed.")
