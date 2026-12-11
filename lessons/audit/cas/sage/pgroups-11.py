"""Verify cyclic index-p families using the GAP Small Groups library in SageMath."""
from collections import Counter

from sage.all import GF, Integers, libgap, matrix

for p in [3, 5, 7, 11]:
    for m in range(2, 5):
        ring = Integers(p**m)
        assert ring(p+1).multiplicative_order() == p**(m-1)
        assert {r for r in ring if r**p == 1} == {ring(1+k*p**(m-1)) for k in range(p)}

for m in range(3, 11):
    ring = Integers(2**m)
    assert ring(5).multiplicative_order() == 2**(m-2)
    assert {r for r in ring if r**2 == 1} == {ring(r) for r in [1, -1, 1+2**(m-1), -1+2**(m-1)]}


def order_counts(group):
    return Counter(int(element.Order()) for element in group.Elements())


for n in range(4, 7):
    N = 2**(n-1)
    families = {}
    for group in libgap.AllSmallGroups(2**n):
        if group.IsAbelian():
            continue
        orders = order_counts(group)
        if orders[N]:
            assert orders[2] not in families
            families[orders[2]] = group
    assert set(families) == {1, 3, N//2+1, N+1}
    for involutions, aut_order, subgroups_of_order_4 in [
        (1, N*N//2, N//2+1),
        (3, 2*N, 3),
        (N//2+1, N*N//4, N//2+1),
        (N+1, N*N//2, N//2+1),
    ]:
        group = families[involutions]
        assert int(group.AutomorphismGroup().Size()) == aut_order
        assert sum(int(h.Size()) == 4 for h in group.AllSubgroups()) == subgroups_of_order_4
        if involutions == 3:
            assert int(group.NilpotencyClassOfGroup()) == 2
            assert order_counts(group) == order_counts(libgap.AbelianGroup([N, 2]))
        else:
            assert int(group.NilpotencyClassOfGroup()) == n-1
            assert int(group.NrConjugacyClasses()) == N//2+3

for p, n in [(3, 3), (3, 4), (5, 3), (7, 3)]:
    candidates = [
        group for group in libgap.AllSmallGroups(p**n)
        if not group.IsAbelian() and order_counts(group)[p**(n-1)]
    ]
    assert len(candidates) == 1
    group = candidates[0]
    assert int(group.Centre().Size()) == p**(n-2)
    assert int(group.DerivedSubgroup().Size()) == p
    assert order_counts(group) == order_counts(libgap.AbelianGroup([p**(n-1), p]))
    assert sum(1 for h in group.MaximalSubgroups() if h.IsCyclic()) == p

field = GF(3)
g = matrix(field, [[1, 1], [2, 1]])
y = matrix(field, [[1, 0], [0, 2]])
assert g.multiplicative_order() == 8 and y*g*y.inverse() == g**3
assert (g*y)**2 == g**4 and (g*y)*g**2*(g*y).inverse() == g**(-2)
print("Unit groups, cyclic maximal subgroups, automorphisms, and matrix checks passed.")
