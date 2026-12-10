"""Recompute concrete claims in abelian lesson 13 with sage -python."""
from collections import Counter
from math import lcm
from itertools import product

from sage.all import (
    QQ, ZZ, Partitions, SymmetricGroup, Zmod, euler_phi, libgap, matrix,
    prod, vector,
)


def unit_group(n):
    ring = Zmod(n)
    return [x for x in ring if x.is_unit()]


def signature(elements):
    return Counter(int(x.multiplicative_order()) for x in elements)


def cyclic_product_signature(orders):
    coordinates = [[Zmod(n)(i).additive_order() for i in range(n)] for n in orders]
    return Counter(lcm(*values) for values in product(*coordinates))


for n, orders in [(20, [2, 4]), (24, [2, 2, 2])]:
    units = unit_group(n)
    assert signature(units) == cyclic_product_signature(orders)
    assert prod(units) == 1
assert [int(prod(unit_group(n))) for n in (5, 9, 18, 27)] == [4, 8, 17, 26]
assert [n for n in range(1, 257) if euler_phi(n) == 8] == [15, 16, 20, 24, 30]
assert {n: signature(unit_group(n)) for n in (17, 32, 34, 40, 48, 60)} == {
    n: cyclic_product_signature(orders) for n, orders in (
        (17, [16]), (32, [2, 8]), (34, [16]), (40, [2, 2, 4]),
        (48, [2, 2, 4]), (60, [2, 2, 4])
    )
}
assert [n for n in range(1, 257) if euler_phi(n) == 16] == [17, 32, 34, 40, 48, 60]

assert [n for n in range(1, 101) if prod(
    Partitions(e).cardinality() for _, e in ZZ(n).factor()
) == 5] == [16, 48, 80, 81]
assert sum(x*y == y*x for x, y in product(list(SymmetricGroup(3)), repeat=2)) == 18

group = libgap.AbelianGroup([12, 12])
counts = Counter(int(h.Size()) for h in group.AllSubgroups())
assert sum(counts.values()) == 90
assert [counts[n] for n in (18, 24, 12)] == [3, 12, 28]

group = libgap.AbelianGroup([6, 12])
quotients = Counter(tuple(sorted(int(n) for n in (group / h).AbelianInvariants()))
                    for h in group.AllSubgroups())
assert [quotients[key] for key in ((2, 3), (3, 4), (2, 2), (2, 2, 3, 3))] == [
    12, 8, 1, 1
]

relations = matrix(ZZ, [[2, 4, 6], [4, 2, 6], [6, 6, 6]])
assert list(relations.smith_form(transformation=False).diagonal()) == [2, 6, 6]
for representative, order in [([1, 0, 0], 6), ([1, -1, 0], 2)]:
    coordinates = vector(QQ, representative) * relations.change_ring(QQ).inverse()
    assert prod(c.denominator() for c in coordinates) % order == 0
    assert min(k for k in range(1, 7) if all(k*c in ZZ for c in coordinates)) == order
index_four = [matrix(ZZ, [[a, b], [0, 4//a]]) for a in (1, 2, 4)
              for b in range(4//a)]
assert Counter(tuple(m.smith_form(transformation=False).diagonal()) for m in index_four) == {
    (1, 4): 6, (2, 2): 1
}
for t in range(-30, 31):
    m = matrix(ZZ, [[2, t], [t, 5]])
    assert tuple(m.smith_form(transformation=False).diagonal()) == (1, abs(10-t*t))

eligible = []
for n in range(1, 19):
    for g in libgap.AllSmallGroups(n):
        if g.IsAbelian() and not g.IsCyclic() and sum(
            int(x.Order()) == 2 for x in g.Elements()
        ) == 1:
            eligible.append(n)
assert eligible == [18]
for p in (2, 3, 5):
    group = libgap.AbelianGroup([p**2, p])
    assert group.AutomorphismGroup().Size() == p**3 * (p-1)**2

units = unit_group(65)
assert signature(units) == cyclic_product_signature([4, 12])
assert [int(x) for x in units if x**3 == 1] == [1, 16, 61]
assert {Zmod(65)(8)**i * Zmod(65)(12)**j for i, j in product(range(4), repeat=2)} == {
    x for x in units if x**4 == 1
}
assert Zmod(65)(2).multiplicative_order() == 12
assert [signature(units)[n] for n in (2, 4, 12)] == [3, 12, 24]
print("Abelian mixed sheet: exact arithmetic and finite group checks passed.")
