"""Finite replay of the missing orders and the explicit S_5 table."""
from collections import Counter
from math import factorial

from sage.all import SymmetricGroup, divisors
from sage.version import version

print(f"Sage {version}")
for n in range(1, 5):
    orders = {H.order() for H in SymmetricGroup(n).subgroups()}
    assert orders == set(divisors(factorial(n)))
    print(f"S_{n}: all divisors occur, {sorted(orders)}")

S = SymmetricGroup(5)
counts = Counter(H.order() for H in S.subgroups())
expected = {1: 1, 2: 25, 3: 10, 4: 35, 5: 6, 6: 30, 8: 15,
            10: 6, 12: 15, 20: 6, 24: 5, 60: 1, 120: 1}
assert counts == expected and sum(counts.values()) == 156
assert set(counts) == set(divisors(120)) - {15, 30, 40}
classes = S.conjugacy_classes_subgroups()
assert len(classes) == 19 and {H.order() for H in classes} == set(counts)
print(f"S_5: 156 subgroups in 19 classes, counts by order {expected}")

points = range(1, 6)
table = {1: {S.one()}}
for k in range(2, 7):
    g = S(tuple(range(1, k + 1))) if k < 6 else S([(1, 2, 3), (4, 5)])
    table[k] = {g**j for j in range(k)}
table[120] = set(S)
table[60] = {g for g in S if g.sign() == 1}
table[24] = {g for g in S if g(5) == 5}
table[12] = table[24] & table[60]
blocks = {frozenset((1, 3)), frozenset((2, 4))}
table[8] = {g for g in table[24]
            if {frozenset(g(i) for i in B) for B in blocks} == blocks}


def phi(a, b):
    return S([(a * i + b) % 5 or 5 for i in points])


maps = {(a, b): phi(a, b) for a in range(1, 5) for b in range(5)}
table[20] = set(maps.values())
table[10] = {phi(a, b) for a in (-1, 1) for b in range(5)}
assert table[10] < table[20]
for (a, b), f in maps.items():
    inv = pow(a, -1, 5)
    assert f**-1 == phi(inv, -inv * b)
    for (c, d), g in maps.items():
        # Evaluate composition pointwise, independently of product convention.
        assert S([f(g(i)) for i in points]) == maps[a*c % 5, (a*d+b) % 5]
assert phi(1, 1) == S((1, 2, 3, 4, 5))
assert phi(2, 0) == S((1, 2, 4, 3))
assert phi(-1, 0) == S([(1, 4), (2, 3)])
print("Affine maps: 400 compositions, 20 inverses and three cycle descriptions agree")

assert table.keys() == counts.keys()
for d, elements in sorted(table.items()):
    assert len(elements) == d and elements <= table[120]
    assert S.one() in elements and all(g**-1 in elements for g in elements)
    assert all(g*h in elements for g in elements for h in elements)
    assert set(S.subgroup(list(elements))) == elements
    print(f"S_5 table: subgroup of order {d}, index {S.order() // d}")

assert S.order() == 6 * len(table[20])
assert all(phi(1, 1)(i) != i for i in points)
assert phi(2, 0).sign() == -1
A = S.subgroup(list(table[60]))
assert all(H.order() != 20 for H in A.conjugacy_classes_subgroups())
print("F has index 6, no common fixed point and an odd element. A_5 has no subgroup of order 20")

for n in (5, 6, 7):
    reps = classes if n == 5 else SymmetricGroup(n).conjugacy_classes_subgroups()
    orders = {H.order() for H in reps}
    missing = {m: factorial(n) // m for m in divisors(factorial(n)) if 2 < m < n}
    assert orders.isdisjoint(missing.values())
    print(f"S_{n}: {len(reps)} classes exclude index/order pairs {missing}")
