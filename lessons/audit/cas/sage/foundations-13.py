"""Recompute concrete claims in foundations lesson 13 with sage -python."""
from itertools import product

from sage.all import (
    AlternatingGroup, DihedralGroup, QQ, SymmetricGroup, ZZ, Zmod,
    gcd, lcm, libgap, matrix,
)


def orders(group):
    return {int(g.order()) for g in group}


def cyclic_powers(x):
    return {k*x for k in range(x.additive_order())}


for a, b, order, intersection in (
    (4, 3, 12, 1), (6, 4, 6, 1), (6, 3, 4, 2), (2, 4, 2, 3),
    (2, 8, 6, 3), (1, 2, 4, 6), (2, 2, 3, 6), (2, 10, 1, 6),
    (3, 3, 2, 4), (1, 5, 2, 12)
):
    x, y = map(Zmod(12), (a, b))
    assert (x+y).additive_order() == order
    assert len(cyclic_powers(x) & cyclic_powers(y)) == intersection

for modulus, residues, expected in (
    (13, [5, 3, 2, 12, 8, 4, 10], [4, 3, 12, 2, 4, 6, 6]),
    (31, [3, 30, 25, 16, 5, 2, 21, 6, 29, 19, 24],
     [30, 2, 3, 5, 3, 5, 30, 6, 10, 15, 30]),
    (41, [3, 10, 30], [8, 5, 40]),
):
    assert [Zmod(modulus)(r).multiplicative_order() for r in residues] == expected

for n, primary_orders, powers in (
    (12, [4, 3], [9, 4]), (30, [2, 3, 5], [15, 10, 6]),
    (360, [8, 9, 5], [225, 280, 216])
):
    ring = Zmod(n)
    assert sum(map(ring, powers)) == ring.one()
    assert [ring(e).additive_order() for e in powers] == primary_orders

for group, expected in (
    (SymmetricGroup(3), {1, 2, 3}), (DihedralGroup(4), {1, 2, 4}),
    (AlternatingGroup(4), {1, 2, 3}), (SymmetricGroup(4), {1, 2, 3, 4}),
    (AlternatingGroup(5), {1, 2, 3, 5}), (SymmetricGroup(5), {1, 2, 3, 4, 5, 6}),
):
    assert orders(group) == expected
assert {int(x.Order()) for x in libgap.QuaternionGroup(8).Elements()} == {1, 2, 4}

# GAP/Sage permutation multiplication applies the left factor first.
S = SymmetricGroup(6)
a, b = S("(1,2)"), S("(1,2,3)")
assert b*a == S("(2,3)") and a*b == S("(1,3)")
g, x, y = S("(1,2)(4,5,6)"), S("(1,3)"), S("(1,2,3)(4,5,6)")
assert y*x == g and x*y != g and [g.order(), x.order(), y.order()] == [6, 2, 3]


def glide(k, ell):
    return matrix(ZZ, [[1, 0, k], [0, (-1)**k, ell], [0, 0, 1]])


alpha, beta = glide(1, 0), glide(1, 1)
assert alpha**2 == beta**2 == glide(2, 0)
assert alpha * beta.inverse() == glide(0, -1)
for k, ell in product(range(-6, 7), repeat=2):
    f = glide(k, ell)
    assert (f**2 == glide(2, 0)) == (k == 1)
    assert (f**2 == glide(0, 2)) == (k == 0 and ell == 1)

for n in range(3, 17):
    elements = list(DihedralGroup(n))
    coprime_pairs_commute = all(a*b == b*a for a, b in product(elements, repeat=2)
                               if gcd(a.order(), b.order()) == 1)
    assert coprime_pairs_commute == ZZ(n).is_power_of(2)

for n in range(1, 41):
    for x, y in product(Zmod(n), repeat=2):
        m, j = x.additive_order(), y.additive_order()
        k = (x+y).additive_order()
        bound = lcm(m, j)
        intersection = len(cyclic_powers(x) & cyclic_powers(y))
        assert bound % k == 0 and k % (bound // intersection) == 0
        assert all(m.valuation(p) == j.valuation(p) for p in (bound // k).prime_divisors())

assert QQ("3/8").denominator() == 8
print("Foundations lesson 13: exact arithmetic and finite group checks passed.")
