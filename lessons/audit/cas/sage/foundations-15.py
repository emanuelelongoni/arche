"""Cross-check finite computations from the foundations mixed sheet."""

from collections import Counter
from itertools import permutations
from math import factorial

from sage.all import ZZ, GF, Integers, libgap, prod


for n in range(1, 401):
    ring = Integers(n)
    units = [a for a in ring if a.is_unit()]
    factors = ZZ(n).factor()
    odd_factors = [p for p, _ in factors if p != 2]
    single_involution = n in (1, 2, 4) or (
        len(odd_factors) == 1 and n % 4 != 0
    )
    assert prod(units) == ring(-1 if single_involution else 1)
    if n > 1:
        expected = -1 if ZZ(n).is_prime() else (2 if n == 4 else 0)
        assert ring(factorial(n - 1)) == ring(expected)

field = GF(31)
expected_roots = {
    (6, 1): [1, 5, 6, 25, 26, 30],
    (6, 2): [2, 10, 12, 19, 21, 29],
    (7, 5): [5],
    (6, 3): [],
}
for (power, residue), expected in expected_roots.items():
    assert sorted(int(x) for x in field if x**power == residue) == expected
assert sum(x**10 == 25 for x in field) == 10

for identifier, expected in [
    ((6, 1), [240, 240, 240]),
    ((8, 3), [18816, 21504]),
    ((8, 4), [18816, 21504]),
]:
    group = libgap.SmallGroup(*identifier)
    group = libgap.Image(group.IsomorphismPermGroup())
    counts = Counter(prod(order) for order in permutations(group.Elements()))
    assert sorted(counts.values()) == expected

assert all(g.IsCyclic() for g in libgap.AllSmallGroups(15))
assert Counter(int(g.Order()) for g in libgap.SymmetricGroup(4).Elements()) == {
    1: 1, 2: 9, 3: 8, 4: 6
}

print("Wilson products, power congruences, reachable products and group orders verified.")
