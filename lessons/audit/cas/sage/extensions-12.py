"""Recompute cocycle, character and Sylow examples with sage -python."""
from itertools import product

from sage.all import GF, Integers, libgap, matrix

a = Integers(12)
assert {x for x in a if int(x) % 4 == 1 and 4*x == 0} == {a(9)}
assert sum(a(i+j-(i+j)%4) != 0 for i, j in product(range(4), repeat=2)) == 6

elements = list(product(range(4), repeat=2))
for action, carry, exponent in [(1, 0, 4), (1, 1, 16), (1, 2, 8), (1, 3, 16),
                                 (-1, 0, 4), (-1, 2, 8)]:
    def multiply(left, right):
        i, j = left
        k, ell = right
        return (i + action**j*k + carry*((j+ell)//4)) % 4, (j+ell) % 4

    def order(element):
        power = element
        for n in range(1, 17):
            if power == (0, 0):
                return n
            power = multiply(power, element)
        raise AssertionError("all element orders must divide 16")

    assert all(multiply(multiply(x, y), z) == multiply(x, multiply(y, z))
               for x, y, z in product(elements, repeat=3))
    assert max(map(order, elements)) == exponent
    if action == -1:
        assert {order((i, 1)) for i in range(4)} == {4 if carry == 0 else 8}

group = libgap.SymmetricGroup(3)
identity = group.One()
nonidentity = [g for g in group.Elements() if g != identity]
elements = [identity] + nonidentity
pairs = list(product(nonidentity, repeat=2))
field = GF(2)
cocycle_rows = []
for x, y, z in product(elements, repeat=3):
    terms = [(x, y), (x*y, z), (x, y*z), (y, z)]
    cocycle_rows.append([terms.count(pair) for pair in pairs])
coboundary_rows = [
    [int(x == z) + int(y == z) - int(x*y == z) for x, y in pairs]
    for z in nonidentity
]
cocycles = matrix(field, cocycle_rows)
coboundaries = matrix(field, coboundary_rows)
assert (cocycles * coboundaries.transpose()).is_zero()
assert len(pairs) - cocycles.rank() - coboundaries.rank() == 1

for size, index, degrees, classes in [
    (20, 3, [1, 1, 1, 1, 4], [1, 4, 5, 5, 5]),
    (21, 1, [1, 1, 1, 3, 3], [1, 3, 3, 7, 7]),
]:
    table = libgap.SmallGroup(size, index).CharacterTable()
    assert sorted(int(c.DegreeOfCharacter()) for c in table.Irr()) == degrees
    assert sorted(map(int, table.SizesConjugacyClasses())) == classes

for size, prime in [(132, 11), (210, 7)]:
    for group in libgap.AllSmallGroups(size):
        assert group.IsNormal(group.SylowSubgroup(prime))

for p, q in [(2, 3), (3, 2), (2, 5), (3, 5), (5, 3), (5, 7)]:
    for group in libgap.AllSmallGroups(p*p*q):
        smaller = group.SylowSubgroup(min(p, q))
        larger = group.SylowSubgroup(max(p, q))
        exception = group.IdGroup() == libgap.AlternatingGroup(4).IdGroup()
        assert (group.Normalizer(smaller) != group.Centralizer(smaller)) == exception
        assert group.IsNormal(larger) != exception
print("Cocycle, character and Sylow checks passed.")
