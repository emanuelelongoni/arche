"""Exact affine identities and finite examples for the chain-conditions lesson."""
from itertools import product

from sage.all import GF, QQ, AlternatingGroup, Matrix, ZZ, Zmod, divisors, vector


def affine(exponent, shift):
    return Matrix(QQ, [[QQ(2)**exponent, shift], [0, 1]])


a = affine(1, 0)
b = affine(0, 1)
assert a**-1 * b * a == affine(0, QQ(1) / 2)
assert b * a * b**-1 * a**-1 == affine(0, -1)
assert (a * b)**3 == affine(3, 14)
for k in range(-5, 6):
    for shift in [QQ(-9) / 16, QQ(3) / 8, QQ(5)]:
        assert a**k * affine(0, shift) * a**-k == affine(0, QQ(2)**k * shift)


def divisor_chain(n):
    return 1 + max((divisor_chain(d) for d in divisors(n) if d < n), default=0)


assert (len(divisors(360)), divisor_chain(360)) == (24, 7)
assert (len(divisors(45)), divisor_chain(45)) == (6, 4)
residues = Zmod(45)
assert len({residues(c) / residues(2)**5 for c in range(45)}) == 45

for p in (2, 3, 5):
    for k in range(6):
        layer_a = {QQ(j) / p**k for j in range(p**k)}
        layer_b = {QQ(j) / p**(k + 1) for j in range(p**(k + 1))}
        assert {p * x - (p * x).floor() for x in layer_b} == layer_a
        assert sum(p**k * x in ZZ for x in layer_b) == p**k

# In the finite analogue, compute each cyclic submodule by closing a vector
# under the two generators of A_n. For even n the all-ones line is exceptional.
for n in (5, 6, 7, 8):
    group = AlternatingGroup(n)
    permutations = [tuple(g(i + 1) - 1 for i in range(n)) for g in group.gens()]
    for coordinates in product((0, 1), repeat=n):
        if not any(coordinates) or sum(coordinates) % 2:
            continue
        orbit = {coordinates}
        frontier = [coordinates]
        for point in frontier:
            for permutation in permutations:
                image = tuple(point[i] for i in permutation)
                if image not in orbit:
                    orbit.add(image)
                    frontier.append(image)
        dimension = Matrix(GF(2), [vector(GF(2), point) for point in orbit]).rank()
        assert dimension == (1 if all(coordinates) else n - 1)

print("Chain-condition examples passed")
