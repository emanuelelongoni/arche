"""Verify matrix identities, congruence counts and rotation reductions."""

from itertools import product

from sage.all import GF, QQ, ZZ, Integers, QuadraticField, identity_matrix, matrix


def shear_pair(ring, parameter):
    return matrix(ring, [[1, parameter], [0, 1]]), matrix(ring, [[1, 0], [parameter, 1]])


identity = identity_matrix(ZZ, 2)
s = matrix(ZZ, [[0, -1], [1, 0]])
t, ell = shear_pair(ZZ, 1)
u = s*t
assert s**2 == u**3 == -identity
assert s**-1 * u**2 == ell
assert t**2 * ell * t == matrix(ZZ, [[3, 5], [1, 2]])
assert t**2 * s * t**-2 == matrix(ZZ, [[2, -5], [1, -2]])

ring = Integers(4)
matrices = [
    matrix(ring, 2, 2, [p, q, r, s])
    for p, q, r, s in product(ring, repeat=4)
    if p*s - q*r == 1
]
assert len(matrices) == 48
congruence = [m for m in matrices if m.change_ring(GF(2)).is_one()]
assert len(congruence) == 8
sanov = [m for m in congruence if m[0, 0] == m[1, 1] == 1]
a, b = shear_pair(ring, 2)
assert len(sanov) == 4 and all(m in sanov for m in (a, b, a*b))

for k in range(1, 10):
    a, b = shear_pair(QQ, QQ(1)/k)
    for multiplier, order in [(1, 6), (2, 4), (3, 3)]:
        element = a**k * b**(-multiplier*k)
        assert element**order == identity
        assert all(element**power != identity for power in range(1, order))

for modulus in (3, 5):
    field = GF(modulus)
    letters = {}
    for sign in (-1, 1):
        if modulus == 3:
            pair = ([[1, -4*sign, 0], [2*sign, 1, 0], [0, 0, 3]],
                    [[3, 0, 0], [0, 1, -2*sign], [0, 4*sign, 1]])
        else:
            pair = ([[3, -4*sign, 0], [4*sign, 3, 0], [0, 0, 5]],
                    [[5, 0, 0], [0, 3, -4*sign], [0, 4*sign, 3]])
        for i, entries in enumerate(pair, start=1):
            letters[sign*i] = matrix(field, entries)
    assert all(m.rank() == 1 for m in letters.values())
    for i, j in product(letters, repeat=2):
        assert (letters[i] * letters[j]).is_zero() == (i == -j)

field = QuadraticField(2)
root = field.gen()
a, b = shear_pair(field, 3 - 2*root)
a_other, b_other = shear_pair(field, 3 + 2*root)
conjugation = field.hom([-root], field)
assert a.apply_map(conjugation) == a_other
assert b.apply_map(conjugation) == b_other

print("Congruence indices, shear relations and rotation reductions verified.")
