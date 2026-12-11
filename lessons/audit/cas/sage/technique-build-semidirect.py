"""Recompute concrete claims in the semidirect-product technique lesson."""
from collections import Counter
from itertools import product

from sage.all import GF, GL, Zmod, libgap, matrix, vector


def semidirect_affine_model(modulus, actor_order, multiplier):
    # The second block records the actor even when its action has a kernel.
    elements = []
    for translation, exponent in product(range(modulus), range(actor_order)):
        images = [1 + (pow(multiplier, exponent, modulus)*x + translation) % modulus
                  for x in range(modulus)]
        images.extend(1 + modulus + (x+exponent) % actor_order for x in range(actor_order))
        elements.append(libgap.PermList(images))
    return libgap.Group(elements)


for p, q, t in [
    (2, 3, 2), (2, 5, 4), (3, 7, 2), (3, 13, 3), (3, 19, 7),
    (3, 31, 5), (3, 37, 10), (3, 43, 6), (5, 11, 3), (7, 29, 7),
]:
    assert Zmod(q)(t).multiplicative_order() == p

groups = {t: semidirect_affine_model(5, 4, t) for t in (1, 2, 3, 4)}
assert groups[1].IsCyclic()
assert Counter(int(g.Order()) for g in groups[2].Elements()) == {1: 1, 2: 5, 4: 10, 5: 4}
assert groups[2].Centre().Size() == 1
assert libgap.IsomorphismGroups(groups[2], groups[3]) != libgap.fail
assert sum(g.Order() == 2 for g in groups[4].Elements()) == 1
assert sum(g.Order() == 2 for g in semidirect_affine_model(7, 4, -1).Elements()) == 1
assert libgap.IsomorphismGroups(
    semidirect_affine_model(9, 3, 4), semidirect_affine_model(9, 3, 7)
) != libgap.fail

for p in (2, 3, 5, 7):
    N = GF(p)
    shear = matrix(N, [[1, 1], [0, 1]])
    assert GL(2, N)(shear).order() == p
    if p > 2:
        assert all(sum((shear**(k*j) for j in range(p))).is_zero() for k in range(p))
    group = semidirect_affine_model(p*p, p, 1+p)
    assert group.Size() == p**3 and not group.IsAbelian()
    assert max(g.Order() for g in group.Elements()) == p*p

assert GL(2, GF(5))(matrix(GF(5), [[0, -1], [1, -1]])).order() == 3
C = matrix(GF(2), [[0, 0, 1], [1, 0, 1], [0, 1, 0]])
e = vector(GF(2), [1, 0, 0])
assert len({tuple(C**k * e) for k in range(7)}) == 7 and C**7 * e == e

expected = [6, 8, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 39, 55]
sample_orders = list(range(1, 31)) + list(range(31, 56, 2))
assert [n for n in sample_orders if any(not g.IsAbelian()
        for g in libgap.AllSmallGroups(n))] == expected
assert all(g.IsAbelian() for g in libgap.AllSmallGroups(1225))

print("Semidirect products: finite constructions and group censuses passed.")
