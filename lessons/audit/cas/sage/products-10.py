"""Recompute finite dihedral, affine, and Euclidean examples with SageMath."""
from collections import Counter
from itertools import permutations, product

from sage.all import GF, QQ, ZZ, libgap, matrix, vector


def affine_group(q):
    field = GF(q)
    elements = list(field)
    return libgap.Group([
        libgap.PermList([1+elements.index(a*x+b) for x in elements])
        for a in elements if a != 0
        for b in elements
    ])


for q in [2, 3, 4, 5, 7, 8, 9]:
    group = affine_group(q)
    assert int(group.Size()) == q*(q-1)
    assert sorted(int(c.Size()) for c in group.ConjugacyClasses()) == [1, q-1] + [q]*(q-2)
    assert int(group.DerivedSubgroup().Size()) == (q if q > 2 else 1)
    if ZZ(q).is_prime():
        symmetric = libgap.SymmetricGroup(q)
        translation = libgap.PermList(list(range(2, q+1)) + [1])
        assert symmetric.Normalizer(libgap.Group(translation)) == group

for n in range(3, 19):
    group = libgap.DihedralGroup(2*n)
    divisors = ZZ(n).divisors()
    assert len(group.AllSubgroups()) == len(divisors) + sum(divisors)
    assert len(group.NormalSubgroups()) == len(divisors) + (1 if n % 2 else 3)
    orders = Counter(int(g.Order()) for g in group.Elements())
    assert orders[2] == n + int(n % 2 == 0)

for n in range(1, 9):
    symmetric = libgap.SymmetricGroup(n)
    assert sum(1 for normal in symmetric.NormalSubgroups()
               if int(normal.Size()) == n) == int(n <= 4)

for n in range(3, 13):
    ring = ZZ.quotient(ZZ(n))
    rotation = libgap.PermList([1+int(ring(x)+1) for x in range(n)])
    reflection = libgap.PermList([1+int(-ring(x)) for x in range(n)])
    dihedral = libgap.Group(rotation, reflection)
    point_stabiliser = dihedral.Stabilizer(1)
    regular = [k for k in dihedral.NormalSubgroups()
               if int(k.Size()) == n and int(k.Intersection(point_stabiliser).Size()) == 1]
    assert len(regular) == (1 if n % 2 else 2)


def distance_symmetries(points):
    distances = [[(x-y).dot_product(x-y) for y in points] for x in points]
    return [perm for perm in permutations(range(len(points)))
            if all(distances[i][j] == distances[perm[i]][perm[j]]
                   for i, j in product(range(len(points)), repeat=2))]


rectangle = [vector(QQ, [x, y]) for x, y in product([-3, 3], [-2, 2])]
rhombus = [vector(QQ, [x, y]) for x, y in [(3, 0), (-3, 0), (0, 2), (0, -2)]]
assert len(distance_symmetries(rectangle)) == len(distance_symmetries(rhombus)) == 4

rotation = matrix(QQ, [[QQ(3)/5, -QQ(4)/5], [QQ(4)/5, QQ(3)/5]])
centre1 = vector(QQ, [2, 1])
centre2 = vector(QQ, [3, 1])
assert centre1 - rotation*centre1 + rotation*(centre2 - rotation.inverse()*centre2) != 0
print("Dihedral subgroups, affine classes, normal complements, and isometries passed.")
