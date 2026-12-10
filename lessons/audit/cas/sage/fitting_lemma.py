"""Verify Fitting decompositions by exact arithmetic and GAP homomorphisms."""
from itertools import product

from sage.all import GF, QQ, Matrix, Zmod, libgap, vector


def stabilize(initial, step):
    current = initial
    for exponent in range(100):
        following = step(current)
        if following == current:
            return exponent, current
        current = following
    raise AssertionError("Expected the sequence to stabilize")


matrix = Matrix(QQ, [[-1, -2, -1], [2, 2, 2], [1, 2, 1]])
v, u, w = [vector(QQ, entries) for entries in [(-1, 1, 1), (1, 0, -1), (1, -1, 0)]]
assert matrix * v == 2 * v
assert matrix * u == 0 * u
assert matrix * w == u
assert [(matrix**k).rank() for k in range(4)] == [3, 2, 1, 1]
assert (matrix**2).right_kernel() == (matrix**3).right_kernel()

tables = {(12, 3): (1, 4), (60, 6): (2, 5), (72, 2): (3, 9),
          (36, 6): (2, 1), (35, 6): (0, 35)}
for (order, power), (exponent, image_size) in tables.items():
    residue_ring = Zmod(order)
    n, image = stabilize(set(residue_ring), lambda previous: {power * x for x in previous})
    assert (n, len(image)) == (exponent, image_size)

for group, expected in [(libgap.CyclicGroup(2), (2, 2)), (libgap.SymmetricGroup(3), (10, 2)),
                        (libgap.DihedralGroup(8), (36, 8)), (libgap.QuaternionGroup(8), (28, 8)),
                        (libgap.AlternatingGroup(4), (33, 2))]:
    generators = list(group.GeneratorsOfGroup())
    elements = list(group.AsList())
    endomorphism_count = normal_count = 0
    for images in product(elements, repeat=len(generators)):
        morphism = libgap.GroupHomomorphismByImages(group, group, generators, list(images))
        if morphism == libgap.fail:
            continue
        endomorphism_count += 1
        images_by_element = [libgap.Image(morphism, x) for x in elements]
        image = libgap.Image(morphism)
        centralizer = libgap.Centralizer(group, image)
        normal = all(x**-1 * y in centralizer
                     for x, y in zip(elements, images_by_element))
        if normal:
            normal_count += 1
        chain = image
        while libgap.Image(morphism, chain) != chain:
            chain = libgap.Image(morphism, chain)
        assert not normal or libgap.IsNormal(group, chain)
    assert (endomorphism_count, normal_count) == expected

matrices = [Matrix(GF(2), 2, 2, entries) for entries in product((0, 1), repeat=4)]
nilpotents = [m for m in matrices if not m**2]
nonzero_nilpotents = [m for m in nilpotents if m]
assert len(nilpotents) == 4
assert sum(m.is_invertible() for m in matrices) == 6
assert all((f + g).is_invertible() for f, g in product(nonzero_nilpotents, repeat=2) if f != g)
print("Fitting checks passed")
