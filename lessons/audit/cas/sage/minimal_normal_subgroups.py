"""Check socles, normal subgroups, and least irreducible orders in SageMath."""

from sage.all import (
    AlternatingGroup, CyclicPermutationGroup, DihedralGroup, GF, GL,
    QuaternionGroup, SymmetricGroup, VectorSpace, libgap, matrix,
)

a5 = libgap(AlternatingGroup(5))
square = libgap.DirectProduct(a5, a5)
swap = libgap.WreathProduct(a5, SymmetricGroup(2))
for group, normal_orders, minimal_orders, socle_order in [
    (CyclicPermutationGroup(12), [1, 2, 3, 4, 6, 12], [2, 3], 6),
    (DihedralGroup(4), [1, 2, 4, 4, 4, 8], [2], 2),
    (DihedralGroup(6), [1, 2, 3, 6, 6, 6, 12], [2, 3], 6),
    (QuaternionGroup(), [1, 2, 4, 4, 4, 8], [2], 2),
    (AlternatingGroup(4), [1, 4, 12], [4], 4),
    (SymmetricGroup(4), [1, 4, 12, 24], [4], 4),
    (SymmetricGroup(5), [1, 60, 120], [60], 60),
    (libgap.DirectProduct(a5, CyclicPermutationGroup(2)), [1, 2, 60, 120], [2, 60], 120),
    (square, [1, 60, 60, 3600], [60, 60], 3600),
    (swap, [1, 3600, 7200], [3600], 3600),
]:
    normals = list(libgap.NormalSubgroups(group))
    assert sorted(int(g.Size()) for g in normals) == normal_orders
    minima = [
        g for g in normals if g.Size() > 1 and not any(
            1 < h.Size() < g.Size() and libgap.IsSubgroup(g, h) for h in normals
        )
    ]
    assert sorted(int(g.Size()) for g in minima) == minimal_orders
    assert libgap.Socle(group).Size() == socle_order
assert libgap.AutomorphismGroup(square).Size() == 28800


def irreducible(group, space):
    generators = [matrix(space.base_ring(), entries) for entries in group.GeneratorsOfGroup().sage()]
    for degree in range(1, space.dimension()):
        for subspace in space.subspaces(degree):
            if all(g * v in subspace for g in generators for v in subspace.basis()):
                return False
    return True


for dimension, prime, least in [(2, 2, 3), (2, 3, 4), (3, 2, 7)]:
    field = GF(prime)
    space = VectorSpace(field, dimension)
    classes = libgap.ConjugacyClassesSubgroups(GL(dimension, field))
    representatives = [c.Representative() for c in classes]
    assert min(int(group.Size()) for group in representatives if irreducible(group, space)) == least

print("Socles, automorphism order, and minimum irreducible group orders agree.")
