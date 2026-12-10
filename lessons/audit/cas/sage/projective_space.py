"""Check projective incidence and the Fano collineation group with SageMath."""

from collections import Counter

from sage.all import GF, GL, QQ, SymmetricGroup, VectorSpace, identity_matrix, libgap, matrix


def points(field, dimension):
    return [
        tuple(v) for v in VectorSpace(field, dimension)
        if v and next(c for c in v if c) == 1
    ]


for q, n in [(2, 2), (2, 3), (3, 3), (4, 3), (2, 4), (3, 4)]:
    representatives = points(GF(q), n)
    incidence = matrix(QQ, [
        [int(sum(a * b for a, b in zip(point, form)) == 0) for form in representatives]
        for point in representatives
    ])
    count = len(representatives)
    assert count == (q**n - 1) // (q - 1)
    assert incidence * incidence.transpose() == (
        q**(n - 2) * identity_matrix(QQ, count)
        + matrix(QQ, count, count, [(q**(n - 2) - 1) // (q - 1)] * count**2)
    )

group = GL(3, GF(2))
vectors = [v for v in VectorSpace(GF(2), 3) if v]
symmetric = SymmetricGroup(7)
profile = Counter()
for g in group:
    permutation = symmetric([vectors.index(g.matrix() * v) + 1 for v in vectors])
    profile[int(g.order()), tuple(permutation.cycle_type())] += 1
    assert sum(g.matrix() * v == v for v in vectors) == sum(
        g.matrix().inverse().transpose() * v == v for v in vectors
    )
assert profile == {
    (1, (1, 1, 1, 1, 1, 1, 1)): 1,
    (2, (2, 2, 1, 1, 1)): 21,
    (3, (3, 3, 1)): 56,
    (4, (4, 2, 1)): 42,
    (7, (7,)): 48,
}
classes = libgap.ConjugacyClassesSubgroups(group)
assert sorted(int(c.Size()) for c in classes if c.Representative().Size() == 24) == [7, 7]
print("Projective incidence, Fano cycle types, and order-24 subgroup classes agree.")
