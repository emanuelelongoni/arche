"""Cross-check finite quotients of free products using the GAP group census."""

from itertools import product

from sage.all import libgap


def hom_counts(group):
    identity = group.One()
    involutions = [g for g in group.Elements() if g**2 == identity]
    cube_roots = [g for g in group.Elements() if g**3 == identity]
    return len(involutions) * len(cube_roots), sum(
        libgap.Group(x, y).Size() == group.Size()
        for x, y in product(involutions, cube_roots)
    )


for group, expected in [
    (libgap.SymmetricGroup(3), (12, 6)),
    (libgap.SymmetricGroup(4), (90, 24)),
    (libgap.AlternatingGroup(4), (36, 24)),
]:
    assert hom_counts(group) == expected

expected = [
    libgap.CyclicGroup(n) for n in (1, 2, 3, 6)
] + [
    libgap.SymmetricGroup(3), libgap.AlternatingGroup(4),
    libgap.DirectProduct(libgap.CyclicGroup(3), libgap.SymmetricGroup(3)),
    libgap.SymmetricGroup(4),
    libgap.DirectProduct(libgap.CyclicGroup(2), libgap.AlternatingGroup(4)),
]
expected_ids = {tuple(map(int, group.IdGroup())) for group in expected}
quotients = {
    tuple(map(int, group.IdGroup()))
    for n in range(1, 25)
    for group in libgap.AllSmallGroups(n)
    if hom_counts(group)[1]
}
assert quotients == expected_ids

nonabelian = [g for g in libgap.AllSmallGroups(24) if not g.IsAbelian()]
assert len(nonabelian) == 12
assert sum(bool(g.IsNormal(g.SylowSubgroup(3))) for g in nonabelian) == 9

for n in range(4, 17, 2):
    group = libgap.DihedralGroup(2*n)
    elements = list(group.Elements())
    x, y = next(
        (x, y) for x, y in product(elements, repeat=2)
        if x.Order() == y.Order() == 2 and (x*y).Order() == n
    )
    rotations = libgap.Group(x*y)
    index_two = [h for h in group.NormalSubgroups() if group.Index(h) == 2]
    assert len(index_two) == 3
    assert rotations.Intersection(libgap.Group(y, x*y*x)).Size() == n//2

print("Finite quotient census, generating-pair counts and dihedral subgroups verified.")
