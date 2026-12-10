"""Enumerate maximal normal chains and compute their action kernels in Sage/GAP."""
from collections import Counter

from sage.all import GF, Matrix, libgap, vector


def chief_chains(group):
    normals = list(libgap.NormalSubgroups(group))

    def extend(top):
        lower = [sub for sub in normals if sub != top and libgap.IsSubgroup(top, sub)]
        if not lower:
            yield [top]
        for sub in lower:
            if not any(sub != mid and libgap.IsSubgroup(mid, sub) for mid in lower):
                for tail in extend(sub):
                    yield [top, *tail]

    return list(extend(group))


def factor_data(group, chain):
    data = []
    for top, bottom in zip(chain, chain[1:]):
        quotient = libgap.NaturalHomomorphismByNormalSubgroup(group, bottom)
        factor = libgap.Image(quotient, top)
        centralizer = libgap.Centralizer(libgap.Image(quotient), factor)
        kernel = libgap.PreImage(quotient, centralizer)
        data.append((int(factor.Size()), int(kernel.Size())))
    return tuple(data)


cyclic = libgap.CyclicGroup
dihedral = libgap.DihedralGroup
product = libgap.DirectProduct
alternating = libgap.AlternatingGroup
symmetric = libgap.SymmetricGroup
groups = [
    (cyclic(12), 3),
    (dihedral(8), 3),
    (libgap.QuaternionGroup(8), 3),
    (alternating(4), 1),
    (symmetric(4), 1),
    (dihedral(12), 4),
    (symmetric(5), 1),
    (product(alternating(5), cyclic(2)), 2),
    (product(dihedral(8), cyclic(2)), 27),
    (product(symmetric(3), cyclic(3)), 3),
]
for group, expected_count in groups:
    chains = chief_chains(group)
    assert len(chains) == expected_count
    data = [factor_data(group, chain) for chain in chains]
    assert all(Counter(factors) == Counter(data[0]) for factors in data)

d6 = dihedral(12)
assert {factor_data(d6, chain) for chain in chief_chains(d6)} == {
    ((2, 12), (3, 6), (2, 12)),
    ((2, 12), (2, 12), (3, 6)),
}
s4 = symmetric(4)
assert factor_data(s4, chief_chains(s4)[0]) == ((2, 24), (3, 12), (4, 4))
assert all(not libgap.IsCyclic(h) for h in libgap.CompositionSeries(s4) if h.Size() == 4)

field = GF(2)
transform = Matrix(field, [[0, 0, 1], [1, 0, 1], [0, 1, 0]])
basis_vector = vector(field, [1, 0, 0])
assert len({tuple(transform**k * basis_vector) for k in range(7)}) == 7
assert transform**7 == Matrix.identity(field, 3)

field = GF(5)
two, three = field(2), field(3)
assert two.multiplicative_order() == three.multiplicative_order() == 4
assert not any(scalar * two == three * scalar for scalar in field if scalar)
print("Chief-series checks passed")
