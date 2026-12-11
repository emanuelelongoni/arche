"""Cross-check characteristic series, finite extension types and matrix groups."""
from collections import Counter
from functools import lru_cache

from sage.all import libgap


def subgroup_chain_data(lattice, group):
    lattice = list(lattice)

    @lru_cache(maxsize=None)
    def visit(top_index):
        top = lattice[top_index]
        lower = [i for i, sub in enumerate(lattice)
                 if sub.Size() < top.Size() and libgap.IsSubgroup(top, sub)]
        if not lower:
            return 0, 1
        covers = [i for i in lower if not any(
            lattice[i].Size() < lattice[j].Size() and libgap.IsSubgroup(lattice[j], lattice[i])
            for j in lower
        )]
        data = [visit(i) for i in covers]
        assert len({length for length, _ in data}) == 1
        return 1 + data[0][0], sum(count for _, count in data)

    return visit(lattice.index(group))


def characteristic_subgroups(group):
    automorphisms = libgap.AutomorphismGroup(group).GeneratorsOfGroup()
    return [sub for sub in libgap.NormalSubgroups(group)
            if all(libgap.Image(automorphism, sub) == sub for automorphism in automorphisms)]


gl = libgap.GL(2, 3)
sl = libgap.SL(2, 3)
assert sorted(int(sub.Size()) for sub in libgap.NormalSubgroups(gl)) == [1, 2, 8, 24, 48]
assert subgroup_chain_data(libgap.NormalSubgroups(gl), gl) == (4, 1)
assert subgroup_chain_data(characteristic_subgroups(gl), gl) == (4, 1)
assert Counter((int(cl.Size()), int(cl.Representative().Order()),
                int(cl.Representative().DeterminantMat() == libgap.One(libgap.GF(3))))
               for cl in libgap.ConjugacyClasses(gl)) == {
                   (1, 1, 1): 1, (1, 2, 1): 1, (12, 2, 0): 1,
                   (8, 3, 1): 1, (8, 6, 1): 1, (6, 4, 1): 1, (6, 8, 0): 2,
               }
assert [int(sub.Size()) for sub in libgap.CompositionSeries(gl)] == [48, 24, 8, 4, 2, 1]
assert [int(sub.Size()) for sub in libgap.CompositionSeries(sl)] == [24, 8, 4, 2, 1]

a5 = libgap.AlternatingGroup(5)
product = libgap.DirectProduct(libgap.AbelianGroup([2, 2, 3]), a5)
assert len(libgap.NormalSubgroups(product)) == 20
assert subgroup_chain_data(libgap.NormalSubgroups(product), product) == (4, 36)
assert subgroup_chain_data(characteristic_subgroups(product), product) == (3, 6)

for prime, a, b in [(2, 1, 1), (2, 2, 1), (2, 2, 2), (2, 3, 2), (2, 4, 1),
                    (2, 4, 3), (3, 2, 1), (3, 2, 2), (5, 2, 1)]:
    group = libgap.AbelianGroup([prime**a, prime**b])
    length, _ = subgroup_chain_data(characteristic_subgroups(group), group)
    assert length == (a + b if a != b else a)

classified = set()
for group in libgap.AllSmallGroups(120):
    chain = libgap.CompositionSeries(group)
    sizes = [int(sub.Size()) for sub in chain]
    if len(sizes) == 3 and sizes[1] in (2, 60):
        classified.add(tuple(int(value) for value in group.IdGroup()))
assert classified == {
    tuple(int(value) for value in group.IdGroup())
    for group in [libgap.SymmetricGroup(5), libgap.DirectProduct(a5, libgap.CyclicGroup(2)),
                  libgap.SL(2, 5)]
}
print("Series mixed-sheet checks passed")
