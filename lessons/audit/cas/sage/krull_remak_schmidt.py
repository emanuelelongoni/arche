"""Enumerate finite Remak decompositions in GAP and compare stabilizer counts."""
from functools import lru_cache
from itertools import combinations

from sage.all import GF, GL, factorial, libgap


def remak_decompositions(group):
    normals = [sub for sub in libgap.NormalSubgroups(group) if sub.Size() > 1]
    sizes = [int(sub.Size()) for sub in normals]
    whole = normals.index(group)

    @lru_cache(maxsize=None)
    def split(index):
        top = normals[index]
        order = sizes[index]
        proper = [i for i, size in enumerate(sizes)
                  if size < order and order % size == 0 and libgap.IsSubgroup(top, normals[i])]
        pieces = set()
        for i, j in combinations(proper, 2):
            if sizes[i] * sizes[j] != order or libgap.Intersection(normals[i], normals[j]).Size() != 1:
                continue
            for left in split(i):
                for right in split(j):
                    pieces.add(left | right)
        return pieces or {frozenset({index})}

    return [tuple(normals[i] for i in decomposition) for decomposition in split(whole)]


def check_decompositions(group, expected, orders):
    decompositions = remak_decompositions(group)
    assert len(decompositions) == expected
    assert {tuple(sorted(int(factor.Size()) for factor in d)) for d in decompositions} == {orders}


cyclic = libgap.CyclicGroup
abelian = libgap.AbelianGroup
direct_product = libgap.DirectProduct
s3 = libgap.SymmetricGroup(3)
a5 = libgap.AlternatingGroup(5)
check_decompositions(direct_product(a5, a5), 1, (60, 60))
check_decompositions(direct_product(libgap.DihedralGroup(8), cyclic(2)), 8, (2, 8))
check_decompositions(abelian([4, 4]), 12, (4, 4))
for a, b in [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (0, 3)]:
    group = direct_product(*([s3] * a + [cyclic(2)] * b)) if a + b > 1 else s3
    gamma = int(GL(b, GF(2)).order()) if b else 1
    expected_aut_count = 2**(a * b) * gamma
    aut_group = libgap.AutomorphismGroup(group)
    generators = list(group.GeneratorsOfGroup())
    center = libgap.Centre(group)
    count = sum(all(g**-1 * libgap.Image(auto, g) in center for g in generators)
                for auto in aut_group.AsList())
    assert count == expected_aut_count
    check_decompositions(group, expected_aut_count // int(factorial(b)), (2,) * b + (6,) * a)
print("Remak decomposition checks passed")
