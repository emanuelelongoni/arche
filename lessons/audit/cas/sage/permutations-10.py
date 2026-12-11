"""Recompute concrete claims in the A5 simplicity lesson with sage -python."""
from collections import Counter
from itertools import combinations, product

from sage.all import libgap


def class_sizes(group):
    return sorted(int(c.Size()) for c in group.ConjugacyClasses())


def class_unions(sizes, order):
    return sorted(1 + sum(sizes[i] for i, bit in enumerate(bits) if bit)
                  for bits in product(range(2), repeat=len(sizes))
                  if order % (1 + sum(sizes[i] for i, bit in enumerate(bits) if bit)) == 0)


for group, expected, unions in (
    (libgap.AlternatingGroup(4), [1, 3, 4, 4], [1, 4, 12]),
    (libgap.AlternatingGroup(5), [1, 12, 12, 15, 20], [1, 60]),
    (libgap.SymmetricGroup(5), [1, 10, 15, 20, 20, 24, 30], [1, 40, 60, 60, 120]),
    (libgap.AlternatingGroup(6), [1, 40, 40, 45, 72, 72, 90], [1, 360]),
    (libgap.AlternatingGroup(7), [1, 70, 105, 210, 280, 360, 360, 504, 630], [1, 2520]),
):
    assert class_sizes(group) == expected
    assert class_unions(expected[1:], int(group.Size())) == unions

expected = {
    2: [25, 30, 34, 35, 39, 40, 44, 45, 50, 54],
    3: [45, 49, 50, 54, 55, 59, 60, 64, 65, 69, 70, 74],
}
for k in (2, 3):
    assert sorted({sum(s) for s in combinations([10, 15, 20, 20, 30, 24], k)}) == expected[k]

A5 = libgap.AlternatingGroup(5)
assert Counter(int(h.Size()) for h in A5.AllSubgroups()) == {
    1: 1, 2: 15, 3: 10, 4: 5, 5: 6, 6: 10, 10: 6, 12: 5, 60: 1,
}
assert sorted(int(h.Size()) for h in A5.NormalSubgroups()) == [1, 60]
assert sorted(int(h.Size()) for h in libgap.SymmetricGroup(5).NormalSubgroups()) == [
    1, 60, 120
]

# GAP applies the left factor first; reverse the product from the lesson.
def cycle(*cycles):
    degree = max(max(c) for c in cycles)
    images = list(range(1, degree+1))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            images[i-1] = j
    return libgap.PermList(images)


def commutator(a, b):
    return b**-1 * a**-1 * b * a


assert commutator(cycle((1, 2, 3)), cycle((3, 4, 5))) == cycle((1, 4, 3))
assert commutator(cycle((1, 2, 3)), cycle((1, 2, 4))) == cycle((1, 2), (3, 4))
assert commutator(cycle((1, 2), (3, 4)), cycle((1, 3, 5))) == cycle((1, 2, 4, 5, 3))
assert commutator(cycle((1, 2, 3)), cycle((1, 2, 3, 4), (5, 6))) == cycle((1, 2, 4))
assert commutator(cycle((1, 2, 4)), cycle((1, 2, 3), (4, 5, 6))) == cycle((1, 2, 5, 3, 4))
elements = A5.Elements()
assert {commutator(a, b) for a, b in product(elements, repeat=2)} == set(elements)

for labels, order in [([(1, 2, 3)], 6), ([(1, 2, 3, 4, 5)], 10)]:
    group = libgap.Group([cycle(*labels)])
    assert A5.Normalizer(group).Size() == order
P = libgap.Group([cycle((1, 2, 3, 4, 5))])
assert {g for g in A5.Normalizer(P).Elements() if g.Order() == 2} == {
    cycle(*labels) for labels in (
        ((2, 5), (3, 4)), ((1, 3), (4, 5)), ((1, 5), (2, 4)),
        ((1, 2), (3, 5)), ((1, 4), (2, 3)),
    )
}
print("A5 simplicity: class arithmetic, subgroups and permutation checks passed.")
