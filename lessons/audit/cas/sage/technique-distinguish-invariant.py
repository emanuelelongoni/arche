"""Recompute concrete claims in the technique lesson on group invariants."""
from collections import Counter
from itertools import product

from sage.all import QQ, ZZ, CyclotomicField, Zmod, libgap, matrix


def involutions(group):
    return sum(x.Order() == 2 for x in group.Elements())


def diagonal(relations):
    M = matrix(ZZ, relations)
    return list(M.smith_form(transformation=False).diagonal())


for n, expected in {
    15: [1, 4, 11, 14], 16: [1, 7, 9, 15], 20: [1, 9, 11, 19],
    24: [1, 5, 7, 11, 13, 17, 19, 23], 30: [1, 11, 19, 29],
}.items():
    assert [int(x) for x in Zmod(n) if x*x == 1] == expected

K = CyclotomicField(6)
z = K.gen()
a = matrix(K, [[z, 0], [0, z**-1]])
x = matrix(K, [[0, 1], [-1, 0]])
identity = a**0
M = [a**k * x**j for k, j in product(range(6), range(2))]
assert len({tuple(g.list()) for g in M}) == 12 and a**3 == -identity and x*a*x.inverse() == a.inverse()
assert [g for g in M if g*g == identity] == [identity, -identity]

S4 = libgap.SymmetricGroup(4)
A4 = libgap.AlternatingGroup(4)
SL23 = libgap.SL(2, 3)
GL23 = libgap.GL(2, 3)
C2 = libgap.CyclicGroup(2)
groups = [
    S4, SL23, libgap.DirectProduct(A4, C2),
    GL23, libgap.DirectProduct(S4, C2),
]
assert [involutions(g) for g in groups] == [9, 1, 7, 13, 19]
assert [g.Centre().Size() for g in groups] == [1, 2, 2, 2, 2]
assert [int(g.Size()) // int(g.DerivedSubgroup().Size()) for g in groups] == [2, 3, 6, 2, 4]
assert sum(x.Order() == 3 for x in SL23.Elements()) == 8

assert diagonal([[2, 0], [0, 3], [2, 2]]) == [1, 2]
assert diagonal([[2, 0], [0, 3], [3, 3]]) == [1, 3]
assert diagonal([[2, 0], [0, 3], [5, 5]]) == [1, 1]
assert diagonal([[6, 0], [0, 2], [2, 0]]) == [2, 2]
assert diagonal([[6, 0], [-3, 2], [2, 0]]) == [1, 4]
assert matrix(QQ, [[1, 1, 1], [1, 1, -1], [1, -1, 1]]).det() == -4

for n, expected in [(8, {40: 2, 64: 3}), (12, {48: 1, 72: 2, 144: 2})]:
    census = Counter()
    for group in libgap.AllSmallGroups(n):
        elements = group.Elements()
        count = sum(x*y == y*x for x, y in product(elements, repeat=2))
        assert count == n * len(group.ConjugacyClasses())
        census[count] += 1
    assert census == expected
assert [involutions(g) for g in libgap.AllSmallGroups(12)].count(7) == 1

print("Group invariants: finite counts and abelianisation calculations passed.")
