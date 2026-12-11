"""Recompute concrete claims in the Frattini subgroup lesson with sage -python."""
from collections import Counter
from itertools import product

from sage.all import ZZ, libgap


def phi(group):
    return group.FrattiniSubgroup()


def generating_pairs(group):
    return sum(int(libgap.Group([x, y]).Size()) == int(group.Size())
               for x, y in product(group.Elements(), repeat=2))


A4 = libgap.AlternatingGroup(4)
S3 = libgap.SymmetricGroup(3)
S4 = libgap.SymmetricGroup(4)
A5 = libgap.AlternatingGroup(5)
D4 = libgap.DihedralGroup(8)
Q8 = libgap.QuaternionGroup(8)
SL23 = libgap.SL(2, 3)
T = libgap.SmallGroup(12, 1)
F20 = libgap.SmallGroup(20, 3)

assert [phi(libgap.CyclicGroup(n)).Size() for n in (8, 12, 30, 72)] == [4, 2, 1, 12]
for n in range(2, 31):
    radical = ZZ(n).radical()
    assert phi(libgap.DihedralGroup(2*n)).Size() == n//radical
assert phi(SL23) == SL23.Centre()
assert [phi(g).Size() for g in (S3, A4, S4, A5, D4, Q8, SL23, T, F20)] == [
    1, 1, 1, 1, 2, 2, 2, 2, 1
]
assert [generating_pairs(g) for g in (
    A4, SL23, D4, Q8, libgap.AbelianGroup([4, 2]), T
)] == [96, 384, 24, 24, 24, 72]

smallest_subgroup_failure = None
smallest_quotient_failure = None
smallest_nonnilpotent_with_phi = None
smallest_centreless_with_phi = None
for n in range(1, 21):
    for group in libgap.AllSmallGroups(n):
        frattini = phi(group)
        if any(not libgap.IsSubgroup(frattini, phi(h)) for h in group.AllSubgroups()):
            if smallest_subgroup_failure is None:
                smallest_subgroup_failure = n
        for normal in group.NormalSubgroups():
            projected_phi = libgap.ClosureGroup(normal, frattini).Size() / normal.Size()
            if phi(group / normal).Size() != projected_phi:
                if smallest_quotient_failure is None:
                    smallest_quotient_failure = n
        if frattini.Size() > 1:
            if not group.IsNilpotentGroup() and smallest_nonnilpotent_with_phi is None:
                smallest_nonnilpotent_with_phi = n
            if group.Centre().Size() == 1 and smallest_centreless_with_phi is None:
                smallest_centreless_with_phi = n
assert (smallest_subgroup_failure, smallest_quotient_failure,
        smallest_nonnilpotent_with_phi, smallest_centreless_with_phi) == (20, 20, 12, 18)

A = libgap.DirectProduct(Q8, libgap.CyclicGroup(9))
assert phi(A).Size() == 6 and phi(A).IsCyclic()
assert Counter(int(h.Size()) for c in A.ConjugacyClassesMaximalSubgroups()
               for h in c.AsList()) == {36: 3, 24: 1}
for n, expected in ((12, [(1, 2)]*3 + [(2, 1), (2, 2)]),
                    (18, [(1, 2), (1, 2), (1, 3), (3, 1), (3, 2)])):
    assert sorted((int(phi(g).Size()), len(g.MinimalGeneratingSet())) for g in libgap.AllSmallGroups(n)) == expected

print("Frattini subgroup: computations, minimal witnesses and generating pairs passed.")
