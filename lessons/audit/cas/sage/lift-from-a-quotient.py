"""Enumerate finite witnesses and verify quotient counts with sage -python."""
from collections import Counter

from sage.all import ZZ, libgap


def subgroup_order_counts(group):
    return Counter(int(subgroup.Size()) for subgroup in group.AllSubgroups())


def quotient_counts(group, normal):
    quotient = group.FactorGroup(normal)
    group_counts = subgroup_order_counts(group)
    image_counts = subgroup_order_counts(quotient)
    return {d: (group_counts[d * int(normal.Size())], image_counts[d])
            for d in ZZ(int(quotient.Size())).divisors()}


d6 = libgap.DihedralGroup(12)
centre = d6.Centre()
assert int(centre.Size()) == 2
assert len(d6.AllSubgroups()) == 16
assert quotient_counts(d6, centre) == {1: (7, 1), 2: (3, 3), 3: (3, 1), 6: (1, 1)}

d4 = libgap.DihedralGroup(8)
assert quotient_counts(d4, d4.Centre()) == {1: (5, 1), 2: (3, 3), 4: (1, 1)}
s4 = libgap.SymmetricGroup(4)
v4 = next(n for n in s4.NormalSubgroups() if int(n.Size()) == 4)
assert quotient_counts(s4, v4) == {1: (7, 1), 2: (3, 3), 3: (1, 1), 6: (1, 1)}
assert sorted(int(s4.Index(m)) for m in s4.MaximalSubgroups()) == [2, 3, 3, 3, 4, 4, 4, 4]

for order in [4, 8, 12]:
    failures = []
    for group in libgap.AllSmallGroups(order):
        subgroups = group.AllSubgroups()
        for subgroup in subgroups:
            if int(subgroup.Size()) * 4 == order and not any(
                int(overgroup.Size()) * 2 == order and overgroup.IsSubgroup(subgroup)
                for overgroup in subgroups
            ):
                failures.append(group.IdGroup())
    if order == 12:
        assert len(failures) == 4 and all(g == libgap.AlternatingGroup(4).IdGroup() for g in failures)
    else:
        assert not failures

for group in libgap.AllSmallGroups(24):
    assert subgroup_order_counts(group)[6] > 0
for group in libgap.AllSmallGroups(56):
    counts = subgroup_order_counts(group)
    if counts[7] == 1:
        assert all(counts[divisor] > 0 for divisor in ZZ(56).divisors())

sl = libgap.SL(2, 3)
assert Counter(int(g.Order()) for g in sl.Elements()) == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
assert subgroup_order_counts(sl)[12] == 0

affine = libgap.SmallGroup(20, 3)
translations = affine.SylowSubgroup(5)
assert affine.IsNormal(translations)
assert int(affine.FrattiniSubgroup().Size()) == 1
assert int(affine.FactorGroup(translations).FrattiniSubgroup().Size()) == 2
print("Quotient counts, small witnesses, Sylow and Frattini checks passed.")
