from collections import defaultdict
from itertools import product

from sage.libs.gap.libgap import libgap as gap
from sage.version import version


def check_group(group, label):
    elements = list(group.Elements())
    index = {x: i for i, x in enumerate(elements)}
    n = len(elements)
    multiplication = [[index[x * y] for y in elements] for x in elements]
    inverse = [index[x**-1] for x in elements]
    subgroups = [
        frozenset(index[x] for x in subgroup.Elements())
        for conjugacy_class in group.ConjugacyClassesSubgroups()
        for subgroup in conjugacy_class.AsList()
    ]
    assert len(set(subgroups)) == len(subgroups)
    abelian = bool(group.IsAbelian())
    nondividing_sizes = set()
    for g in range(n):
        conjugated = [multiplication[multiplication[g][x]][inverse[g]] for x in range(n)]
        corrections = [multiplication[multiplication[inverse[g]][inverse[x]]][g]
                       for x in range(n)]
        for H, K in product(subgroups, repeat=2):
            overlap = H.intersection(conjugated[k] for k in K)
            fibres = defaultdict(set)
            for h, k in product(H, K):
                fibres[multiplication[multiplication[h][g]][k]].add((h, k))
            for fibre in fibres.values():
                assert len(fibre) == len(overlap)
                for h, k in fibre:
                    assert fibre == {(multiplication[h][x], multiplication[corrections[x]][k])
                                     for x in overlap}
            assert len(fibres) * len(overlap) == len(H) * len(K)
            if n % len(fibres):
                nondividing_sizes.add(len(fibres))
    if abelian or n < 6:
        assert not nondividing_sizes
    print(f"{label}: order={n}, abelian={abelian}, subgroups={len(subgroups)}, "
          f"(H,K,g) cases={len(subgroups)**2 * n}, "
          f"nondividing sizes={sorted(nondividing_sizes)}", flush=True)


print(f"Sage {version}, GAP {gap.eval('GAPInfo.Version')}", flush=True)
assert bool(gap.LoadPackage("smallgrp"))
print(f"SmallGrp {gap.eval('PackageInfo("smallgrp")[1].Version')}", flush=True)
for order in range(1, 25):
    for number in range(1, int(gap.NumberSmallGroups(order)) + 1):
        check_group(gap.SmallGroup(order, number), f"SmallGroup({order},{number})")

s3 = gap.SymmetricGroup(3)
a, g = gap.eval("(1,2)"), gap.eval("(1,3)")
H = list(s3.Subgroup([a]).Elements())
witness = {h * g * k for h, k in product(H, repeat=2)}
assert witness == {g, a * g, g * a, a * g * a}
assert len(witness) == 4 and int(s3.Size()) == 6 and 6 % len(witness) != 0
assert set(H).isdisjoint(witness) and set(H) | witness == set(s3.Elements())
print("S_3, H=K=<(1 2)>, g=(1 3): double coset sizes 4 and 2; 4 does not divide 6",
      flush=True)
