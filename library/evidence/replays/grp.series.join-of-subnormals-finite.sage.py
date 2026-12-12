"""Finite checks via GAP IsSubnormal. Run from the repository root with
mkdir -p build/dot_sage && DOT_SAGE=build/dot_sage timeout 900 sage -python library/evidence/replays/grp.series.join-of-subnormals-finite.sage.py
"""
from sage.all import libgap as gap
from sage.version import version

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
print("Sage", version)
print("GAP", gap.eval("GAPInfo.Version"))
groups = joins = actions = 0
for n in range(1, 32):
    assert gap.SmallGroupsAvailable(n)
    for i in range(1, int(gap.NumberSmallGroups(n)) + 1):
        G = gap.SmallGroup(n, i)
        groups += 1
        subs = list(gap.AllSubgroups(G))
        sn = [H for H in subs if gap.IsSubnormal(G, H)]
        mins = list(gap.MinimalNormalSubgroups(G))
        for H in sn:
            for K in sn:
                assert gap.IsSubnormal(G, gap.ClosureGroup(H, K)), (n, i, H, K)
                joins += 1
            for M in mins:
                for m in gap.Elements(M):
                    assert gap.ConjugateSubgroup(H, m) == H, (n, i, H, M, m)
                actions += 1
print(f"SmallGroups orders 1..31: {groups} groups, {joins} ordered subnormal pairs, "
      f"{actions} minimal normal/subnormal pairs (all elements)")

A = gap.AlternatingGroup(4)
m = gap.eval("(1,2)(3,4)")
V = gap.Group([m, gap.eval("(1,3)(2,4)"), gap.eval("(1,4)(2,3)")])
assert V in list(gap.MinimalNormalSubgroups(A))
a = gap.eval("(1,2,3)")
H = gap.Group([a])
assert gap.IsSubgroup(A, H) and not gap.IsSubnormal(A, H)
b = m * a * m**-1
assert b == gap.eval("(1,4,2)") and b not in H
print("A4: V minimal normal, <(1,2,3)> not subnormal, conjugate (1,4,2) outside")

r, s = gap.eval("(1,2,3,4)"), gap.eval("(2,4)")
D = gap.Group([r, s])
assert gap.Size(D) == 8 and s * r * s == r**-1
for t in (s, r*s):
    assert gap.Order(t) == 2 and t * r != r * t
H, K = gap.Group([s]), gap.Group([r*s])
assert gap.IsSubnormal(D, H) and gap.IsSubnormal(D, K)
P = [x*y for x in gap.Elements(H) for y in gap.Elements(K)]
assert len(P) == 4 and len({str(x) for x in P}) == 4
assert r**-1 in P and r**-2 not in P
assert gap.ClosureGroup(H, K) == D
print("D4: two subnormal reflection subgroups, product size 4 fails closure, join order 8")
