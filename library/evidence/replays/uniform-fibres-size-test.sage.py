"""tech.test-a-subgroup-product-by-its-size, the two reflection pairs only.
DOT_SAGE=build/dot_sage sage -python library/evidence/replays/uniform-fibres-size-test.sage.py
"""
from sage.all import DihedralGroup, version

print(version())
G = DihedralGroup(4)
r, s = G.gens()
e = G.one()
assert G.order() == 8 and r.order() == 4 and s.order() == 2 and s*r*s == r**-1
H = {e, s}
for i in [2, 1]:
    K = {e, s*r**i}
    assert (s*r**i).order() == 2 and H & K == {e}
    HK = {h*k for h in H for k in K}
    KH = {k*h for h in H for k in K}
    assert HK == {e, s, s*r**i, r**i} and len(HK) == 4
    closed = all(a*b in HK for a in HK for b in HK)
    assert closed == (HK == KH) == (i == 2)
    print(i, len(HK), closed)
