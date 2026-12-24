"""Finite replay. Run from the repository root with
mkdir -p build/dot_sage && DOT_SAGE=build/dot_sage timeout 900 sage -python library/evidence/replays/grp.nilpotent.schmidt-minimal-non-nilpotent.sage.py
"""
from sage.all import libgap as gap
from sage.version import version

print("Sage", version)
print("GAP", gap.eval("GAPInfo.Version"))
if not all(gap.SmallGroupsAvailable(n) for n in range(1, 101)):
    raise RuntimeError("Small Groups library unavailable for some orders through 100")


def check_shape(G, n):
    primes = list(map(int, gap.Set(gap.FactorsInt(n))))
    assert len(primes) == 2
    sylows = {r: G.SylowSubgroup(r) for r in primes}
    normal = [r for r in primes if G.IsNormal(sylows[r])]
    assert len(normal) == 1
    q, = normal
    p, = set(primes) - {q}
    P, Q = sylows[p], sylows[q]
    assert P.IsCyclic() and not G.IsNormal(P)
    assert P.Size() * Q.Size() == n and gap.ClosureGroup(P, Q) == G
    # Sylow conjugacy transports every check to all choices of P.
    Z = G.Centre()
    assert all(Z.IsSubgroup(A) for A in P.MaximalSubgroups())
    C = G.Centralizer(Q)
    for A in P.AllSubgroups():
        if A != P:
            # Q is normal, hence the generated subgroup is AQ.
            AQ = gap.ClosureGroup(A, Q)
            assert AQ.Size() == A.Size() * Q.Size() and AQ.Size() < n
            assert C.IsSubgroup(A)


total = satisfying = 0
found = []
for n in range(1, 101):
    for i in range(1, int(gap.NumberSmallGroups(n)) + 1):
        G = gap.SmallGroup(n, i)
        total += 1
        # Every proper subgroup lies in a maximal subgroup, and subgroups
        # of nilpotent groups are nilpotent. One representative per
        # conjugacy class suffices because nilpotency is invariant.
        if all(H.IsNilpotentGroup() for H in G.MaximalSubgroupClassReps()):
            satisfying += 1
            assert G.IsSolvableGroup()
            if not G.IsNilpotentGroup():
                check_shape(G, n)
                found.append((n, i, str(G.StructureDescription())))
print("Groups examined", total, "satisfying the hypothesis", satisfying)
print("Minimal non-nilpotent groups", found)
small = [(n, i) for n, i, _ in found if n <= 24]
assert [n for n, i in small] == [6, 10, 12, 12, 14, 20, 21, 22, 24, 24]
A4 = gap.AlternatingGroup(4)
for H in (A4, gap.SL(2, 3)):
    assert tuple(H.IdGroup().sage()) in small
print("Ten through order 24, including A4 and SL(2,3)")

# GAP permutations act on the right. Encode prose g x g^-1 as g^-1 x g.
c, t, u, v = map(gap.eval, ["(4,5,6)", "(1,2)", "(1,2,3)", "(2,3)"])
S = gap.Group([t, u])
G = gap.Group([c, t, u])  # disjoint supports give C3 x S3
assert G.Size() == 18 and not G.IsNilpotentGroup()
check_shape(G, 18)
assert G.IsNormal(gap.Group([c, u])) and not G.IsNormal(gap.Group([t]))
assert S.IdGroup() == gap.SymmetricGroup(3).IdGroup()
assert G.IsSubgroup(S) and S.Size() < G.Size() and not S.IsNilpotentGroup()
assert u**-1 * t * u == v and v not in gap.Group([t])
print("C3 x S3 witness and conjugation passed")

assert A4.Size() == 12 and len(gap.FactorsInt(A4.Size())) != 2
assert not A4.IsNilpotentGroup()
assert all(H.IsNilpotentGroup() for H in A4.AllSubgroups() if H != A4)
d = gap.eval("(1,2)(3,4)")
w = d**-1 * u * d
assert w == gap.eval("(2,1,4)") == gap.eval("(1,4,2)") and w not in gap.Group([u])
print("A4 witness and conjugation passed")
