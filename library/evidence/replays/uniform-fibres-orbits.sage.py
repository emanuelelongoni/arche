"""Finite examples for W36 and W38. Sage permutations multiply in traversal order."""
from sage.all import SymmetricGroup, version

print(version())
for n in [3, 4]:
    G = SymmetricGroup(n)
    e = G.one()
    # Use function composition in the left action.
    def mul(a, b):
        return b*a
    if n == 3:
        H = {e, G('(1,2)')}
        g = G('(1,3)')
        V = {e}
    else:
        H = {a for a in G if {a(1), a(2)} in ({1, 2}, {3, 4})}
        g = G('(2,3)')
        V = {e, G('(1,2)(3,4)'), G('(1,3)(2,4)'), G('(1,4)(2,3)')}
    assert g not in H and {h for h in H if mul(mul(~g, h), g) in H} == V
    D = {mul(mul(a, g), b) for a in H for b in H}
    assert D.isdisjoint(H) and D | H == set(G)
    assert len(D)*len(V) == len(H)**2
    print('W36', n, len(H), len(V), len(D))
    # Conjugation has unequal orbit sizes, including the singleton identity.
    def act(a, y):
        return mul(mul(a, y), ~a)
    pairs = {(a,y) for a in G for y in G if act(a,y) == y}
    orbits = {frozenset(act(a,x) for a in G) for x in G}
    for x in G:
        t = {act(a,x): a for a in G}
        fibre = {(a,y) for a,y in pairs if y in t}
        forward = {(a,y): mul(a,t[y]) for a,y in fibre}
        inverse = {a: (mul(a,~t[act(a,x)]),act(a,x)) for a in G}
        assert all(inverse[forward[p]] == p for p in fibre)
        assert all(forward[inverse[a]] == a for a in G)
    assert len(pairs) == len(G)*len(orbits)
    print('W38', n, len(G), len(orbits), len(pairs))

# Distinguish the choice of coordinates from the transported action.
G = SymmetricGroup(3)
e, a, b = G.one(), G('(1,2)'), G('(1,2,3)')
assert a(1) == b(1) == 2 and a != b
assert mul(a, ~a) != mul(a, ~b)
assert all(mul(a, ~a) == mul(mul(a, s), ~mul(a, s)) for s in G if s(1) == 1)
X = (1, 2, 3, 4)
def move(g, y):
    return g(y) if y != 4 else y
assert {sum(move(g, y) == y for g in G) for y in X} == {2, 6}
assert sum(move(a, y) == y for y in X) == 2
assert sum(move(e, y) == y for y in X) == 4
print('W38 S3 transporter change and unequal projections passed')
