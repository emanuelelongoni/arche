"""Checks of the concrete claims in 02-orders-up-to-7.md.

Run from the cluster directory: python3 checks/orders_up_to_7.py
Plain Python; no third-party library is needed. Points are numbered from 0 here,
from 1 in the lesson. Permutations compose right to left, as in the lesson:
compose(p, q) applies q first.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------- groups as tables

class Group:
    """A finite group given by its multiplication table on 0..n-1, with 0 the identity."""

    def __init__(self, table, labels=None):
        self.t = [list(r) for r in table]
        self.n = len(table)
        self.labels = labels
        assert all(self.t[0][x] == x and self.t[x][0] == x for x in range(self.n)), "0 is not the identity"
        for x, y, z in product(range(self.n), repeat=3):
            assert self.t[self.t[x][y]][z] == self.t[x][self.t[y][z]], "not associative"
        for x in range(self.n):
            assert sorted(self.t[x]) == list(range(self.n)), "not a Latin square"

    def mul(self, *xs):
        out = 0
        for x in xs:
            out = self.t[out][x]
        return out

    def inv(self, x):
        return next(y for y in range(self.n) if self.t[x][y] == 0)

    def order(self, x):
        k, y = 1, x
        while y != 0:
            y, k = self.t[y][x], k + 1
        return k

    def order_stats(self):
        return dict(sorted(Counter(self.order(x) for x in range(self.n)).items()))

    def abelian(self):
        return all(self.t[x][y] == self.t[y][x] for x in range(self.n) for y in range(self.n))

    def centre(self):
        return [z for z in range(self.n) if all(self.t[z][y] == self.t[y][z] for y in range(self.n))]

    def generate(self, gens):
        s = {0} | set(gens)
        while True:
            new = {self.t[x][y] for x in s for y in s} | s
            if new == s:
                return frozenset(s)
            s = new

    def subgroups(self):
        subs = set()
        for k in range(0, 4):
            for gens in combinations(range(self.n), k):
                subs.add(self.generate(gens))
        return subs


def from_perms(perms):
    """Table of a group of permutations (tuples); the identity must be listed first."""
    idx = {p: i for i, p in enumerate(perms)}
    assert perms[0] == tuple(range(len(perms[0])))
    return Group([[idx[compose(p, q)] for q in perms] for p in perms])


def compose(p, q):
    """p after q."""
    return tuple(p[q[i]] for i in range(len(q)))


def cyc(cycles, n):
    """A permutation of 0..n-1 from 1-based cycles."""
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def closure(gens, n):
    e = tuple(range(n))
    elts, frontier = [e], [e]
    seen = {e}
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = compose(g, x)
                if y not in seen:
                    seen.add(y)
                    elts.append(y)
                    new.append(y)
        frontier = new
    return elts


def perm_group(gens, n):
    return from_perms(closure(gens, n))


def cyclic(n):
    return Group([[(i + j) % n for j in range(n)] for i in range(n)])


def direct(G, H):
    els = [(a, b) for a in range(G.n) for b in range(H.n)]
    idx = {x: i for i, x in enumerate(els)}
    return Group([[idx[(G.t[a][c], H.t[b][d])] for (c, d) in els] for (a, b) in els])


def quaternion():
    # elements: (sign, unit) with unit in 1, i, j, k
    units = ["1", "i", "j", "k"]
    m = {("1", u): (1, u) for u in units}
    m.update({(u, "1"): (1, u) for u in units})
    m.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
              ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
              ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})
    els = [(1, "1")] + [(s, u) for s in (1, -1) for u in units if (s, u) != (1, "1")]
    idx = {x: i for i, x in enumerate(els)}

    def mult(x, y):
        s, u = m[(x[1], y[1])]
        return (x[0] * y[0] * s, u)

    return Group([[idx[mult(x, y)] for y in els] for x in els])


def isomorphic(G, H):
    if G.n != H.n or G.order_stats() != H.order_stats():
        return False
    for f in permutations(range(1, H.n)):
        f = (0,) + f
        if all(f[G.t[x][y]] == H.t[f[x]][f[y]] for x in range(G.n) for y in range(G.n)):
            return True
    return False


def all_group_tables(n, require_assoc=True):
    """Every group table on 0..n-1 with 0 as identity, by filling a Latin square.
    With require_assoc=False, every Latin square with identity row and column."""
    t = [[None] * n for _ in range(n)]
    for i in range(n):
        t[0][i] = i
        t[i][0] = i
    cells = [(r, c) for r in range(1, n) for c in range(1, n)]
    out = []

    def assoc():
        return all(t[t[x][y]][z] == t[x][t[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def fill(k):
        if k == len(cells):
            if not require_assoc or assoc():
                out.append(tuple(tuple(r) for r in t))
            return
        r, c = cells[k]
        used = set(t[r][:c]) | {t[i][c] for i in range(r)}
        for v in range(n):
            if v not in used:
                t[r][c] = v
                fill(k + 1)
                t[r][c] = None

    fill(0)
    return out


def classes(tables):
    reps = []
    for tb in tables:
        G = Group(tb)
        if not any(isomorphic(G, R) for R in reps):
            reps.append(G)
    return reps


# the standard groups used below
TRIV = cyclic(1)
C2, C3, C4, C5, C6, C7, C8 = (cyclic(k) for k in (2, 3, 4, 5, 6, 7, 8))
V4 = direct(C2, C2)
S3 = perm_group([cyc([[1, 2, 3]], 3), cyc([[1, 2]], 3)], 3)
D4 = perm_group([cyc([[1, 2, 3, 4]], 4), cyc([[2, 4]], 4)], 4)
Q8 = quaternion()
C4xC2 = direct(C4, C2)
C2_3 = direct(V4, C2)
A4 = perm_group([cyc([[1, 2, 3]], 4), cyc([[1, 2], [3, 4]], 4)], 4)
D5 = perm_group([cyc([[1, 2, 3, 4, 5]], 5), cyc([[2, 5], [3, 4]], 5)], 5)
D6 = perm_group([cyc([[1, 2, 3, 4, 5, 6]], 6), cyc([[2, 6], [3, 5]], 6)], 6)
S4 = perm_group([cyc([[1, 2, 3, 4]], 4), cyc([[1, 2]], 4)], 4)
# Dic_3: a of order 6, b of order 4, b^2 = a^3, b a b^-1 = a^-1; as permutations of 12 points
DIC3 = perm_group([cyc([[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]], 12),
                   cyc([[1, 7, 4, 10], [2, 12, 5, 9], [3, 11, 6, 8]], 12)], 12)
assert DIC3.n == 12 and DIC3.order_stats() == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}
NINE = [("1", TRIV), ("C2", C2), ("C3", C3), ("C4", C4), ("V4", V4), ("C5", C5), ("C6", C6), ("S3", S3), ("C7", C7)]


def is_cyclic(G):
    return any(G.order(x) == G.n for x in range(G.n))


# --- grp.classification.pair-c6-and-s3 ---------------------------------------------
r = cyc([[1, 2, 3, 4, 5, 6]], 6)
C6p = closure([r], 6)
assert len(C6p) == 6
G = from_perms(C6p)
assert max(G.order(x) for x in range(6)) == 6 and G.order_stats() == {1: 1, 2: 1, 3: 2, 6: 2}
s3 = closure([cyc([[1, 2, 3]], 3), cyc([[1, 2]], 3)], 3)
rho = cyc([[1, 2, 3]], 3)
A3 = closure([rho], 3)
assert len(s3) == 6 and len(A3) == 3
e3 = tuple(range(3))
for b in s3:
    if b not in A3:
        assert compose(b, b) == e3                          # squares to the identity
        assert compose(compose(b, rho), b) == compose(rho, rho)  # b rho b^-1 = rho^-1 (b = b^-1)
assert max(from_perms(s3).order(x) for x in range(6)) == 3
# A3 is normal: every conjugate of a 3-cycle is in A3
for g in s3:
    ginv = next(h for h in s3 if compose(g, h) == e3)
    assert all(compose(compose(g, a), ginv) in A3 for a in A3)
done("grp.classification.pair-c6-and-s3")


# --- grp.classification.largest-order-dichotomy (instances) ------------------------
def check_dichotomy(G):
    m = max(G.order(x) for x in range(G.n))
    a = next(x for x in range(G.n) if G.order(x) == m)
    if m == G.n:
        assert is_cyclic(G)
    if m == 2:
        assert G.abelian() and (G.n & (G.n - 1)) == 0
    if G.n == 2 * m:
        A = G.generate([a])
        powers = [0]
        for _ in range(m - 1):
            powers.append(G.t[powers[-1]][a])
        for b in range(G.n):
            if b in A:
                continue
            assert G.mul(b, b) in A
            conj = G.mul(b, a, G.inv(b))
            t = powers.index(conj)
            assert (t * t - 1) % m == 0
    return m


for name, G in NINE + [("C8", C8), ("D4", D4), ("Q8", Q8), ("C4xC2", C4xC2), ("C2^3", C2_3), ("A4", A4),
                       ("D5", D5), ("D6", D6), ("Dic3", DIC3), ("S4", S4)]:
    check_dichotomy(G)
done("grp.classification.largest-order-dichotomy (instances: the nine groups, the groups of order 8, A4, D5, D6, Dic3, S4)")
# the parts overlap (V4: m = 2 and |G| = 2m) and do not cover A4 (m = 3, |G| = 12)
mV4 = max(V4.order(x) for x in range(4))
assert mV4 == 2 and V4.n == 2 * mV4
mA4 = max(A4.order(x) for x in range(12))
assert mA4 == 3 and mA4 not in (A4.n, 2) and A4.n != 2 * mA4
done("grp.classification.largest-order-dichotomy (parts 2 and 3 overlap on V4; no part applies to A4)")

# exponent two: subgroups double -- in C2^3 the chain 1 < <x> < <x,y> < G
x, y, z = 1, 2, 4
assert C2_3.order_stats() == {1: 1, 2: 7}
H1 = C2_3.generate([x])
H2 = C2_3.generate([x, y])
H3 = C2_3.generate([x, y, z])
assert (len(H1), len(H2), len(H3)) == (2, 4, 8)
assert H2 == H1 | {C2_3.t[y][h] for h in H1}
done("grp.classification.largest-order-dichotomy.proof-index-two (the doubling step, in C2^3)")


# --- grp.classification.order-4, order-6, order-up-to-7 ------------------------------
T4 = all_group_tables(4)
assert len(T4) == 4
R4 = classes(T4)
assert len(R4) == 2 and {is_cyclic(G) for G in R4} == {True, False}
assert any(isomorphic(G, C4) for G in R4) and any(isomorphic(G, V4) for G in R4)
done("grp.classification.order-4 (all 4 group tables on four symbols with fixed identity; 2 classes: C4, V4)")
# the comparison after the proofs for order 6: every Latin square of side 4 with identity row and column
# is a group table (4 squares, all associative), two up to renaming
L4 = all_group_tables(4, require_assoc=False)
assert len(L4) == 4 and sorted(L4) == sorted(T4)
done("grp.classification.order-4.proof-fill-the-table (all 4 Latin squares of side 4 with identity row and column are group tables)")

T5 = all_group_tables(5)
assert len(T5) == 6 and len(classes(T5)) == 1 and isomorphic(Group(T5[0]), C5)
done("grp.classification.order-up-to-7 (order 5: 6 tables, one class)")

T6 = all_group_tables(6)
assert len(T6) == 80
R6 = classes(T6)
assert len(R6) == 2
assert any(isomorphic(G, C6) for G in R6) and any(isomorphic(G, S3) for G in R6)
done("grp.classification.order-6 (all 80 group tables on six symbols with fixed identity; 2 classes: C6, S3)")

for n, G in ((1, TRIV), (2, C2), (3, C3)):
    T = all_group_tables(n)
    assert len(classes(T)) == 1 and isomorphic(Group(T[0]), G)
# distinctness and the only non-abelian one
for (n1, G1), (n2, G2) in combinations(NINE, 2):
    assert not isomorphic(G1, G2), (n1, n2)
assert [name for name, G in NINE if not G.abelian()] == ["S3"]
assert C4.order_stats() != V4.order_stats() and C6.abelian() and not S3.abelian()
done("grp.classification.order-up-to-7 (orders 1, 2, 3, 5 by search; the nine pairwise non-isomorphic; S3 the only non-abelian)")

# the paragraph on the name of the dichotomy: the fork (m = |G| or |G| = 2m) holds for every group of order
# at most 7 and first fails at order 8 for C2^3 (only part 2 applies); C3 x C3 (order 9, m = 3) is the smallest
# group to which no part applies (the five groups of order 8 are taken from the lesson on order 8)
def parts(G):
    m = max(G.order(x) for x in range(G.n))
    return {k for k, ok in ((1, m == G.n), (2, m == 2), (3, G.n == 2 * m)) if ok}


small = [G for n in (1, 2, 3, 5) for G in classes(all_group_tables(n))] + R4 + R6 + [C7]
for G in small:
    if G.n > 1:
        assert parts(G) & {1, 3}
assert all(parts(G) for G in (C8, C4xC2, C2_3, D4, Q8))
assert parts(C2_3) == {2}
C3xC3 = direct(C3, C3)
assert C3xC3.order_stats() == {1: 1, 3: 8} and parts(C3xC3) == set() and parts(cyclic(9)) == {1}
assert parts(A4) == set()
done("grp.classification.largest-order-dichotomy (the fork holds up to order 7, fails first for C2^3; C3xC3 and A4 in no part)")

# Exercise 5: every group of order at most 5 is abelian (all tables searched), so a non-abelian group has at
# least six elements; the groups of order 4 are C4 and V4 (the order-4 search above)
assert all(Group(tb).abelian() for n in range(1, 6) for tb in all_group_tables(n))
assert any(not Group(tb).abelian() for tb in T6)
assert len(R4) == 2 and any(isomorphic(G, C4) for G in R4) and any(isomorphic(G, V4) for G in R4)
assert C4.order_stats().get(4, 0) == 2 and V4.order_stats().get(4, 0) == 0
done("x.grp.classification.orders-up-to-7.05 (order <= 5 abelian by search; order 4: C4 and V4, told apart by elements of order 4)")

# the proof by table filling for order 4: a non-identity a with a^2 = 1 or a^2 != 1
for tb in T4:
    G = Group(tb)
    stats = G.order_stats()
    assert stats in ({1: 1, 2: 1, 4: 2}, {1: 1, 2: 3})
done("grp.classification.order-4.proof-fill-the-table (two order profiles)")

# proof A of order 6: in S3, a of order 3, b outside, t = 2; normal form a^i b^j
a, b = 1, None
G = S3
a = next(x for x in range(6) if G.order(x) == 3)
b = next(x for x in range(6) if G.order(x) == 2)
assert G.mul(b, a, G.inv(b)) == G.mul(a, a)
nf = {G.mul(*([a] * i + [b] * j)) for i in range(3) for j in range(2)}
assert len(nf) == 6
done("grp.classification.order-6.proof-largest-order (S3 satisfies b a b^-1 = a^2 and a^i b^j are six elements)")

# proof B of order 6: action of S3 on the three cosets of <(1 2)> is faithful
s3 = closure([cyc([[1, 2, 3]], 3), cyc([[1, 2]], 3)], 3)
H = [e3, cyc([[1, 2]], 3)]
cosets = []
for g in s3:
    c = frozenset(compose(g, h) for h in H)
    if c not in cosets:
        cosets.append(c)
assert len(cosets) == 3
c123_ = cyc([[1, 2, 3]], 3)
kernel = [g for g in s3 if all(frozenset(compose(g, x) for x in c) == c for c in cosets)]
assert kernel == [e3]
# step 4: every transposition squares to e and inverts both 3-cycles
c132 = cyc([[1, 3, 2]], 3)
for sg in (cyc([[1, 2]], 3), cyc([[1, 3]], 3), cyc([[2, 3]], 3)):
    assert compose(sg, sg) == e3
    assert compose(compose(sg, c123_), sg) == c132 and compose(compose(sg, c132), sg) == c123_
# step 4: the transpositions are sigma, sigma rho = (2 3), sigma rho^2 = (1 3); the only elements of order 3 are
# the two 3-cycles, so A = {e, (1 2 3), (1 3 2)} is the only subgroup of order 3
sig = cyc([[1, 2]], 3)
assert compose(sig, c123_) == cyc([[2, 3]], 3) and compose(sig, compose(c123_, c123_)) == cyc([[1, 3]], 3)
S3p = from_perms(s3)
assert sum(1 for v in range(6) if S3p.order(v) == 3) == 2
assert [Hs for Hs in S3p.subgroups() if len(Hs) == 3] == [S3p.generate([next(v for v in range(6) if S3p.order(v) == 3)])]
done("grp.classification.order-6.proof-coset-action (the coset action of S3 on 3 cosets has trivial kernel; step 4 relations)")


# --- grp.classification.eg-nine-groups-table ----------------------------------------
stats = {
    "1": {1: 1}, "C2": {1: 1, 2: 1}, "C3": {1: 1, 3: 2}, "C4": {1: 1, 2: 1, 4: 2}, "V4": {1: 1, 2: 3},
    "C5": {1: 1, 5: 4}, "C6": {1: 1, 2: 1, 3: 2, 6: 2}, "S3": {1: 1, 2: 3, 3: 2}, "C7": {1: 1, 7: 6},
}
for name, G in NINE:
    assert G.order_stats() == stats[name], name
    assert len(G.centre()) == (1 if name == "S3" else G.n)
# permutation realisations given in the table
real = {
    "C2": [cyc([[1, 2]], 2)], "C3": [cyc([[1, 2, 3]], 3)], "C4": [cyc([[1, 2, 3, 4]], 4)],
    "V4": [cyc([[1, 2], [3, 4]], 4), cyc([[1, 3], [2, 4]], 4)], "C5": [cyc([[1, 2, 3, 4, 5]], 5)],
    "C6": [cyc([[1, 2], [3, 4, 5]], 5)], "S3": [cyc([[1, 2, 3]], 3), cyc([[1, 2]], 3)],
    "C7": [cyc([[1, 2, 3, 4, 5, 6, 7]], 7)],
}
named = dict(NINE)
for name, gens in real.items():
    P = perm_group(gens, len(gens[0]))
    assert isomorphic(P, named[name]), name
V4set = set(closure(real["V4"], 4))
assert V4set == {tuple(range(4)), cyc([[1, 2], [3, 4]], 4), cyc([[1, 3], [2, 4]], 4), cyc([[1, 4], [2, 3]], 4)}


def units(n):
    us = [u for u in range(1, n) if gcd(u, n) == 1]
    us.remove(1)
    us = [1] + us
    idx = {u: i for i, u in enumerate(us)}
    return Group([[idx[(u * v) % n] for v in us] for u in us])


assert units(2).n == 1 and isomorphic(units(3), C2) and isomorphic(units(5), C4) and isomorphic(units(8), V4)
assert isomorphic(units(7), C6) and isomorphic(units(9), C6)
# no unit group has order 3, 5 or 7: phi(n) is even for n >= 3, and phi(1) = phi(2) = 1
phi = lambda n: sum(1 for u in range(1, n + 1) if gcd(u, n) == 1)
assert all(phi(n) % 2 == 0 for n in range(3, 500))
# an element of order 6 needs at least 5 points: none in S4, (1 2)(3 4 5) in S5
assert all(S4.order(x) != 6 for x in range(S4.n))
assert perm_group([cyc([[1, 2], [3, 4, 5]], 5)], 5).n == 6
done("grp.classification.eg-nine-groups-table")


# --- grp.classification.eg-plan-run-on-order-6 -----------------------------------------
# t^2 = 1 mod 3 has the solutions t = 1, 2; the branch t = 1 gives an element of order 6
assert [t for t in range(3) if (t * t - 1) % 3 == 0] == [1, 2]
assert C6.order(C6.mul(2, 3)) == 6     # an element of order 3 times a commuting one of order 2
done("grp.classification.eg-plan-run-on-order-6")


# --- false statements ----------------------------------------------------------------
# proper subgroups cyclic, group not: V4
assert not is_cyclic(V4)
for Hs in V4.subgroups():
    if len(Hs) < 4:
        assert len(Hs) in (1, 2)
done("grp.classification.false-proper-subgroups-cyclic")

# proper subgroups abelian, group not: S3; and every group of order < 6 is abelian
for Hs in S3.subgroups():
    if len(Hs) < 6:
        assert all(S3.t[u][v] == S3.t[v][u] for u in Hs for v in Hs)
assert not S3.abelian()
assert all(G.abelian() for name, G in NINE if G.n < 6)
done("grp.classification.false-proper-subgroups-abelian")

# coprime orders: (1 2)(1 2 3) has order 2
t12, c123 = cyc([[1, 2]], 3), cyc([[1, 2, 3]], 3)
prod_ = compose(t12, c123)
assert prod_ == cyc([[2, 3]], 3) and compose(prod_, prod_) == e3
assert compose(c123, t12) == cyc([[1, 3]], 3)
done("grp.classification.false-coprime-orders-commute")

# order pq need not be cyclic: S3
assert S3.n == 6 and not is_cyclic(S3)
done("grp.classification.false-order-pq-cyclic")

# |G| = 2m with an element of order m (largest), neither cyclic nor dihedral: C4 x C2 and Q8
for G, name in ((C4xC2, "C4xC2"), (Q8, "Q8")):
    m = max(G.order(x) for x in range(G.n))
    assert m == 4 and G.n == 2 * m and not is_cyclic(G) and not isomorphic(G, D4), name
assert Q8.order_stats() == {1: 1, 2: 1, 4: 6}
assert C4xC2.order_stats() == {1: 1, 2: 3, 4: 4}
assert D4.order_stats() == {1: 1, 2: 5, 4: 2}
done("grp.classification.false-index-two-cyclic-means-dihedral")


# --- exercises ------------------------------------------------------------------------
# Exercise 1: unit groups and GL_2(F_2)
assert isomorphic(units(12), V4)
mats = [((a_, b_), (c_, d_)) for a_, b_, c_, d_ in product(range(2), repeat=4) if (a_ * d_ - b_ * c_) % 2 == 1]
ident = ((1, 0), (0, 1))
mats.remove(ident)
mats = [ident] + mats


def mm(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) % 2 for j in range(2)) for i in range(2))


midx = {M: i for i, M in enumerate(mats)}
GL = Group([[midx[mm(X, Y)] for Y in mats] for X in mats])
assert GL.n == 6 and not GL.abelian() and isomorphic(GL, S3)
A_, B_ = ((1, 1), (0, 1)), ((1, 0), (1, 1))
assert mm(A_, B_) == ((0, 1), (1, 1)) and mm(B_, A_) == ((1, 1), (1, 0))
# the generators named in the solution
assert pow(2, 4, 5) == 1 and pow(2, 2, 5) != 1
assert [pow(3, k, 7) for k in range(1, 7)].index(1) == 5
assert [pow(2, k, 9) for k in range(1, 7)].index(1) == 5
assert all((u * u) % 8 == 1 for u in (1, 3, 5, 7)) and all((u * u) % 12 == 1 for u in (1, 5, 7, 11))
done("x.grp.classification.orders-up-to-7.01")

# Exercise 2: profiles of groups of order 4
profiles = {tuple(sorted(Group(tb).order_stats().items())) for tb in T4}
assert profiles == {((1, 1), (2, 1), (4, 2)), ((1, 1), (2, 3))}
eight = [C8, C4xC2, C2_3, D4, Q8]
assert len({tuple(sorted(G.order_stats().items())) for G in eight}) == 5
done("x.grp.classification.orders-up-to-7.02")

# Exercise 5: two non-commuting elements give five distinct elements e, x, y, xy, yx
x_, y_ = 1, next(v for v in range(6) if S3.t[1][v] != S3.t[v][1])
five = {0, x_, y_, S3.t[x_][y_], S3.t[y_][x_]}
assert len(five) == 5
done("x.grp.classification.orders-up-to-7.05 (part (a): the five distinct elements, instance in S3)")

# Exercise 8: involution counts in groups of order 6 are 1 (C6) and 3 (S3)
assert sorted(sum(1 for v in range(6) if G.order(v) == 2) for G in R6) == [1, 3]
# case i = 3: the six elements (1 2 3)^k (1 2)^j of S3 are distinct, and (1 2) is not a power of (1 2 3)
rho_, sig_ = cyc([[1, 2, 3]], 3), cyc([[1, 2]], 3)
pw = [e3, rho_, compose(rho_, rho_)]
assert sig_ not in pw
assert len({compose(pk, sj) for pk in pw for sj in (e3, sig_)}) == 6
# case i = 5 excluded: in an abelian group of exponent 2, {e, x, y, xy} is a subgroup of order 4 (instance in V4, C2^3)
for G in (V4, C2_3):
    for x_, y_ in combinations(range(1, G.n), 2):
        assert len({0, x_, y_, G.mul(x_, y_)}) == 4 and len(G.generate([x_, y_])) == 4
done("x.grp.classification.orders-up-to-7.08")

# Exercise 3: battery
for G in R6:
    sub3 = [Hs for Hs in G.subgroups() if len(Hs) == 3]
    assert len(sub3) == 1
assert len([Hs for Hs in S3.subgroups() if len(Hs) == 2]) == 3
for G in (S3, D4, Q8, A4, D5, D6, DIC3, S4):
    Z = set(G.centre())
    assert any(G.order(v) > 2 and v not in Z for v in range(G.n))
done("x.grp.classification.orders-up-to-7.03 (parts (a)-(c); part (d) on S3, D4, Q8, A4, D5, D6, Dic3, S4)")

# Exercise 6: in S3 a transposition conjugates a 3-cycle to its inverse, not to itself
assert compose(compose(t12, c123), t12) == compose(c123, c123)
done("x.grp.classification.orders-up-to-7.06")

# Exercise 4: in a non-cyclic group of order 6, every element outside the subgroup of order 3 has order 2
for G in R6:
    if not is_cyclic(G):
        H3 = next(Hs for Hs in G.subgroups() if len(Hs) == 3)
        assert all(G.order(v) == 2 for v in range(6) if v not in H3)
done("x.grp.classification.orders-up-to-7.04")

# Exercise 10: a normal subgroup of order 2 in a group of order 6 exists only in C6
for G in R6:
    normal2 = [Hs for Hs in G.subgroups() if len(Hs) == 2
               and all(G.mul(g, h, G.inv(g)) in Hs for g in range(6) for h in Hs)]
    assert (len(normal2) == 1) == is_cyclic(G)
done("x.grp.classification.orders-up-to-7.10")

# Exercise 12: S3 acting by conjugation on its three subgroups of order 2 is faithful
inv2 = [v for v in range(6) if S3.order(v) == 2]
assert len(inv2) == 3
ker = [g for g in range(6) if all(S3.mul(g, s, S3.inv(g)) == s for s in inv2)]
assert ker == [0]
assert len(S3.generate(inv2[:2])) == 6
done("x.grp.classification.orders-up-to-7.12")

# Exercise 13: groups generated by two distinct involutions s, t: order 2|st|; dihedral
for k in range(3, 9):
    refl = [[i, k + 2 - i] for i in range(2, k + 1) if i < k + 2 - i]
    Dk = perm_group([cyc([list(range(1, k + 1))], k), cyc(refl, k)], k)
    assert Dk.n == 2 * k
for G in (C2, V4, S3, D4, D5, D6, S4, A4, Q8, C4, C6, DIC3):
    invs = [v for v in range(G.n) if G.order(v) == 2]
    for s_, t_ in combinations(invs, 2):
        Hs = G.generate([s_, t_])
        assert len(Hs) == 2 * G.order(G.mul(s_, t_))
for n in range(1, 8):
    gens2 = [G for name, G in NINE if G.n == n
             and any(len(G.generate([s_, t_])) == G.n
                     for s_ in range(G.n) for t_ in range(G.n) if G.order(s_) == 2 and G.order(t_) == 2)]
    assert (len(gens2) > 0) == (n in (2, 4, 6)), n
done("x.grp.classification.orders-up-to-7.13")

# Exercise 9: a group of order 6 has an element of order 3
for G in R6:
    assert any(G.order(v) == 3 for v in range(6))
done("x.grp.classification.orders-up-to-7.09")

# Exercise 7: the partial table has exactly one completion among the group tables on six labelled symbols
L = ["e", "a", "b", "c", "d", "f"]
given = {("a", "a"): "b", ("c", "c"): "e", ("a", "c"): "d", ("c", "a"): "f"}
fits = [tb for tb in T6 if all(tb[L.index(u)][L.index(v)] == L.index(w) for (u, v), w in given.items())]
assert len(fits) == 1
G12 = Group(fits[0])
assert isomorphic(G12, S3)
answer = [
    "e a b c d f".split(), "a b e d f c".split(), "b e a f c d".split(),
    "c f d e b a".split(), "d c f a e b".split(), "f d c b a e".split(),
]
assert [[L[G12.t[i][j]] for j in range(6)] for i in range(6)] == answer
done("x.grp.classification.orders-up-to-7.07")

# Exercise 14: number of group tables with fixed identity: 4 (n = 4), 6 (n = 5), 80 (n = 6); (n-1)!/|Aut|
assert (len(T4), len(T5), len(T6)) == (4, 6, 80)


def aut_count(G):
    count = 0
    for f in permutations(range(1, G.n)):
        f = (0,) + f
        if all(f[G.t[x][y]] == G.t[f[x]][f[y]] for x in range(G.n) for y in range(G.n)):
            count += 1
    return count


assert [aut_count(G) for G in (C4, V4, C5, C6, S3)] == [2, 6, 4, 2, 6]
assert 6 // 2 + 6 // 6 == 4 and 24 // 4 == 6 and 120 // 2 + 120 // 6 == 80 and 720 // 6 == 120
assert 24 // 2 + 24 // 6 == 16 and 720 // 2 + 720 // 6 == 480
done("x.grp.classification.orders-up-to-7.14")

# Exercise 11: number of subgroups
assert [len(G.subgroups()) for G in (C4, V4, C6, S3)] == [3, 5, 4, 6]
done("x.grp.classification.orders-up-to-7.11")
