"""Checks of the concrete claims in 11-characteristic-subgroups.md.

Run from the cluster directory: python3 checks/characteristic_subgroups.py
Plain Python, no libraries. Permutations are tuples on the points 1..n and compose
right to left, as in the lesson: mul(p, q) applies q first, then p.

Every group is turned into a Cayley table on the indices 0..|G|-1. Automorphisms and
endomorphisms are found by brute force over the images of a generating set, so every
count below is a count of all of them, not a sample.
"""
from itertools import product

# ---------------------------------------------------------------------------
# Permutations


def ident(n):
    return tuple(range(1, n + 1))


def mul(p, q):
    """p after q: (pq)(i) = p(q(i))."""
    return tuple(p[q[i] - 1] for i in range(len(q)))


def cyc(n, *cycles):
    """The product of the given cycles on the points 1..n."""
    p = ident(n)
    for c in cycles:
        q = list(ident(n))
        for i, a in enumerate(c):
            q[a - 1] = c[(i + 1) % len(c)]
        p = mul(p, tuple(q))
    return p


def closure(gens, n):
    e = ident(n)
    elts, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in elts:
                elts.add(y)
                frontier.append(y)
    return sorted(elts)


# ---------------------------------------------------------------------------
# Groups as Cayley tables


class Group:
    def __init__(self, name, elts, mulf, e):
        self.name = name
        self.elts = list(elts)
        self.index = {x: i for i, x in enumerate(self.elts)}
        self.n = len(self.elts)
        self.t = [[self.index[mulf(a, b)] for b in self.elts] for a in self.elts]
        self.e = self.index[e]
        self.inv = [next(j for j in range(self.n) if self.t[i][j] == self.e) for i in range(self.n)]
        self.gens = self._generators()
        self._subs = None

    @classmethod
    def perm(cls, name, n, gens):
        return cls(name, closure(gens, n), mul, ident(n))

    def el(self, x):
        return self.index[x]

    def m(self, *xs):
        out = self.e
        for x in xs:
            out = self.t[out][x]
        return out

    def power(self, x, k):
        out = self.e
        for _ in range(k % self.order(x) if self.order(x) else k):
            out = self.t[out][x]
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.t[y][x], k + 1
        return k

    def gen(self, xs):
        s, frontier = {self.e}, [self.e]
        xs = list(xs)
        while frontier:
            y = frontier.pop()
            for x in xs:
                z = self.t[x][y]
                if z not in s:
                    s.add(z)
                    frontier.append(z)
        return frozenset(s)

    def _generators(self):
        gens, cur = [], frozenset([self.e])
        while len(cur) < self.n:
            best = max((x for x in range(self.n) if x not in cur), key=lambda x: (len(self.gen(gens + [x])), -x))
            gens.append(best)
            cur = self.gen(gens)
        return gens

    def subgroups(self):
        if self._subs is None:
            subs = {self.gen([x]) for x in range(self.n)}
            changed = True
            while changed:
                changed = False
                for a in list(subs):
                    for b in list(subs):
                        c = self.gen(a | b)
                        if c not in subs:
                            subs.add(c)
                            changed = True
            self._subs = sorted(subs, key=lambda s: (len(s), sorted(s)))
        return self._subs

    def conj(self, g, x):
        return self.m(g, x, self.inv[g])

    def is_normal(self, h, within=None):
        within = range(self.n) if within is None else within
        return all(self.conj(g, x) in h for g in within for x in h)

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.t[z][g] == self.t[g][z] for g in range(self.n)))

    def centraliser(self, h):
        return frozenset(g for g in range(self.n) if all(self.t[g][x] == self.t[x][g] for x in h))

    def normaliser(self, h):
        return frozenset(g for g in range(self.n) if frozenset(self.conj(g, x) for x in h) == h)

    def is_abelian(self):
        return all(self.t[a][b] == self.t[b][a] for a in range(self.n) for b in range(self.n))


def homs(G, H):
    """All homomorphisms G -> H, each as a tuple of images indexed by the elements of G."""
    out = []
    for imgs in product(range(H.n), repeat=len(G.gens)):
        f = {G.e: H.e}
        frontier, ok = [G.e], True
        while frontier and ok:
            x = frontier.pop()
            for g, a in zip(G.gens, imgs):
                y, v = G.t[g][x], H.t[a][f[x]]
                if y in f:
                    if f[y] != v:
                        ok = False
                        break
                else:
                    f[y] = v
                    frontier.append(y)
        if not ok:
            continue
        f = tuple(f[i] for i in range(G.n))
        if all(f[G.t[a][b]] == H.t[f[a]][f[b]] for a in range(G.n) for b in range(G.n)):
            out.append(f)
    return out


def ends(G):
    if not hasattr(G, "_ends"):
        G._ends = homs(G, G)
        G._auts = [f for f in G._ends if len(set(f)) == G.n]
    return G._ends


def auts(G):
    ends(G)
    return G._auts


def image(f, s):
    return frozenset(f[x] for x in s)


def characteristic(G, h):
    return all(image(f, h) <= h for f in auts(G))


def fully_invariant(G, h):
    return all(image(f, h) <= h for f in ends(G))


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# The groups of order at most 12, and S_4

def cyclic(n):
    return Group.perm(f"C{n}", n, [cyc(n, tuple(range(1, n + 1)))])


C = {n: cyclic(n) for n in range(1, 13)}
V4 = Group.perm("V4", 4, [cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))])
S3 = Group.perm("S3", 3, [cyc(3, (1, 2, 3)), cyc(3, (1, 2))])
C2C4 = Group.perm("C2xC4", 6, [cyc(6, (1, 2)), cyc(6, (3, 4, 5, 6))])
C2C2C2 = Group.perm("C2^3", 6, [cyc(6, (1, 2)), cyc(6, (3, 4)), cyc(6, (5, 6))])
r4, s4 = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = Group.perm("D4", 4, [r4, s4])
qi, qj = cyc(8, (1, 2, 3, 4), (5, 6, 7, 8)), cyc(8, (1, 5, 3, 7), (2, 8, 4, 6))
Q8 = Group.perm("Q8", 8, [qi, qj])
C3C3 = Group.perm("C3xC3", 6, [cyc(6, (1, 2, 3)), cyc(6, (4, 5, 6))])
D5 = Group.perm("D5", 5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4))])
C2C6 = Group.perm("C2xC6", 8, [cyc(8, (1, 2)), cyc(8, (3, 4, 5, 6, 7, 8))])
A4 = Group.perm("A4", 4, [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
# C_2 x S_3: the factor C_2 on the points 1, 2 and S_3 on the points 3, 4, 5
C2S3 = Group.perm("C2xS3", 5, [cyc(5, (1, 2)), cyc(5, (3, 4, 5)), cyc(5, (3, 4))])
D6 = Group.perm("D6", 6, [cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))])
DIC3 = Group.perm("Dic3", 7, [cyc(7, (1, 2, 3)), cyc(7, (2, 3), (4, 5, 6, 7))])
S4 = Group.perm("S4", 4, [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))])

UP_TO_12 = [C[1], C[2], C[3], C[4], V4, C[5], C[6], S3, C[7], C[8], C2C4, C2C2C2, D4, Q8,
            C[9], C3C3, C[10], D5, C[11], C[12], C2C6, A4, C2S3, DIC3]


def profile(G):
    return (G.n, G.is_abelian(), tuple(sorted(G.order(x) for x in range(G.n))))


# The list has the right orders and no two of its groups are isomorphic (different
# order profiles or abelian against non-abelian); that it is complete is the
# classification of the groups of order at most 12, which the lesson cites.
assert [G.n for G in UP_TO_12] == [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 12, 12, 12]
assert len({profile(G) for G in UP_TO_12}) == len(UP_TO_12)
assert Q8.n == 8 and sum(1 for x in range(8) if Q8.order(x) == 2) == 1 and not Q8.is_abelian()
assert DIC3.n == 12 and sum(1 for x in range(12) if DIC3.order(x) == 2) == 1 and not DIC3.is_abelian()
# C_2 x S_3 is D_6: an isomorphism exists
assert any(len(set(f)) == 12 for f in homs(C2S3, D6))
print("ok model: the 24 groups of order at most 12 are pairwise non-isomorphic; C2 x S3 is isomorphic to D6")

# ---------------------------------------------------------------------------
# Names of elements used in the lesson

d = D4.el
R, S, E4 = d(r4), d(s4), D4.e
R2, R3 = D4.m(R, R), D4.m(R, R, R)
RS, R2S, R3S = D4.m(R, S), D4.m(R2, S), D4.m(R3, S)
ROT = frozenset([E4, R, R2, R3])
KLEIN1 = frozenset([E4, R2, S, R2S])
KLEIN2 = frozenset([E4, R2, RS, R3S])
ZD4 = frozenset([E4, R2])


def d4_map(img_r, img_s):
    """The endomorphism of D4 with r -> img_r, s -> img_s, if there is one."""
    for f in ends(D4):
        if f[R] == img_r and f[S] == img_s:
            return f
    return None


# --- grp.homs.pair-rotations-and-cubes -----------------------------------------
assert sorted(D4.order(x) for x in range(8)) == [1, 2, 2, 2, 2, 2, 4, 4]
assert {x for x in range(8) if D4.order(x) == 4} == {R, R3}
cyclic4 = [h for h in D4.subgroups() if len(h) == 4 and any(D4.order(x) == 4 for x in h)]
assert cyclic4 == [ROT]
assert len(auts(D4)) == 8 and all(image(f, ROT) == ROT for f in auts(D4))
cubes = frozenset(x for x in range(6) if S3.power(x, 3) == S3.e)
A3 = S3.gen([S3.el(cyc(3, (1, 2, 3)))])
assert cubes == A3 and len(A3) == 3
assert len(auts(S3)) == 6 and all(image(f, A3) == A3 for f in auts(S3))
# the subgroups of order 2 are moved: in D4 the subgroup <s>, in S3 the subgroup <(1 2)>
assert any(image(f, frozenset([E4, S])) != frozenset([E4, S]) for f in auts(D4))
T12 = S3.gen([S3.el(cyc(3, (1, 2)))])
assert any(image(f, T12) != T12 for f in auts(S3))
done("grp.homs.pair-rotations-and-cubes")

# --- grp.homs.centre-characteristic (the solution sets of x^m = e) ----------------
# in D4 the solutions of x^2 = e are not a subgroup; in V4, C2 x C4 and Q8 they are
sol2 = lambda G: frozenset(x for x in range(G.n) if G.power(x, 2) == G.e)
assert len(sol2(D4)) == 6 and sol2(D4) not in D4.subgroups()
assert sol2(C2C4) in C2C4.subgroups() and len(sol2(C2C4)) == 4
assert sol2(Q8) == Q8.centre() and len(sol2(Q8)) == 2
done("grp.homs.centre-characteristic")

# --- grp.homs.eg-six-small-groups ------------------------------------------------
table = {}
for G in [V4, C[4], S3, D4, Q8, A4]:
    subs = G.subgroups()
    nor = [h for h in subs if G.is_normal(h)]
    ch = [h for h in subs if characteristic(G, h)]
    fi = [h for h in subs if fully_invariant(G, h)]
    table[G.name] = (len(subs), len(nor), len(ch), len(fi), len(auts(G)), sorted(len(h) for h in ch))
    # in each of these six groups the characteristic subgroups are fully invariant, except in D4
    assert (ch == fi) == (G.name != "D4")
assert table == {
    "V4": (5, 5, 2, 2, 6, [1, 4]),
    "C4": (3, 3, 3, 3, 2, [1, 2, 4]),
    "S3": (6, 3, 3, 3, 6, [1, 3, 6]),
    "D4": (10, 6, 4, 3, 8, [1, 2, 4, 8]),
    "Q8": (6, 6, 3, 3, 24, [1, 2, 8]),
    "A4": (10, 3, 3, 3, 24, [1, 4, 12]),
}, table
# the characteristic subgroups of D4 are 1, Z(D4) = <r^2>, <r>, D4; the fully invariant ones are 1, Z, D4
assert set(h for h in D4.subgroups() if characteristic(D4, h)) == {frozenset([E4]), ZD4, ROT, frozenset(range(8))}
assert set(h for h in D4.subgroups() if fully_invariant(D4, h)) == {frozenset([E4]), ZD4, frozenset(range(8))}
assert D4.centre() == ZD4
# A4: the characteristic subgroups are 1, V, A4, where V is the subgroup of double transpositions
VA4 = frozenset(x for x in range(12) if A4.power(x, 2) == A4.e)
assert len(VA4) == 4 and VA4 in A4.subgroups()
assert set(h for h in A4.subgroups() if characteristic(A4, h)) == {frozenset([A4.e]), VA4, frozenset(range(12))}
assert [h for h in A4.subgroups() if len(h) == 4] == [VA4]
done("grp.homs.eg-six-small-groups")

# --- grp.homs.eg-dihedral-and-quaternion ----------------------------------------
f = d4_map(R, RS)
assert f is not None and len(set(f)) == 8
assert image(f, KLEIN1) == KLEIN2 and image(f, KLEIN2) == KLEIN1 and image(f, ROT) == ROT
assert D4.is_normal(KLEIN1) and D4.is_normal(KLEIN2)
qn = Q8.el
I, J = qn(qi), qn(qj)
K = Q8.m(I, J)
MINUS = Q8.m(I, I)
assert Q8.order(I) == Q8.order(J) == Q8.order(K) == 4 and Q8.m(J, J) == MINUS == Q8.m(K, K)
assert Q8.centre() == frozenset([Q8.e, MINUS])
cyc4 = [Q8.gen([x]) for x in (I, J, K)]
assert len(set(cyc4)) == 3 and all(Q8.is_normal(h) for h in cyc4)
assert all(len(h) == 4 for h in Q8.subgroups() if len(h) == 4) and len([h for h in Q8.subgroups() if len(h) == 4]) == 3
# the automorphism i -> j, j -> k: it carries k = ij to ki = j... check it permutes the three subgroups in a 3-cycle
rot = [f for f in auts(Q8) if f[I] == J and f[J] == K]
assert len(rot) == 1
f = rot[0]
assert f[K] == I
assert image(f, cyc4[0]) == cyc4[1] and image(f, cyc4[1]) == cyc4[2] and image(f, cyc4[2]) == cyc4[0]
assert len(auts(Q8)) == 24
done("grp.homs.eg-dihedral-and-quaternion")

# --- grp.homs.eg-alternating-four -----------------------------------------------
a = A4.el
c123 = a(cyc(4, (1, 2, 3)))
x1, x2, x3 = a(cyc(4, (1, 2), (3, 4))), a(cyc(4, (1, 3), (2, 4))), a(cyc(4, (1, 4), (2, 3)))
assert VA4 == frozenset([A4.e, x1, x2, x3])
assert A4.conj(c123, x1) == x3 and A4.conj(c123, x3) == x2 and A4.conj(c123, x2) == x1
Kx = frozenset([A4.e, x1])
assert A4.is_normal(Kx, within=VA4) and not A4.is_normal(Kx)
assert A4.centraliser(VA4) == VA4 and A4.normaliser(VA4) == frozenset(range(12))
assert len(auts(V4)) == 6
done("grp.homs.eg-alternating-four")

# --- grp.homs.false-normal-is-characteristic ------------------------------------
for G in UP_TO_12:
    if G.n < 4:
        assert all(characteristic(G, h) for h in G.subgroups())
v = V4.el
y1, y2, y3 = v(cyc(4, (1, 2), (3, 4))), v(cyc(4, (1, 3), (2, 4))), v(cyc(4, (1, 4), (2, 3)))
swap = [f for f in auts(V4) if f[y1] == y2 and f[y2] == y1]
assert len(swap) == 1 and swap[0][y3] == y3
assert V4.is_normal(frozenset([V4.e, y1])) and image(swap[0], frozenset([V4.e, y1])) == frozenset([V4.e, y2])
assert all(characteristic(C[4], h) for h in C[4].subgroups())
done("grp.homs.false-normal-is-characteristic")

# --- grp.homs.false-normal-in-characteristic ------------------------------------
witness_orders = set()
for G in UP_TO_12:
    chars = [h for h in G.subgroups() if characteristic(G, h)]
    for h in chars:
        for k in G.subgroups():
            if k <= h and G.is_normal(k, within=h) and not G.is_normal(k):
                witness_orders.add((G.n, G.name))
assert min(witness_orders)[0] == 12 and ("A4" in {nm for _, nm in witness_orders})
done("grp.homs.false-normal-in-characteristic")

# --- grp.homs.false-invariant-means-fixed ---------------------------------------
# finite case: an automorphism is injective, so f(H) has |H| elements; checked on all subgroups
# and automorphisms of the groups of order at most 12
for G in UP_TO_12:
    for f in auts(G):
        for h in G.subgroups():
            if image(f, h) <= h:
                assert image(f, h) == h
done("grp.homs.false-invariant-means-fixed")

# --- grp.homs.false-characteristic-is-fully-invariant ----------------------------
first = [G for G in UP_TO_12 if any(characteristic(G, h) and not fully_invariant(G, h) for h in G.subgroups())]
assert all(G.n >= 8 for G in first)
assert [G.name for G in first if G.n == 8] == ["D4"]
f = d4_map(S, S)
assert f is not None
assert image(f, ROT) == frozenset([E4, S]) and not image(f, ROT) <= ROT
assert {x for x in range(8) if f[x] == E4} == frozenset([E4, R2, RS, R3S]) == KLEIN2
done("grp.homs.false-characteristic-is-fully-invariant")

# --- grp.homs.false-centre-fully-invariant --------------------------------------
bad = [G for G in UP_TO_12 if not fully_invariant(G, G.centre())]
assert [G.name for G in bad] == ["C2xS3"]
c2s3 = C2S3.el
t = c2s3(cyc(5, (1, 2)))
tau = c2s3(cyc(5, (3, 4)))
assert C2S3.centre() == frozenset([C2S3.e, t])
# the endomorphism: project onto the factor C_2, then send its generator to (1 2) in S_3 (here (3 4))
proj = [f for f in ends(C2S3) if f[t] == tau and all(f[x] == C2S3.e for x in C2S3.gen([c2s3(cyc(5, (3, 4, 5))), c2s3(cyc(5, (3, 4)))]))]
assert len(proj) == 1 and proj[0][t] not in C2S3.centre()
# the centre is invariant under every automorphism and every surjective endomorphism
assert all(image(f, C2S3.centre()) <= C2S3.centre() for f in ends(C2S3) if len(set(f)) == 12)
done("grp.homs.false-centre-fully-invariant")

# --- grp.homs.false-coprime-without-normal ---------------------------------------
assert len(T12) == 2 and 6 // len(T12) == 3 and not S3.is_normal(T12)
assert len([h for h in S3.subgroups() if len(h) == 2]) == 3
done("grp.homs.false-coprime-without-normal")

# --- grp.homs.false-n-over-c-is-aut -----------------------------------------------
full = frozenset(range(4))
assert V4.normaliser(full) == full and V4.centraliser(full) == full and len(auts(V4)) == 6
done("grp.homs.false-n-over-c-is-aut")

# --- grp.homs.normal-hall-characteristic, on all groups of order at most 12 -----
from math import gcd
for G in UP_TO_12:
    for h in G.subgroups():
        if G.is_normal(h) and gcd(len(h), G.n // len(h)) == 1:
            assert h == frozenset(x for x in range(G.n) if G.power(x, len(h)) == G.e)
            assert all(k <= h for k in G.subgroups() if len(h) % len(k) == 0)
            assert characteristic(G, h) and fully_invariant(G, h)
print("ok instances: grp.homs.normal-hall-characteristic and Exercise 13 on all groups of order at most 12")

# --- x.grp.homs.characteristic-subgroups.01 ----------------------------------------
c = C2C4.el
ga, gb = c(cyc(6, (1, 2))), c(cyc(6, (3, 4, 5, 6)))
subs = C2C4.subgroups()
assert len(subs) == 8
ch = {h for h in subs if characteristic(C2C4, h)}
B2 = frozenset([C2C4.e, C2C4.m(gb, gb)])
OMEGA = C2C4.gen([ga, C2C4.m(gb, gb)])
assert ch == {frozenset([C2C4.e]), B2, OMEGA, frozenset(range(8))}
assert ch == {h for h in subs if fully_invariant(C2C4, h)}
assert OMEGA == sol2(C2C4) and B2 == frozenset(C2C4.power(x, 2) for x in range(8))
assert len(auts(C2C4)) == 8
f = [f for f in auts(C2C4) if f[ga] == ga and f[gb] == C2C4.m(ga, gb)]
assert len(f) == 1 and image(f[0], C2C4.gen([gb])) == C2C4.gen([C2C4.m(ga, gb)])
f = [f for f in auts(C2C4) if f[ga] == C2C4.m(ga, gb, gb) and f[gb] == gb]
assert len(f) == 1 and image(f[0], frozenset([C2C4.e, ga])) == frozenset([C2C4.e, C2C4.m(ga, gb, gb)])
done("x.grp.homs.characteristic-subgroups.01")

# --- x.grp.homs.characteristic-subgroups.03 ----------------------------------------
# Z(D4) is characteristic in D4 but not in the Klein subgroup K = {e, r^2, s, r^2 s}
Kg = Group("K", sorted(KLEIN1), lambda x, y: D4.t[x][y], E4)
zk = frozenset(Kg.el(x) for x in ZD4)
assert characteristic(D4, ZD4) and not characteristic(Kg, zk)
done("x.grp.homs.characteristic-subgroups.03")

# --- x.grp.homs.characteristic-subgroups.04 ----------------------------------------
def squares_subgroup(G):
    return G.gen([G.m(x, x) for x in range(G.n)])


S5 = Group.perm("S5", 5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (1, 2))])
for G, n in ((S3, 3), (S4, 4), (S5, 5)):
    even = frozenset(i for i, p in enumerate(G.elts) if sum(1 for a in range(n) for b in range(a + 1, n) if p[a] > p[b]) % 2 == 0)
    assert squares_subgroup(G) == even and len(even) * 2 == G.n
assert cyc(3, (1, 3, 2)) == mul(cyc(3, (1, 2, 3)), cyc(3, (1, 2, 3)))
assert squares_subgroup(C[2]) == frozenset([C[2].e])
print("ok instances: x.grp.homs.characteristic-subgroups.04 for n = 3, 4, 5")

# --- x.grp.homs.characteristic-subgroups.08 ----------------------------------------
s = S4.el
Vs4 = frozenset(x for x in range(24) if S4.power(x, 2) == S4.e and S4.elts[x] in
                (ident(4), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))))
assert len(Vs4) == 4 and S4.is_normal(Vs4) and S4.centraliser(Vs4) == Vs4
H4 = S4.gen([s(cyc(4, (1, 2, 3, 4)))])
N4, C4c = S4.normaliser(H4), S4.centraliser(H4)
assert len(N4) == 8 and C4c == H4 and s(cyc(4, (1, 3))) in N4
assert {S4.elts[x] for x in N4} == set(D4.elts)
H3 = S4.gen([s(cyc(4, (1, 2, 3)))])
N3, C3c = S4.normaliser(H3), S4.centraliser(H3)
assert len(N3) == 6 and C3c == H3 and all(S4.elts[x][3] == 4 for x in N3)
done("x.grp.homs.characteristic-subgroups.08")

# --- x.grp.homs.characteristic-subgroups.09 ----------------------------------------
assert S3.is_normal(A3) and len(A3) == 3 and S3.centre() == frozenset([S3.e])
assert S3.centraliser(A3) == A3
done("x.grp.homs.characteristic-subgroups.09")

# --- x.grp.homs.characteristic-subgroups.15 ----------------------------------------
def power_subgroup(G, k):
    return G.gen([G.power(x, k) for x in range(G.n)])


Q8C = Q8.centre()
got = {
    ("S3", 2): len(power_subgroup(S3, 2)), ("S3", 3): len(power_subgroup(S3, 3)),
    ("D4", 2): len(power_subgroup(D4, 2)), ("D4", 4): len(power_subgroup(D4, 4)),
    ("Q8", 2): len(power_subgroup(Q8, 2)),
    ("A4", 2): len(power_subgroup(A4, 2)), ("A4", 3): len(power_subgroup(A4, 3)),
    ("S4", 2): len(power_subgroup(S4, 2)), ("S4", 3): len(power_subgroup(S4, 3)),
}
assert got == {("S3", 2): 3, ("S3", 3): 6, ("D4", 2): 2, ("D4", 4): 1, ("Q8", 2): 2,
               ("A4", 2): 12, ("A4", 3): 4, ("S4", 2): 12, ("S4", 3): 24}, got
assert power_subgroup(D4, 2) == ZD4 and power_subgroup(Q8, 2) == Q8C and power_subgroup(A4, 3) == VA4
# G^n is fully invariant, and G/G^n has exponent dividing n; on every group of order at most 12 and n <= 6
for G in UP_TO_12 + [S4]:
    for k in range(1, 7):
        P = power_subgroup(G, k)
        assert G.is_normal(P) and fully_invariant(G, P) if G.n <= 12 else G.is_normal(P)
        assert all(G.power(x, k) in P for x in range(G.n))
        # smallest normal subgroup with quotient of exponent dividing k
        for h in G.subgroups():
            if G.is_normal(h) and all(G.power(x, k) in h for x in range(G.n)):
                assert P <= h
done("x.grp.homs.characteristic-subgroups.15")

# --- grp.homs.fully-invariant-subgroup: the derived subgroup, on all groups of order at most 12
for G in UP_TO_12:
    comm = G.gen([G.m(x, y, G.inv[x], G.inv[y]) for x in range(G.n) for y in range(G.n)])
    assert fully_invariant(G, comm)
print("ok instances: the derived subgroup is fully invariant in every group of order at most 12")
