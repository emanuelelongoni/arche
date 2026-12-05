"""Checks of the concrete claims in 09-normal-calculus.md.

Run from anywhere: python3 checks/normal_calculus.py
Plain Python. A finite group is given by generators and a product function; its
elements are found by closing up. Permutations are tuples p with p[i] the image of i,
on points numbered from 0 here and from 1 in the lesson; they compose right to left,
as in the lesson: pmul(p, q) applies q first. Every product of permutations written
in the lesson is recomputed here. Quaternions are 4-tuples (a, b, c, d) = a + bi + cj + dk.
"""
from itertools import product


def done(unit):
    print("ok", unit)


# --- generic finite groups --------------------------------------------------------
class Grp:
    def __init__(self, name, gens, op, e):
        self.name, self.op, self.e = name, op, e
        self.els = self.gen(gens)
        self._inv = {x: next(y for y in self.els if op(x, y) == e) for x in self.els}

    def gen(self, gens):
        S, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.op(g, x)
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return frozenset(S)

    def inv(self, x):
        return self._inv[x]

    def conj(self, g, x):
        return self.op(self.op(g, x), self.inv(g))

    def conj_set(self, g, X):
        return frozenset(self.conj(g, x) for x in X)

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.op(x, y), k + 1
        return k

    def subgroups(self):
        """All subgroups: start from the cyclic ones and add joins of pairs until
        nothing new appears; every subgroup is a finite join of cyclic subgroups."""
        if not hasattr(self, "_subs"):
            subs = {self.gen([g]) for g in self.els}
            changed = True
            while changed:
                changed = False
                cur = list(subs)
                for A in cur:
                    for B in cur:
                        C = self.gen(list(A | B))
                        if C not in subs:
                            subs.add(C)
                            changed = True
            self._subs = subs
        return self._subs

    def normal(self, N, G=None):
        G = self.els if G is None else G
        return all(self.conj(g, n) in N for g in G for n in N)

    def normals(self):
        return [N for N in self.subgroups() if self.normal(N)]

    def prod(self, *sets):
        out = frozenset([self.e])
        for S in sets:
            out = frozenset(self.op(a, b) for a in out for b in S)
        return out

    def abelian(self, X=None):
        X = self.els if X is None else X
        return all(self.op(a, b) == self.op(b, a) for a in X for b in X)

    def is_subgroup(self, X):
        return self.e in X and all(self.op(a, self.inv(b)) in X for a in X for b in X)

    def permutable(self, H):
        return all(self.prod(H, K) == self.prod(K, H) for K in self.subgroups())

    def normality_transitive(self):
        subs = self.subgroups()
        return all(self.normal(K) for N in self.normals() for K in subs if K <= N and self.normal(K, N))

    def dedekind(self):
        return all(self.normal(H) for H in self.subgroups())


def pmul(p, q):
    return tuple(p[i] for i in q)


def cyc(n, *cycles):
    """Permutation of {0..n-1} from cycles written with points 1..n."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def perm_grp(name, gens):
    return Grp(name, gens, pmul, tuple(range(len(gens[0]))))


def dihedral(n):
    """D_n on the corners 0..n-1 of an n-gon: r turns, s reflects."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return perm_grp(f"D{n}", [r, s]), r, s


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, I, J, K_ = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
MINUS = lambda q: tuple(-t for t in q)
Q8 = Grp("Q8", [I, J], qmul, ONE)


def q8_times_cyclic(n):
    op = lambda x, y: (qmul(x[0], y[0]), (x[1] + y[1]) % n)
    return Grp(f"Q8xC{n}", [(I, 0), (J, 0), (ONE, 1 % n)], op, (ONE, 0))


def dic3op(x, y):  # x = (i, j) stands for a^i y^j with a of order 3, y of order 4, y a y^-1 = a^-1
    return ((x[0] + (-1) ** x[1] * y[0]) % 3, (x[1] + y[1]) % 4)


Dic3 = Grp("Dic3", [(1, 0), (0, 1)], dic3op, (0, 0))


def m16op(x, y):  # (u, v) is the map t -> u t + v of Z/8; m16op(x, y) applies y first
    return ((x[0] * y[0]) % 8, (x[0] * y[1] + x[1]) % 8)


M16 = Grp("M16", [(1, 1), (5, 0)], m16op, (1, 0))

S3 = perm_grp("S3", [cyc(3, (1, 2)), cyc(3, (1, 2, 3))])
S4 = perm_grp("S4", [cyc(4, (1, 2)), cyc(4, (1, 2, 3, 4))])
A4 = perm_grp("A4", [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
E4 = cyc(4)
V4 = frozenset([E4, cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))])
assert V4 <= A4.els and A4.is_subgroup(V4)

# D_4 with the labels of the lesson: r = (1 2 3 4), s = (2 4).
D4 = perm_grp("D4", [cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))])
r, s = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
r2, r3 = pmul(r, r), pmul(r, pmul(r, r))
assert r2 == cyc(4, (1, 3), (2, 4)) and pmul(r2, s) == cyc(4, (1, 3))
assert pmul(r, s) == cyc(4, (1, 2), (3, 4)) and pmul(r3, s) == cyc(4, (1, 4), (2, 3))
R = frozenset([E4, r, r2, r3])
Vs = frozenset([E4, r2, s, pmul(r2, s)])
Vr = frozenset([E4, r2, pmul(r, s), pmul(r3, s)])
Z4 = frozenset([E4, r2])
Ks = D4.gen([s])

# D_6 abstractly: r of order 6, s a reflection.
D6, r6, s6 = dihedral(6)

def _pow(G, x, k):
    y = G.e
    for _ in range(k % G.order(x)):
        y = G.op(x, y)
    return y


def rp(k):
    return _pow(D6, r6, k)


D6R = D6.gen([r6])
D6A = D6.gen([rp(3)])
D6B = D6.gen([rp(2)])
D6P = D6.gen([rp(2), s6])
D6P2 = D6.gen([rp(2), D6.op(r6, s6)])
D6V = D6.gen([rp(3), s6])

St4 = frozenset(p for p in S4.els if p[3] == 3)

# --- the pair ---------------------------------------------------------------------
assert D4.normal(Ks, Vs) and D4.normal(Vs) and not D4.normal(Ks)
assert D4.conj(r, s) == pmul(r2, s) == cyc(4, (1, 3)) and pmul(r2, s) not in Ks
Kd = frozenset([E4, cyc(4, (1, 2), (3, 4))])
assert A4.normal(Kd, V4) and A4.normal(V4) and not A4.normal(Kd)
assert A4.conj(cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))) == cyc(4, (1, 4), (2, 3))
assert D4.abelian(Vs) and A4.abelian(V4)
done("grp.cosets.pair-reflection-in-d4-and-double-transposition-in-a4")

# --- instances of the theorems (not the mark `script`) ----------------------------
for G in [S3, D4, Q8, A4, S4, D6]:
    NS = G.normals()
    for N in NS:
        for M in NS:
            assert G.normal(N & M)
            assert G.prod(N, M) == G.prod(M, N) and G.normal(G.prod(N, M))
            for L in NS:
                if N <= L:
                    assert G.prod(N, M & L) == G.prod(N, M) & L
        for H in G.subgroups():
            HN = G.prod(H, N)
            assert HN == G.prod(N, H) and G.is_subgroup(HN)
            assert G.normal(N, HN) and G.normal(H & N, H)
            assert len(HN) * len(H & N) == len(H) * len(N)
    for N in NS:
        for M in NS:
            if len(N & M) == 1:
                assert all(G.op(n, m) == G.op(m, n) for n in N for m in M)
    for N in NS:
        for H in G.subgroups():
            if N <= H:
                assert G.normal(N, H)
    for N in NS:
        if any(G.gen([x]) == N for x in N):
            assert all(G.normal(C) for C in G.subgroups() if C <= N)
print("instances: intersections, products, joins, HN, modular identity, relative normality, cyclic normal")

# --- examples ---------------------------------------------------------------------
H12 = S4.gen([cyc(4, (1, 2))])
HN = S4.prod(H12, V4)
assert len(H12 & V4) == 1 and len(HN) == 8
assert pmul(cyc(4, (1, 2)), cyc(4, (1, 2), (3, 4))) == cyc(4, (3, 4))
assert pmul(cyc(4, (1, 2)), cyc(4, (1, 3), (2, 4))) == cyc(4, (1, 3, 2, 4))
assert pmul(cyc(4, (1, 2)), cyc(4, (1, 4), (2, 3))) == cyc(4, (1, 4, 2, 3))
assert HN == frozenset(V4 | {cyc(4, (1, 2)), cyc(4, (3, 4)), cyc(4, (1, 3, 2, 4)), cyc(4, (1, 4, 2, 3))})
rho = cyc(4, (1, 3, 2, 4))
assert pmul(rho, rho) == cyc(4, (1, 2), (3, 4)) and S4.order(rho) == 4
assert S4.gen([rho, cyc(4, (1, 2))]) == HN
assert S4.conj(rho, cyc(4, (1, 2))) == cyc(4, (3, 4))
assert S4.normal(V4, HN) and not S4.normal(H12, HN) and not S4.normal(HN)
three = {S4.prod(S4.gen([t]), V4) for t in [cyc(4, (1, 2)), cyc(4, (1, 3)), cyc(4, (1, 4))]}
assert len(three) == 3 and all(len(X) == 8 for X in three)
assert {X for X in S4.subgroups() if len(X) == 8} == three
assert S4.prod(S4.gen([cyc(4, (3, 4))]), V4) == HN
done("grp.cosets.eg-hn-in-s4")

G30 = perm_grp("C3xD5", [cyc(8, (1, 2, 3)), cyc(8, (4, 5, 6, 7, 8)), cyc(8, (4, 8), (5, 7))])
P3, Q5 = G30.gen([cyc(8, (1, 2, 3))]), G30.gen([cyc(8, (4, 5, 6, 7, 8))])
assert len(G30.els) == 30 and not G30.abelian()
assert G30.normal(P3) and G30.normal(Q5) and len(P3 & Q5) == 1
x15 = pmul(cyc(8, (1, 2, 3)), cyc(8, (4, 5, 6, 7, 8)))
assert G30.order(x15) == 15
assert G30.conj(cyc(8, (4, 8), (5, 7)), cyc(8, (4, 5, 6, 7, 8))) == cyc(8, (4, 8, 7, 6, 5))
done("grp.cosets.eg-element-of-order-fifteen")

assert D4.normal(R) and D4.normal(Vs) and D4.abelian(R) and D4.abelian(Vs)
assert R & Vs == Z4 and D4.prod(R, Vs) == D4.els and not D4.abelian()
assert pmul(r, s) != pmul(s, r)
done("grp.cosets.eg-d4-product-of-normal-abelian")

assert set(D4.normals()) == {frozenset([E4]), Z4, R, Vs, Vr, D4.els}
QZ = frozenset([ONE, MINUS(ONE)])
QI, QJ, QK = Q8.gen([I]), Q8.gen([J]), Q8.gen([K_])
assert set(Q8.normals()) == {frozenset([ONE]), QZ, QI, QJ, QK, Q8.els} and len(Q8.subgroups()) == 6
assert set(S4.normals()) == {frozenset([E4]), V4, A4.els, S4.els}
for X in [R, Vs, Vr]:
    assert Z4 < X
for X in [QI, QJ, QK]:
    assert QZ < X
assert D4.prod(Vs, Vr) == D4.els and R & D4.prod(Vs, Vr) == R
assert D4.prod(R & Vs, R & Vr) == Z4
done("grp.cosets.eg-normal-subgroup-lattices")

# --- false statements -------------------------------------------------------------
# normality is transitive: D_4 witness above; no group of order < 8 (abelian, or S_3).
assert S3.normality_transitive()
for n in [1, 2, 3, 4, 5, 6, 7]:
    C = perm_grp(f"C{n}", [tuple((i + 1) % n for i in range(n))])
    assert C.abelian() and C.normality_transitive()
C2xC2 = perm_grp("V4", [cyc(4, (1, 2)), cyc(4, (3, 4))])
assert C2xC2.abelian() and C2xC2.normality_transitive()
assert set(S3.normals()) == {frozenset([cyc(3)]), S3.gen([cyc(3, (1, 2, 3))]), S3.els}
assert Q8.normality_transitive()
done("grp.cosets.false-normality-transitive")

t12, c123 = cyc(3, (1, 2)), cyc(3, (1, 2, 3))
A3 = S3.gen([c123])
assert len(S3.gen([t12]) & A3) == 1
assert pmul(t12, c123) == cyc(3, (2, 3)) and pmul(c123, t12) == cyc(3, (1, 3))
assert S3.conj(t12, c123) == cyc(3, (1, 3, 2))
assert pmul(S3.conj(t12, c123), S3.inv(c123)) == c123
assert S3.conj(c123, t12) == cyc(3, (2, 3)) and pmul(t12, cyc(3, (2, 3))) == c123
assert pmul(pmul(t12, c123), pmul(S3.inv(t12), S3.inv(c123))) == c123
assert S3.normal(A3) and not S3.normal(S3.gen([t12]))
done("grp.cosets.false-disjoint-subgroups-commute")

assert not S3.normal(S3.gen([t12]) & S3.els)
c1234 = cyc(4, (1, 2, 3, 4))
X = S4.gen([c1234]) & A4.els
assert X == frozenset([E4, cyc(4, (1, 3), (2, 4))]) and not S4.normal(X) and S4.normal(A4.els)
assert D4.normal(Vs) and Ks & Vs == Ks and not D4.normal(Ks)
done("grp.cosets.false-intersection-with-normal-is-normal")

a, b = (1, 1), (5, 0)
assert len(M16.els) == 16 and M16.order(a) == 8 and M16.order(b) == 2
assert M16.conj(b, a) == _pow(M16, a, 5)
B = M16.gen([b])
assert M16.conj(a, b) == M16.op(_pow(M16, a, 4), b) == (5, 4)
assert not M16.normal(B) and M16.permutable(B)
# the lemma used in the text: for H = {e, h}, H permutes with X iff h in X or h normalises X
for X in M16.subgroups():
    perm = M16.prod(B, X) == M16.prod(X, B)
    assert perm == (b in X or M16.conj_set(b, X) == X)
    assert b in X or M16.conj_set(b, X) == X
# every element is a^i b^j, (a^i b)^2 = a^(6i)
for i in range(8):
    x = M16.op(_pow(M16, a, i), b)
    assert M16.op(x, x) == _pow(M16, a, 6 * i)
assert len({M16.op(_pow(M16, a, i), _pow(M16, b, j)) for i in range(8) for j in range(2)}) == 16
# any two subgroups of M_16 permute
assert all(M16.prod(X, Y) == M16.prod(Y, X) for X in M16.subgroups() for Y in M16.subgroups())
# no witness of order < 16: the non-abelian groups of order < 16
smalls = [S3, D4, Q8, dihedral(5)[0], A4, D6, Dic3, dihedral(7)[0]]
orders = [len(G.els) for G in smalls]
assert orders == [6, 8, 8, 10, 12, 12, 12, 14] and not any(G.abelian() for G in smalls)
for G in smalls:
    assert all(G.normal(H) for H in G.subgroups() if G.permutable(H)), G.name
# the three groups of order 12 in the list are pairwise non-isomorphic (element orders)
sig = lambda G: sorted(G.order(x) for x in G.els)
assert len({tuple(sig(G)) for G in [A4, D6, Dic3]}) == 3 and sig(D4) != sig(Q8)
done("grp.cosets.false-permutable-is-normal")

Ks2 = D4.gen([pmul(r2, s)])
assert pmul(s, r2) == pmul(r2, s)
assert D4.prod(Ks, Ks2) == Vs and D4.normal(Vs) and len(D4.els) // len(Vs) == 2
assert not D4.normal(Ks) and not D4.normal(Ks2)
for Hx in S3.subgroups():
    for Kx in S3.subgroups():
        P = S3.prod(Hx, Kx)
        if S3.is_subgroup(P) and S3.normal(P):
            assert S3.normal(Hx) or S3.normal(Kx)
order2 = [X for X in S3.subgroups() if len(X) == 2]
assert len(order2) == 3 and not any(S3.normal(X) for X in order2)
assert {X for X in S3.subgroups() if not S3.normal(X)} == set(order2)
for Hx in order2:
    assert S3.prod(Hx, Hx) == Hx
    for Kx in order2:
        if Kx != Hx:
            assert len(Hx & Kx) == 1 and len(S3.prod(Hx, Kx)) == 4 and 6 % 4 != 0
assert set(order2) == {S3.gen([cyc(3, (1, 2))]), S3.gen([cyc(3, (1, 3))]), S3.gen([cyc(3, (2, 3))])}
assert [X for X in S3.subgroups() if len(X) == 3] == [S3.gen([cyc(3, (1, 2, 3))])]
assert sorted(len(X) for X in S3.subgroups()) == [1, 2, 2, 2, 3, 6]
# the witness with HK = G in S_4: the square group D and the stabiliser S of 4
Dw = S4.gen([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))])
assert len(Dw) == 8 and len(St4) == 6 and S4.prod(Dw, St4) == S4.els
assert not S4.normal(Dw) and not S4.normal(St4)
assert sorted(len(N) for N in S4.normals()) == [1, 4, 12, 24]
done("grp.cosets.false-normal-product-has-normal-factor")

# maximal subgroups that permute with their conjugates are normal (instances)
for G in smalls + [S4, M16]:
    subs = G.subgroups()
    maxs = [M for M in subs if M != G.els and not any(M < X < G.els for X in subs)]
    for M in maxs:
        if all(G.prod(M, G.conj_set(g, M)) == G.prod(G.conj_set(g, M), M) for g in G.els):
            assert G.normal(M)
    for Hx in subs:
        if Hx != G.els:
            assert all(G.prod(Hx, G.conj_set(g, Hx)) != G.els for g in G.els)
print("instances: maximal permutable subgroups are normal; G is never H gHg^-1 for proper H")

# Dedekind: Q_8 is Hamiltonian; S_3 (the only non-abelian group of order < 8) is not Dedekind.
assert Q8.dedekind() and not Q8.abelian() and not S3.dedekind()
assert qmul(I, J) == K_ and qmul(J, I) == MINUS(K_)
done("grp.cosets.dedekind-group")

# --- exercises --------------------------------------------------------------------
# remark after the theorem on permuting subgroups (not marked script: a theorem unit)
Dsq = S4.gen([c1234, cyc(4, (1, 3))])
assert len(Dsq) == 8 and S4.prod(Dsq, St4) == S4.prod(St4, Dsq) == S4.els
assert S4.prod([c1234], St4) == frozenset(p for p in S4.els if p[3] == 0)
assert S4.prod(St4, [c1234]) == frozenset(p for p in S4.els if p[2] == 3)
assert S4.conj(cyc(4, (1, 2)), cyc(4, (1, 3))) == cyc(4, (2, 3)) and cyc(4, (2, 3)) not in Dsq
assert S4.prod([cyc(4, (1, 2))], Dsq) != S4.prod(Dsq, [cyc(4, (1, 2))])
assert all(S4.normal(Hx) for Hx in S4.subgroups() if S4.permutable(Hx))
print("instances: D and S permute in S_4 without the one-sided coset condition; permutable = normal in S_4")

# 1
H3 = A4.gen([cyc(4, (1, 2, 3))])
assert len(H3 & V4) == 1 and A4.prod(H3, V4) == A4.els
H6 = D6V
assert D6V == frozenset([D6.e, rp(3), s6, D6.op(rp(3), s6)]) and len(D6V & D6B) == 1
assert D6.normal(D6B) and D6.prod(D6V, D6B) == D6.els
H4 = S4.gen([c1234])
assert H4 & A4.els == frozenset([E4, cyc(4, (1, 3), (2, 4))]) and S4.prod(H4, A4.els) == S4.els
assert len(St4) == 6 and len(St4 & V4) == 1 and S4.prod(St4, V4) == S4.els
done("x.grp.cosets.normal-calculus.01")

# 2: (a) D_4; (c) S_3 and S_4 witnesses; (e) D_4; (f) S_4
assert not S4.normal(H12, HN) and S4.normal(V4)
done("x.grp.cosets.normal-calculus.02")

# 3: D_6
NS6 = set(D6.normals())
assert NS6 == {frozenset([D6.e]), D6A, D6B, D6R, D6P, D6P2, D6.els}
assert [len(X) for X in [D6A, D6B, D6R, D6P, D6P2]] == [2, 3, 6, 6, 6]
assert not D6A <= D6P and not D6A <= D6P2 and D6B <= D6P and D6B <= D6P2 and D6A <= D6R
assert D6.prod(D6B, D6A & D6P) == D6B == D6.prod(D6B, D6A) & D6P
assert D6.prod(D6B, D6A) == D6R and D6R & D6P == D6B
assert D6.prod(D6P, D6P2) == D6.els and D6R & D6.prod(D6P, D6P2) == D6R
assert D6.prod(D6R & D6P, D6R & D6P2) == D6B
assert D6.prod(D6A, D6P) == D6.els and D6.prod(D6A, D6B) == D6R
done("x.grp.cosets.normal-calculus.03")

# 4: chains in S_4
Kab = frozenset([E4, cyc(4, (1, 2), (3, 4))])
assert S4.normal(Kab, V4) and not S4.normal(Kab)
assert S4.conj(cyc(4, (1, 3)), cyc(4, (1, 2), (3, 4))) == cyc(4, (1, 4), (2, 3))
bad = {Kx for Nx in S4.normals() for Kx in S4.subgroups() if Kx <= Nx and S4.normal(Kx, Nx) and not S4.normal(Kx)}
assert bad == {frozenset([E4, x]) for x in V4 if x != E4}
assert set(A4.normals()) == {frozenset([E4]), V4, A4.els}
done("x.grp.cosets.normal-calculus.04")

# 5: the witness for the flawed step
assert {D4.conj(y, s) for y in Vs} == {s} and D4.conj(r, s) in Vs and D4.conj(r, s) not in Ks
done("x.grp.cosets.normal-calculus.05")

# 6: three subgroups of order 2 of S_3
T1, T2, T3 = S3.gen([cyc(3, (1, 2))]), S3.gen([cyc(3, (1, 3))]), S3.gen([cyc(3, (2, 3))])
assert S3.prod(T1, T2, T3) == S3.els and 8 % 6 != 0
t12, t13, t23 = cyc(3, (1, 2)), cyc(3, (1, 3)), cyc(3, (2, 3))
c132, c123 = cyc(3, (1, 3, 2)), cyc(3, (1, 2, 3))
assert pmul(t12, t13) == c132 and S3.prod(T1, T2) == frozenset([cyc(3), t12, t13, c132])
assert pmul(t12, t23) == c123 and pmul(t13, t23) == c132 and pmul(c132, t23) == t13
assert S3.prod(T1, T2) | frozenset(pmul(x, t23) for x in S3.prod(T1, T2)) == S3.prod(T1, T2, T3)
assert S3.prod(T1, T2) != S3.prod(T2, T1)
for G in [D4, S4, Q8, D6]:
    NS = G.normals()
    for N1 in NS:
        for N2 in NS:
            for N3 in NS:
                assert (len(N1) * len(N2) * len(N3)) % len(G.prod(N1, N2, N3)) == 0
done("x.grp.cosets.normal-calculus.06")

# 7: instance in C_15 and in the group of order 30
C15 = perm_grp("C15", [tuple((i + 1) % 15 for i in range(15))])
assert C15.abelian() and len(C15.els) == 15
assert all(G30.op(p, q) == G30.op(q, p) for p in P3 for q in Q5)
done("x.grp.cosets.normal-calculus.07")

# 11: A_4 has exactly one subgroup of order 4
assert [X for X in A4.subgroups() if len(X) == 4] == [V4]
assert all(A4.order(x) in (1, 2, 3) for x in A4.els)
done("x.grp.cosets.normal-calculus.11")

# 12
assert not D4.permutable(Ks)
srs = pmul(r, s)
assert D4.prod(Ks, D4.gen([srs])) == frozenset([E4, s, srs, pmul(s, srs)]) and pmul(s, srs) == r3
assert D4.prod(D4.gen([srs]), Ks) == frozenset([E4, s, srs, r]) and pmul(srs, s) == r
assert all(Q8.permutable(Hx) for Hx in Q8.subgroups())
done("x.grp.cosets.normal-calculus.12")

# 13: S_3 has no such factorisation; D_4 and Q_8 do
ab_norm = [N for N in S3.normals() if S3.abelian(N)]
assert all(S3.prod(N, M) != S3.els for N in ab_norm for M in ab_norm)
assert Q8.prod(QI, QJ) == Q8.els and len(QI & QJ) == 2
done("x.grp.cosets.normal-calculus.13")


# 14
def minimal_maximal(G):
    NS = [N for N in G.normals() if len(N) > 1]
    mins = {N for N in NS if not any(1 < len(M) and M < N for M in NS)}
    props = [N for N in G.normals() if N != G.els]
    maxs = {N for N in props if not any(N < M for M in props)}
    return mins, maxs


assert minimal_maximal(D4) == ({Z4}, {R, Vs, Vr})
assert minimal_maximal(Q8) == ({QZ}, {QI, QJ, QK})
assert minimal_maximal(A4) == ({V4}, {V4})
assert minimal_maximal(S4) == ({V4}, {A4.els})
assert minimal_maximal(D6) == ({D6A, D6B}, {D6R, D6P, D6P2})
done("x.grp.cosets.normal-calculus.14")

# 15(c)
St1 = S4.conj_set(cyc(4, (1, 4)), St4)
assert St1 == frozenset(p for p in S4.els if p[0] == 0)
assert len(S4.prod(St4, St1)) == 18
done("x.grp.cosets.normal-calculus.15")

# 16 and 17: Q_8 x C_n is Dedekind exactly when 4 does not divide n (n = 1..8)
for n in range(1, 9):
    G = q8_times_cyclic(n)
    assert len(G.els) == 8 * n and not G.abelian()
    assert G.dedekind() == (n % 4 != 0), n
G = q8_times_cyclic(4)
Xq = G.gen([(I, 1)])
assert G.conj((J, 0), (I, 1)) == (MINUS(I), 1) and (MINUS(I), 1) not in Xq and not G.normal(Xq)
assert len(Xq) == 4
op2 = lambda x, y: (qmul(x[0], y[0]), (x[1] + y[1]) % 2, (x[2] + y[2]) % 2)
Q8C2C2 = Grp("Q8xC2xC2", [(I, 0, 0), (J, 0, 0), (ONE, 1, 0), (ONE, 0, 1)], op2, (ONE, 0, 0))
assert len(Q8C2C2.els) == 32 and Q8C2C2.dedekind()
done("x.grp.cosets.normal-calculus.16")
done("x.grp.cosets.normal-calculus.17")

# 18: groups of order at most 12
assert [G.normality_transitive() for G in smalls[:7]] == [True, False, True, True, False, True, True]
for n in range(1, 13):
    assert perm_grp(f"C{n}", [tuple((i + 1) % n for i in range(n))]).normality_transitive()
assert set(Dic3.normals()) == {frozenset([(0, 0)]), Dic3.gen([(0, 2)]), Dic3.gen([(1, 0)]),
                               Dic3.gen([(1, 2)]), Dic3.els}
assert len([X for X in Dic3.subgroups() if len(X) == 4]) == 3
assert all(not Dic3.normal(X) for X in Dic3.subgroups() if len(X) == 4)
four = [X for X in Dic3.subgroups() if len(X) == 4]
assert all({Dic3.conj_set(g, four[0]) for g in Dic3.els} == set(four) for _ in [0])
assert all(Dic3.abelian(N) and any(Dic3.gen([x]) == N for x in N) for N in Dic3.normals() if N != Dic3.els)
assert set(dihedral(5)[0].normals()) == {frozenset([tuple(range(5))]), dihedral(5)[0].gen([dihedral(5)[1]]),
                                         dihedral(5)[0].els}
# 18(b): "every normal subgroup other than G is cyclic" covers and misses exactly as stated
def abelian_grp(*mods):
    op = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
    gens = [tuple(1 if j == i else 0 for j in range(len(mods))) for i in range(len(mods))]
    return Grp("x".join(f"C{m}" for m in mods), gens, op, tuple(0 for _ in mods))


def proper_normals_cyclic(G):
    return all(any(G.gen([x]) == N for x in N) for N in G.normals() if N != G.els)


ab = {m: abelian_grp(*m) for m in [(2, 2), (2, 4), (2, 2, 2), (3, 3), (2, 6)]}
assert [len(ab[m].els) for m in ab] == [4, 8, 8, 9, 12] and all(G.normality_transitive() for G in ab.values())
assert not any(G.gen([x]) == G.els for G in ab.values() for x in G.els)  # none is cyclic
assert [proper_normals_cyclic(ab[m]) for m in ab] == [True, False, False, True, False]
for m in [(2, 4), (2, 2, 2), (2, 6)]:
    G = ab[m]
    assert any(len(X) == 4 and all(G.order(x) <= 2 for x in X) for X in G.subgroups())
for n in range(1, 13):
    assert proper_normals_cyclic(perm_grp(f"C{n}", [tuple((i + 1) % n for i in range(n))]))
assert [proper_normals_cyclic(G) for G in [S3, dihedral(5)[0], Q8, Dic3, D6]] == [True, True, True, True, False]
assert not any(D6.gen([x]) == D6P for x in D6P) and D6.normal(D6P)
# Q_8: its proper subgroups are all normal and cyclic
assert all(Q8.normal(X) and any(Q8.gen([x]) == X for x in X) for X in Q8.subgroups() if X != Q8.els)
# what else: S_3 x C_n is a T-group exactly when 3 does not divide n (n <= 12); n = 2 gives D_6
e3 = cyc(3)
for n in range(1, 13):
    opn = lambda x, y, n=n: (pmul(x[0], y[0]), (x[1] + y[1]) % n)
    G = Grp(f"S3xC{n}", [(cyc(3, (1, 2)), 0), (c123, 0), (e3, 1 % n)], opn, (e3, 0))
    assert len(G.els) == 6 * n and G.normality_transitive() == (n % 3 != 0), n
    if n == 2:
        assert sig(G) == sig(D6) and not G.abelian()
    if n % 3 == 0:
        cp = (e3, n // 3)
        A3Cn = frozenset((p, z) for p in A3 for z in range(n))
        Kn = G.gen([G.op((c123, 0), cp)])
        assert G.order(cp) == 3 and G.is_subgroup(A3Cn) and G.abelian(A3Cn) and G.normal(A3Cn)
        assert G.normal(Kn, A3Cn) and len(Kn) == 3 and not G.normal(Kn)
        x = G.conj((cyc(3, (1, 2)), 0), G.op((c123, 0), cp))
        assert x == (cyc(3, (1, 3, 2)), n // 3) and x not in Kn
done("x.grp.cosets.normal-calculus.18")

# 19: in D_6 the two minimal normal subgroups meet trivially and commute
assert len(D6A & D6B) == 1 and all(D6.op(x, y) == D6.op(y, x) for x in D6A for y in D6B)
done("x.grp.cosets.normal-calculus.19")

# 20: D_n has transitive normality exactly when 4 does not divide n (3 <= n <= 16)
for n in range(3, 17):
    G, rn, sn = dihedral(n)
    assert G.normality_transitive() == (n % 4 != 0), n
    if n % 4 == 0:
        Nn = G.gen([_pow(G, rn, 2), sn])
        Kn = G.gen([_pow(G, rn, 4), sn])
        assert len(Nn) == n and len(Kn) == n // 2
        assert G.normal(Nn) and G.normal(Kn, Nn) and not G.normal(Kn)
        assert G.conj(rn, sn) == G.op(_pow(G, rn, 2), sn) and G.op(_pow(G, rn, 2), sn) not in Kn
done("x.grp.cosets.normal-calculus.20")

# 21
assert S4.normal(V4) and S4.abelian(V4) and not S4.normal(Kab)
done("x.grp.cosets.normal-calculus.21")
