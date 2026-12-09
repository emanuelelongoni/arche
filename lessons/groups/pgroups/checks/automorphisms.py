"""Checks of the concrete claims in 14-automorphisms.md.

Run from the cluster directory: python3 checks/automorphisms.py
Plain Python, no dependencies. Groups are given by explicit multiplication rules; the automorphisms
of a group are listed by trying every assignment of images (of the right orders) to a generating
set and keeping the assignments that extend to a bijective homomorphism.

Lines that start "ok" assert every concrete claim of the unit named. Lines that start "instances"
test a general statement on the groups named only; that does not earn the mark `script`.
"""
from itertools import combinations, permutations, product
from math import gcd


def ok(unit, what=""):
    print("ok", unit, ("- " + what) if what else "")


def instances(unit, what):
    print("instances", unit, "-", what)


class Group:
    """A finite group from a list of hashable elements and a product; elements are then indices."""

    def __init__(self, elements, mul, name):
        self.name = name
        self.elts = list(elements)
        self.idx = {x: k for k, x in enumerate(self.elts)}
        n = self.n = len(self.elts)
        self.T = T = [[self.idx[mul(a, b)] for b in self.elts] for a in self.elts]
        self.e = next(k for k in range(n) if all(T[k][j] == j for j in range(n)))
        assert all(T[j][self.e] == j for j in range(n))
        self.invt = [next(j for j in range(n) if T[k][j] == self.e) for k in range(n)]
        for a in range(n):
            Ta = T[a]
            for b in range(n):
                Tab, Tb = T[Ta[b]], T[b]
                for c in range(n):
                    assert Tab[c] == Ta[Tb[c]], name + " is not associative"
        self.ordt = [self._order(k) for k in range(n)]

    def _order(self, x):
        k, y = 1, x
        while y != self.e:
            y = self.T[y][x]
            k += 1
        return k

    def i(self, x):
        return self.idx[x]

    def m(self, *xs):
        out = xs[0]
        for x in xs[1:]:
            out = self.T[out][x]
        return out

    def pw(self, x, k):
        out = self.e
        for _ in range(k % self.ordt[x]):
            out = self.T[out][x]
        return out

    def conj(self, g, x):
        return self.T[self.T[g][x]][self.invt[g]]

    def comm(self, x, y):
        """[x, y] = x y x^-1 y^-1, the convention of the lesson."""
        return self.m(x, y, self.invt[x], self.invt[y])

    def gen(self, S):
        H = {self.e}
        frontier = [self.e]
        S = list(S)
        while frontier:
            new = []
            for h in frontier:
                for s in S:
                    y = self.T[h][s]
                    if y not in H:
                        H.add(y)
                        new.append(y)
            frontier = new
        return frozenset(H)

    def centre(self):
        R = range(self.n)
        return frozenset(z for z in R if all(self.T[z][g] == self.T[g][z] for g in R))

    def is_abelian(self):
        return len(self.centre()) == self.n

    def frattini(self, p):
        """Phi(G) = G^p G' for a p-group."""
        R = range(self.n)
        return self.gen([self.pw(x, p) for x in R] + [self.comm(x, y) for x in R for y in R])

    def stats(self):
        d = {}
        for o in self.ordt:
            d[o] = d.get(o, 0) + 1
        return tuple(sorted(d.items()))

    def classes(self):
        return {frozenset(self.conj(g, x) for g in range(self.n)) for x in range(self.n)}

    def words(self, gens):
        w = {self.e: ()}
        frontier = [self.e]
        while frontier:
            new = []
            for h in frontier:
                for k, s in enumerate(gens):
                    y = self.T[h][s]
                    if y not in w:
                        w[y] = w[h] + (k,)
                        new.append(y)
            frontier = new
        assert len(w) == self.n, "not a generating set"
        return w

    def homs_from_generators(self, gens, H, bijective=True):
        """All homomorphisms self -> H (bijective ones only by default), as tuples f with f[x] the image."""
        w = self.words(gens)
        back = {v: k for k, v in w.items()}
        order = sorted(range(self.n), key=lambda x: len(w[x]))
        if bijective:
            cands = [[y for y in range(H.n) if H.ordt[y] == self.ordt[g]] for g in gens]
        else:
            cands = [[y for y in range(H.n) if self.ordt[g] % H.ordt[y] == 0] for g in gens]
        out = []
        for imgs in product(*cands):
            f = [None] * self.n
            f[self.e] = H.e
            for x in order:
                if x != self.e:
                    f[x] = H.T[f[back[w[x][:-1]]]][imgs[w[x][-1]]]
            if bijective and len(set(f)) != self.n:
                continue
            if all(f[self.T[x][g]] == H.T[f[x]][f[g]] for g in gens for x in range(self.n)):
                out.append(tuple(f))
        return out

    def min_gens(self, d):
        """Some generating d-tuple."""
        return next(c for c in combinations(range(self.n), d) if len(self.gen(c)) == self.n)

    def subgroup(self, H, name="sub"):
        return Group(sorted(H), lambda a, b: self.T[a][b], name)


def metacyclic(n, m, k, t, name):
    """<a, b | a^n, b^m = a^t, b a b^-1 = a^k>; the element a^i b^j is the pair (i, j)."""
    assert pow(k, m, n) == 1 % n and (t * (k - 1)) % n == 0

    def mul(u, v):
        a = u[0] + pow(k, u[1], n) * v[0]
        b = u[1] + v[1]
        if b >= m:
            a += t
            b -= m
        return (a % n, b)

    return Group([(i, j) for i in range(n) for j in range(m)], mul, name)


def cyclic(n):
    return Group(list(range(n)), lambda a, b: (a + b) % n, "C%d" % n)


def direct(G, H, name):
    return Group([(a, b) for a in range(G.n) for b in range(H.n)],
                 lambda u, v: (G.T[u[0]][v[0]], H.T[u[1]][v[1]]), name)


def vec(p, n):
    """The elementary abelian group F_p^n, with vectors as tuples."""
    return Group(list(product(range(p), repeat=n)), lambda u, v: tuple((a + b) % p for a, b in zip(u, v)),
                 "C%d^%d" % (p, n))


def heisenberg(p):
    """Triples (a, b, c) with (a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')."""
    return Group([(a, b, c) for a in range(p) for b in range(p) for c in range(p)],
                 lambda u, v: ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2] + u[0] * v[1]) % p), "H%d" % p)


def compose(f, g):
    return tuple(f[g[x]] for x in range(len(g)))


def is_iso(G, H):
    if G.n != H.n or G.stats() != H.stats():
        return False
    gens = []
    cur = G.gen([])
    for x in range(G.n):
        if x not in cur:
            gens.append(x)
            cur = G.gen(gens)
    return bool(G.homs_from_generators(gens, H))


def rank(G, p):
    Phi = G.frattini(p)
    q, d = G.n // len(Phi), 0
    while q > 1:
        q //= p
        d += 1
    return d, Phi


def cosets(G, N):
    return sorted({frozenset(G.T[x][h] for h in N) for x in range(G.n)}, key=min)


def aut_data(G, p):
    """d, Phi, the automorphisms, those inducing the identity on G/Phi, and the order of the image."""
    d, Phi = rank(G, p)
    gens = G.min_gens(d)
    A = G.homs_from_generators(gens, G)
    cs = cosets(G, Phi)
    K = [f for f in A if all(f[min(c)] in c for c in cs)]
    assert len(A) % len(K) == 0
    return d, Phi, A, K, len(A) // len(K)


def order_of(f):
    ident = tuple(range(len(f)))
    k, g = 1, f
    while g != ident:
        g = compose(f, g)
        k += 1
    return k


def gl_order(d, p):
    out = 1
    for i in range(d):
        out *= p ** d - p ** i
    return out


def log_p(n, p):
    k = 0
    while n > 1:
        assert n % p == 0
        n //= p
        k += 1
    return k


def inner(G):
    return {tuple(G.conj(g, x) for x in range(G.n)) for g in range(G.n)}


S4 = Group(list(permutations(range(4))), lambda f, g: tuple(f[g[x]] for x in range(4)), "S4")
S3 = Group(list(permutations(range(3))), lambda f, g: tuple(f[g[x]] for x in range(3)), "S3")
C2, C3, C4, C8, C9, C16 = (cyclic(n) for n in (2, 3, 4, 8, 9, 16))
V4 = vec(2, 2)
E8 = vec(2, 3)
D4 = metacyclic(4, 2, 3, 0, "D4")          # (a, e) is r^a s^e
Q8 = metacyclic(4, 2, 3, 2, "Q8")          # (m, e) is i^m j^e
C4xC2 = metacyclic(4, 2, 1, 0, "C4xC2")    # (a, b) is a x + b y
D8 = metacyclic(8, 2, 7, 0, "D8")
assert S4.n == 24 and D4.stats() == ((1, 1), (2, 5), (4, 2)) and Q8.stats() == ((1, 1), (2, 1), (4, 6))

# ---------------------------------------------------------------------------------------------
# grp.pgroups.pair-aut-d4-and-aut-q8
# ---------------------------------------------------------------------------------------------
r, s = D4.i((1, 0)), D4.i((0, 1))
assert D4.conj(s, r) == D4.i((3, 0))
dD4, PhiD4, AD4, KD4, imD4 = aut_data(D4, 2)
assert dD4 == 2 and PhiD4 == frozenset({D4.e, D4.i((2, 0))}) and len(AD4) == 8
A_, B_, C_ = (frozenset(D4.i(x) for x in c) for c in
              ([(1, 0), (3, 0)], [(0, 1), (2, 1)], [(1, 1), (3, 1)]))
fD4 = {}
for f in AD4:
    i_ = D4.elts[f[r]][0]
    assert D4.elts[f[r]][1] == 0 and i_ in (1, 3)
    j_, eps = D4.elts[f[s]]
    assert eps == 1
    fD4[(i_, j_)] = f
    for (a, e) in D4.elts:                       # f_{i,j}(r^a s^e) = r^(ia + ej) s^e
        assert D4.elts[f[D4.i((a, e))]] == ((i_ * a + e * j_) % 4, e)
    img = lambda c: frozenset(f[x] for x in c)
    assert img(A_) == A_
    assert (img(B_), img(C_)) == ((B_, C_) if j_ % 2 == 0 else (C_, B_))
assert len(fD4) == 8 and len(KD4) == 4 and imD4 == 2

qi, qj = Q8.i((1, 0)), Q8.i((0, 1))
qk = Q8.m(qi, qj)
qm1 = Q8.i((2, 0))
neg = lambda x: Q8.T[qm1][x]
assert Q8.pw(qi, 2) == Q8.pw(qj, 2) == Q8.pw(qk, 2) == qm1 and qm1 in Q8.centre()
assert Q8.m(qj, qk) == qi and Q8.m(qk, qi) == qj and Q8.m(qj, qi) == neg(qk)
assert Q8.m(qk, qj) == neg(qi) and Q8.m(qi, qk) == neg(qj)
dQ8, PhiQ8, AQ8, KQ8, imQ8 = aut_data(Q8, 2)
assert dQ8 == 2 and PhiQ8 == frozenset({Q8.e, qm1}) and len(AQ8) == 24 and len(KQ8) == 4 and imQ8 == 6
cosQ = [frozenset({x, neg(x)}) for x in (qi, qj, qk)]
rows = {}
for f in AQ8:
    perm = tuple(cosQ.index(frozenset(f[x] for x in c)) for c in cosQ)
    rows.setdefault(perm, []).append(f)
assert len(rows) == 6 and all(len(v) == 4 for v in rows.values())
assert set(rows[(0, 1, 2)]) == inner(Q8) == set(KQ8)
c_i = tuple(Q8.conj(qi, x) for x in range(Q8.n))
assert (c_i[qi], c_i[qj], c_i[qk]) == (qi, neg(qj), neg(qk))
kappa = next(f for f in AQ8 if (f[qi], f[qj]) == (qj, qk))
assert kappa[qk] == qi
mu = next(f for f in AQ8 if (f[qi], f[qj]) == (qj, qi))
assert mu[qk] == neg(qk)
assert tuple(cosQ.index(frozenset(mu[x] for x in c)) for c in cosQ) == (1, 0, 2)
assert tuple(cosQ.index(frozenset(kappa[x] for x in c)) for c in cosQ) == (1, 2, 0)
assert len(KD4) == 2 ** (2 * (3 - 2)) == len(KQ8) and set(KD4) == inner(D4)
ok("grp.pgroups.pair-aut-d4-and-aut-q8", "8 = 4 x 2 and 24 = 4 x 6; both tables")

# ---------------------------------------------------------------------------------------------
# grp.pgroups.aut-of-small-p-groups and its three proofs marked script
# ---------------------------------------------------------------------------------------------
def units(n):
    us = [k for k in range(1, n + 1) if gcd(k, n) == 1]
    return Group([k % n for k in us], lambda a, b: (a * b) % n, "U(%d)" % n)

assert len(C8.homs_from_generators([1], C8)) == 4 and len(C9.homs_from_generators([1], C9)) == 6
assert len(C16.homs_from_generators([1], C16)) == 8
assert units(8).stats() == ((1, 1), (2, 3)) and max(units(9).ordt) == 6
assert units(16).stats() == ((1, 1), (2, 3), (4, 4)) and is_iso(units(16), direct(C2, C4, "C2xC4"))
assert units(4).n == 2 and units(2).n == 1
dE8, PhiE8, AE8, KE8, imE8 = aut_data(E8, 2)
assert len(AE8) == 168 == gl_order(3, 2) and len(KE8) == 1
dC, PhiC, AC, KC, imC = aut_data(C4xC2, 2)
assert len(AC) == 8 and len(AV4 := V4.homs_from_generators(V4.min_gens(2), V4)) == 6
AutC = Group(AC, compose, "Aut(C4xC2)")
AutD4 = Group(AD4, compose, "Aut(D4)")
AutQ8 = Group(AQ8, compose, "Aut(Q8)")
AutV4 = Group(AV4, compose, "Aut(V4)")
assert is_iso(AutC, D4) and is_iso(AutD4, D4) and is_iso(AutQ8, S4) and is_iso(AutV4, S3)
innD4, innQ8 = inner(D4), inner(Q8)
assert len(innD4) == 4 and all(order_of(f) <= 2 for f in innD4)
assert innD4 == {fD4[(i_, j_)] for i_ in (1, 3) for j_ in (0, 2)}
assert len(innQ8) == 4 and all(order_of(f) <= 2 for f in innQ8)
subs4 = [Q8.gen([x]) for x in (qi, qj, qk)]
assert innQ8 == {f for f in AQ8 if all(frozenset(f[x] for x in H) == H for H in subs4)}
assert len({tuple(subs4.index(frozenset(f[x] for x in H)) for H in subs4) for f in AQ8}) == 6   # Out(Q8) = S3
ok("grp.pgroups.aut-of-small-p-groups", "orders 4, 8, 168, 8, 24; Aut(C4xC2) = Aut(D4) = D4, Aut(Q8) = S4; Inn and Out")

# proof-c4-times-c2-acts-on-a-square
x_, y_ = C4xC2.i((1, 0)), C4xC2.i((0, 1))
el = lambda a, b: C4xC2.i((a % 4, b % 2))
O = [el(1, 0), el(1, 1), el(3, 0), el(3, 1)]                 # cyclic order x, x+y, 3x, 3x+y
assert sorted(O) == sorted(g for g in range(8) if C4xC2.ordt[g] == 4)
assert all(C4xC2.pw(g, 2) == el(2, 0) for g in O)
assert sorted(g for g in range(8) if C4xC2.ordt[g] == 2) == sorted([el(2, 0), el(0, 1), el(2, 1)])
assert {(f[x_], f[y_]) for f in AC} == {(u, v) for u in O for v in (el(0, 1), el(2, 1))}
diag = [frozenset({O[0], O[2]}), frozenset({O[1], O[3]})]
assert C4xC2.invt[O[0]] == O[2] and C4xC2.invt[O[1]] == O[3]
square_perms = {q for q in permutations(range(4))
                if {frozenset({q[0], q[2]}), frozenset({q[1], q[3]})} == {frozenset({0, 2}), frozenset({1, 3})}}
assert len(square_perms) == 8
rot, flip = (1, 2, 3, 0), (0, 3, 2, 1)                       # a quarter turn and a reflection of the square
gen_sq = {(0, 1, 2, 3)}
while True:
    new = {tuple(g[h[t]] for t in range(4)) for g in gen_sq for h in (rot, flip)} | gen_sq
    if new == gen_sq:
        break
    gen_sq = new
assert gen_sq == square_perms                                # the 8 pairing-preserving maps are the symmetries
assert {tuple(O.index(f[g]) for g in O) for f in AC} == square_perms
assert len(C4xC2.gen(O)) == 8
ok("grp.pgroups.aut-of-small-p-groups.proof-c4-times-c2-acts-on-a-square")

# proof-d4-images-of-generators: conjugation by D8 on <rho^2, t>
rho, t = D8.i((1, 0)), D8.i((0, 1))
H = frozenset(D8.i((2 * a, e)) for a in range(4) for e in range(2))
assert D8.gen([D8.pw(rho, 2), t]) == H and all(D8.conj(g, h) in H for g in range(16) for h in H)
emb = {D4.i((a, e)): D8.i((2 * a, e)) for a in range(4) for e in range(2)}
assert all(emb[D4.T[u][v]] == D8.T[emb[u]][emb[v]] for u in range(8) for v in range(8))
back = {v: k for k, v in emb.items()}
gamma = {g: tuple(back[D8.conj(g, emb[u])] for u in range(8)) for g in range(16)}
for a in range(8):
    for e in range(2):
        assert gamma[D8.i((a, e))] == fD4[(3 if e else 1, a % 4)]
assert {g for g in range(16) if gamma[g] == tuple(range(8))} == {D8.e, D8.pw(rho, 4)} == set(D8.centre())
assert set(gamma.values()) == set(AD4)
tau, sig = gamma[rho], gamma[t]
assert order_of(tau) == 4 and order_of(sig) == 2 and compose(sig, compose(tau, sig)) == compose(tau, compose(tau, tau))
assert all(compose(tau, compose(tau, tau))[x] == fD4[(1, 3)][x] for x in range(8))
assert tuple(D4.conj(r, u) for u in range(8)) == fD4[(1, 2)] == compose(tau, tau)
assert tuple(D4.conj(s, u) for u in range(8)) == fD4[(3, 0)] == sig
ok("grp.pgroups.aut-of-small-p-groups.proof-d4-images-of-generators", "and grp.pgroups.eg-aut-of-d4-inside-d8")
ok("grp.pgroups.eg-aut-of-d4-inside-d8", "the table of sixteen conjugations")

# proof-d4-acts-on-the-square-of-reflections
R = [D4.i((a, 1)) for a in range(4)]
r2 = D4.i((2, 0))
assert all(f[r2] == r2 for f in AD4) and all(D4.T[r2][R[a]] == R[(a + 2) % 4] for a in range(4))
assert {tuple(R.index(f[g]) for g in R) for f in AD4} == square_perms and len(D4.gen(R)) == 8
for (i_, j_), f in fD4.items():
    assert all(f[R[a]] == R[(i_ * a + j_) % 4] for a in range(4))
ok("grp.pgroups.aut-of-small-p-groups.proof-d4-acts-on-the-square-of-reflections")

# proof-q8-action-on-three-cyclic-subgroups
ord4 = [g for g in range(8) if Q8.ordt[g] == 4]
assert sorted(ord4) == sorted([qi, qj, qk, neg(qi), neg(qj), neg(qk)])
pairs_ab = [(a, b) for a in ord4 for b in ord4 if b not in Q8.gen([a])]
assert len(pairs_ab) == 24
for a, b in pairs_ab:
    assert Q8.pw(a, 2) == Q8.pw(b, 2) == qm1 and Q8.T[b][a] == neg(Q8.T[a][b]) == Q8.T[Q8.invt[a]][b]
    phi = {Q8.i((m, e)): Q8.m(Q8.pw(a, m), Q8.pw(b, e)) for m in range(4) for e in range(2)}
    assert len(set(phi.values())) == 8
    assert all(phi[Q8.T[u][v]] == Q8.T[phi[u]][phi[v]] for u in range(8) for v in range(8))
for m in range(4):                                           # the rule (*)
    for e in range(2):
        for m2 in range(4):
            for e2 in range(2):
                lhs = Q8.T[Q8.i((m, e))][Q8.i((m2, e2))]
                mm = m + (-1) ** e * m2 + (2 if e + e2 == 2 else 0)
                assert lhs == Q8.i((mm % 4, (e + e2) % 2))
assert {(f[qi], f[qj]) for f in AQ8} == set(pairs_ab)
u3 = [qi, qj, qk]
frames = [frozenset(u if d == 1 else neg(u) for u, d in zip(u3, ds)) for ds in product((1, -1), repeat=3)]
assert len(set(frames)) == 8
negf = lambda T: frozenset(neg(x) for x in T)
pairsD = sorted({frozenset({T, negf(T)}) for T in frames}, key=lambda P: sorted(map(sorted, P)))
assert len(pairsD) == 4 and all(len(P) == 2 for P in pairsD)
onD = {}
for f in AQ8:
    assert f[qm1] == qm1
    imgs = [frozenset(frozenset(f[x] for x in T) for T in P) for P in pairsD]
    assert all(P in pairsD for P in imgs)
    onD[f] = tuple(pairsD.index(P) for P in imgs)
assert len(set(onD.values())) == 24                          # faithful, so onto Sym(4)
assert [f for f in AQ8 if onD[f] == (0, 1, 2, 3)] == [tuple(range(8))]
ok("grp.pgroups.aut-of-small-p-groups.proof-q8-action-on-three-cyclic-subgroups",
   "24 pairs (a, b), the rule (*), 8 frames, faithful action on 4 pairs")

# ---------------------------------------------------------------------------------------------
# examples
# ---------------------------------------------------------------------------------------------
assert {f[qi] for f in AQ8} == set(ord4)
stab_i = [f for f in AQ8 if f[qi] == qi]
assert len(stab_i) == 4 and {f[qj] for f in stab_i} == {qj, qk, neg(qj), neg(qk)}
psi = next(f for f in stab_i if f[qj] == qk)
assert psi[qk] == neg(qj) and psi[neg(qj)] == neg(qk) and psi[neg(qk)] == qj and order_of(psi) == 4
assert {psi, compose(psi, psi), compose(psi, compose(psi, psi)), tuple(range(8))} == set(stab_i)
assert compose(psi, psi) == c_i
def sgn(pi):
    return (-1) ** sum(1 for a in range(3) for b in range(a) if pi[b] > pi[a])
signed = set()
for f in AQ8:
    pi, eps = [], []
    for u in u3:
        v = f[u]
        if v in u3:
            pi.append(u3.index(v)); eps.append(1)
        else:
            pi.append(u3.index(neg(v))); eps.append(-1)
    assert eps[0] * eps[1] * eps[2] == sgn(pi)
    signed.add((tuple(pi), tuple(eps)))
assert len(signed) == 24
for pi in permutations(range(3)):                            # u_pi(1) u_pi(2) = sgn(pi) u_pi(3)
    prod_ = Q8.T[u3[pi[0]]][u3[pi[1]]]
    assert prod_ == (u3[pi[2]] if sgn(pi) == 1 else neg(u3[pi[2]]))
ok("grp.pgroups.eg-aut-of-q8-on-elements-of-order-4")

e1, e2, e3 = E8.i((1, 0, 0)), E8.i((0, 1, 0)), E8.i((0, 0, 1))
seven = next(f for f in AE8 if (f[e1], f[e2], f[e3]) == (e2, e3, E8.T[e1][e2]))
cyc = [e1]
while seven[cyc[-1]] != e1:
    cyc.append(seven[cyc[-1]])
P = E8.T
assert cyc == [e1, e2, e3, P[e1][e2], P[e2][e3], P[P[e1][e2]][e3], P[e1][e3]] and order_of(seven) == 7
assert 168 == 7 * 6 * 4 == 2 ** 3 * 3 * 7
for G in (C8, C4xC2, D4, Q8):
    assert all(order_of(f) != 7 for f in aut_data(G, 2)[2])
ok("grp.pgroups.eg-aut-of-c2-cubed")

assert order_of(kappa) == 3 and tuple(cosQ.index(frozenset(kappa[x] for x in c)) for c in cosQ) == (1, 2, 0)
assert order_of(c_i) == 2 and c_i in KQ8 and c_i != tuple(range(8))
ok("grp.pgroups.eg-order-3-automorphism-of-q8")

H3 = heisenberg(3)
dH, PhiH, AH, KH, imH = aut_data(H3, 3)
assert (dH, len(PhiH), len(AH), len(KH), imH) == (2, 3, 432, 9, 48) and set(KH) == inner(H3)
assert 432 == 3 ** 3 * (3 - 1) ** 2 * (3 + 1) == 3 ** 2 * gl_order(2, 3)
H5 = heisenberg(5)
Z5 = H5.centre()
cnt = 0
for x in range(125):
    for y in range(125):
        z = H5.comm(x, y)
        if z != H5.e:                                         # a non-commuting pair generates H5
            cnt += 1
            assert z in Z5 and H5.ordt[x] == H5.ordt[y] == 5
assert cnt == 5 ** 2 * gl_order(2, 5) == 12000 == 5 ** 3 * 4 ** 2 * 6
instances("grp.pgroups.eg-aut-of-heisenberg", "|Aut(H_3)| = 432 by listing, K = Inn; for p = 5 the 12000 generating pairs all meet the hypotheses")

# ---------------------------------------------------------------------------------------------
# false statements
# ---------------------------------------------------------------------------------------------
assert len(C3.homs_from_generators([1], C3)) == 2 and AutV4.n == 6 and AutQ8.n == 24
for G in (C4, C8, C4xC2, D4):
    a_ = len(aut_data(G, 2)[2])
    assert a_ & (a_ - 1) == 0
ok("grp.pgroups.false-aut-of-p-group-is-p-group")

assert not AutV4.is_abelian() and not AutC.is_abelian()
for p in (2, 3, 5, 7):
    mm = lambda X, Y: tuple(tuple(sum(X[a][c] * Y[c][b] for c in range(2)) % p for b in range(2)) for a in range(2))
    U, L = ((1, 1), (0, 1)), ((1, 0), (1, 1))
    assert mm(U, L) == ((2 % p, 1), (1, 1)) and mm(L, U) == ((1, 1), (1, 2 % p)) and mm(U, L) != mm(L, U)
ok("grp.pgroups.false-aut-of-abelian-is-abelian")

assert is_iso(AutD4, AutC) and not is_iso(D4, C4xC2) and D4.n == C4xC2.n == 8
assert len(inner(C4xC2)) == 1 and len(innD4) == 4
ok("grp.pgroups.false-aut-determines-group")

f13 = fD4[(1, 3)]
assert f13[r] == r and f13[s] == D4.T[s][r] == D4.i((3, 1)) and f13 not in innD4
assert frozenset({s, D4.i((2, 1))}) in D4.classes()
ok("grp.pgroups.false-all-automorphisms-of-d4-inner")

c_r = tuple(D4.conj(r, u) for u in range(8))
assert c_r in KD4 and c_r != tuple(range(8)) and (c_r[r], c_r[s]) == (r, D4.i((2, 1)))
inv4 = tuple(C4.invt)
assert inv4 in aut_data(C4, 2)[3] and inv4 != tuple(range(4))
ok("grp.pgroups.false-trivial-on-frattini-quotient-is-trivial")

assert imD4 == 2 and imC == 2 and gl_order(2, 2) == 6
genpairs = [(u, v) for u in range(8) for v in range(8) if len(D4.gen([u, v])) == 8]
assert len(genpairs) == 24
orbits = {frozenset((f[u], f[v]) for f in AD4) for (u, v) in genpairs}
assert len(orbits) == 3 and all(len(o) == 8 for o in orbits)
assert {frozenset((D4.ordt[u], D4.ordt[v]) for (u, v) in o) for o in orbits} == \
    {frozenset({(4, 2)}), frozenset({(2, 4)}), frozenset({(2, 2)})}
assert D4.pw(s, 2) == D4.e and D4.pw(r, 2) != D4.e
ok("grp.pgroups.false-aut-maps-onto-gl")

assert kappa[qm1] == qm1 and kappa[Q8.e] == Q8.e and order_of(kappa) == 3
assert len(V4.frattini(2)) == 1 and any(order_of(f) == 3 for f in AV4)
for q in (4, 8, 16, 9, 27, 81, 25):                          # the remark on cyclic groups, instances
    p = 2 if q % 2 == 0 else (3 if q % 3 == 0 else 5)
    n = log_p(q, p)
    for k in range(1, q):
        if gcd(k, q) == 1:
            fixes = (p * k - p) % q == 0                      # x^p -> x^(pk) equals x^p
            assert fixes == ((k - 1) % p ** (n - 1) == 0)
            if fixes:
                o = next(j for j in range(1, q) if pow(k, j, q) == 1)
                assert o in (1, p)
ok("grp.pgroups.false-coprime-automorphism-trivial-on-frattini-subgroup", "witnesses; the remark on cyclic groups for 7 orders only")

# ---------------------------------------------------------------------------------------------
# the fourteen groups of order 16, and the other test groups
# ---------------------------------------------------------------------------------------------
E16 = metacyclic(4, 4, 3, 0, "C4:C4")
groups16 = {
    "C16": C16,
    "C8xC2": metacyclic(8, 2, 1, 0, "C8xC2"),
    "C4xC4": metacyclic(4, 4, 1, 0, "C4xC4"),
    "C4xC2xC2": direct(C4xC2, C2, "C4xC2xC2"),
    "C2^4": vec(2, 4),
    "D8": D8,
    "Q16": metacyclic(8, 2, 7, 4, "Q16"),
    "SD16": metacyclic(8, 2, 3, 0, "SD16"),
    "M16": metacyclic(8, 2, 5, 0, "M16"),
    "C4:C4": E16,
    "(C4xC2):C2": Group([(i, j, l) for i in range(4) for j in range(2) for l in range(2)],
                        lambda u, v: ((u[0] + v[0]) % 4, (u[1] + v[1] + u[2] * v[0]) % 2, (u[2] + v[2]) % 2),
                        "(C4xC2):C2"),
    "C2xD4": direct(D4, C2, "C2xD4"),
    "C2xQ8": direct(Q8, C2, "C2xQ8"),
    "C4oD4": Group([(k, a, b) for k in range(4) for a in range(2) for b in range(2)],
                   lambda u, v: ((u[0] + v[0] + 2 * u[2] * v[1]) % 4, (u[1] + v[1]) % 2, (u[2] + v[2]) % 2),
                   "C4oD4"),
}
data16 = {name: aut_data(G, 2) for name, G in groups16.items()}
inv16 = {name: (G.stats(), len(G.centre()), data16[name][0]) for name, G in groups16.items()}
assert len(set(inv16.values())) == 14                        # pairwise non-isomorphic
# (d, involutions, exponent) for the nine non-abelian ones, as in the blueprint of the cluster
expected_inv = {"D8": (2, 9, 8), "Q16": (2, 1, 8), "SD16": (2, 5, 8), "M16": (2, 3, 8), "C4:C4": (2, 3, 4),
                "(C4xC2):C2": (2, 7, 4), "C2xD4": (3, 11, 4), "C2xQ8": (3, 3, 4), "C4oD4": (3, 7, 4)}
for name, (d_, inv_, exp_) in expected_inv.items():
    G = groups16[name]
    assert not G.is_abelian() and (data16[name][0], dict(G.stats()).get(2, 0), max(G.ordt)) == (d_, inv_, exp_)
C27 = cyclic(27)
groups27 = {"C27": C27, "C9xC3": metacyclic(9, 3, 1, 0, "C9xC3"), "C3^3": vec(3, 3),
            "H3": H3, "C9:C3": metacyclic(9, 3, 4, 0, "C9:C3")}
groups8 = {"C8": C8, "C4xC2": C4xC2, "C2^3": E8, "D4": D4, "Q8": Q8}
data8 = {name: aut_data(G, 2) for name, G in groups8.items()}
data27 = {name: aut_data(G, 3) for name, G in groups27.items()}
C3xC3 = vec(3, 2)
small = {"C4": (C4, 2), "V4": (V4, 2), "C9": (C9, 3), "C3xC3": (C3xC3, 3)}
datasmall = {name: aut_data(G, p) for name, (G, p) in small.items()}
everything = [(groups8[k], 2, data8[k]) for k in groups8] + [(groups16[k], 2, data16[k]) for k in groups16] + \
             [(groups27[k], 3, data27[k]) for k in groups27] + [(small[k][0], small[k][1], datasmall[k]) for k in small]
assert len(everything) == 28

# instances of the general theorems
for G, p, (d, Phi, A, K, im) in everything:
    n = log_p(G.n, p)
    bound = p ** (d * (n - d))
    assert bound % len(K) == 0 and (bound * gl_order(d, p)) % len(A) == 0 and gl_order(d, p) % im == 0
    assert inner(G) <= set(K)
    if len(Phi) > 1:
        assert len(K) >= p ** d
    else:
        assert len(K) == 1
    if d <= 3:                                               # the number of generating d-tuples
        cnt = sum(1 for tup in product(range(G.n), repeat=d) if len(G.gen(tup)) == G.n)
        assert cnt == bound * gl_order(d, p)
    assert log_p(len(K), p) >= 0                             # K is a p-group
    if G.n >= p * p:
        # an automorphism of order p, built as the shear of Proof B
        Z = G.centre()
        M = next(Hs for Hs in (G.gen(list(Phi) + list(c)) for c in combinations(range(G.n), max(d - 1, 0)))
                 if len(Hs) * p == G.n)
        z = next(c for c in M if c in Z and G.ordt[c] == p)
        tt = next(g for g in range(G.n) if g not in M)
        lam = {}
        for k in range(p):
            for h in M:
                lam[G.T[G.pw(tt, k)][h]] = k
        assert len(lam) == G.n and all(lam[G.T[u][v]] == (lam[u] + lam[v]) % p for u in range(G.n) for v in range(G.n))
        shear = tuple(G.T[g][G.pw(z, lam[g])] for g in range(G.n))
        assert shear in set(A) and order_of(shear) == p
        if not G.is_abelian():
            assert len(inner(G)) >= p * p and len(K) % (p * p) == 0
    if len(Phi) > 1:                                         # the p^d shears with z in Z(G) and Phi(G)
        Z = G.centre()
        z = next(c for c in Phi if c in Z and G.ordt[c] == p)
        Cp = cyclic(p)
        gens = G.min_gens(d)
        lams = G.homs_from_generators(gens, Cp, bijective=False)
        assert len(lams) == p ** d
        shears = {tuple(G.T[g][G.pw(z, lam[g])] for g in range(G.n)) for lam in lams}
        assert len(shears) == p ** d and shears <= set(K)
instances("grp.pgroups.aut-acts-on-frattini-quotient", "|K| divides p^(d(n-d)) and Inn <= K for the 28 groups of order 4, 8, 9, 16, 27")
instances("grp.pgroups.order-of-aut-divides", "the divisibility for the same 28 groups; the count of generating d-tuples for those with d <= 3")
instances("grp.pgroups.central-shear-automorphisms", "the p^d shears lie in K, and p^d <= |K|, for the same groups with Phi non-trivial")
instances("grp.pgroups.automorphism-of-order-p", "the shear of Proof B has order p; Inn has order >= p^2 in the non-abelian ones")
for G, p, (d, Phi, A, K, im) in everything:
    if len(A) <= 500:
        cs = cosets(G, Phi)
        for f in A:
            if order_of(f) % p != 0 and all(f[min(c)] in c for c in cs):
                assert f == tuple(range(G.n))
instances("grp.pgroups.coprime-automorphism-faithful-on-frattini-quotient", "for the groups above with at most 500 automorphisms")
assert len(AD4) // len(innD4) == 2 and len(AQ8) // len(innQ8) == 6
instances("grp.pgroups.outer-automorphism-of-p-power-order", "|Out(D4)| = 2 and |Out(Q8)| = 6 only; the theorem is not checked")

# ---------------------------------------------------------------------------------------------
# exercises
# ---------------------------------------------------------------------------------------------
def cyc_table(q, p):
    G = cyclic(q)
    d, Phi, A, K, im = aut_data(G, p)
    return len(A), len(K), im

assert cyc_table(8, 2) == (4, 4, 1) and cyc_table(9, 3) == (6, 3, 2) and cyc_table(16, 2) == (8, 8, 1)
assert [pow(2, j, 9) for j in range(1, 7)] == [2, 4, 8, 7, 5, 1] and [pow(5, j, 16) for j in range(1, 5)] == [5, 9, 13, 1]
assert all(k * k % 8 == 1 for k in (1, 3, 5, 7))
C9d = aut_data(C9, 3)
assert sorted(f[1] for f in C9d[3]) == [1, 4, 7]
ok("x.grp.pgroups.automorphisms.01")

exp2 = {"C8": (1, 4, 4, 1, 1), "C4xC2": (2, 24, 8, 2, 3), "C2^3": (3, 168, 168, 168, 1),
        "D4": (2, 24, 8, 2, 3), "Q8": (2, 24, 24, 6, 1)}
for name, G in groups8.items():
    d, Phi, A, K, im = data8[name]
    tuples = [tup for tup in product(range(8), repeat=d) if len(G.gen(tup)) == 8]
    orbs = {frozenset(tuple(f[u] for u in tup) for f in A) for tup in tuples}
    assert (d, len(tuples), len(A), im, len(orbs)) == exp2[name]
    if name == "C4xC2":
        assert {frozenset(tuple(G.ordt[u] for u in tup) for tup in o) for o in orbs} == \
            {frozenset({(4, 2)}), frozenset({(2, 4)}), frozenset({(4, 4)})} and all(len(o) == 8 for o in orbs)
assert len(KC) == 4 and all(f[y_] in (el(0, 1), el(2, 1)) for f in AC)
ok("x.grp.pgroups.automorphisms.02")

def all_subgroups(G):
    subs = {G.gen([])}
    frontier = list(subs)
    while frontier:
        new = []
        for Hs in frontier:
            for g in range(G.n):
                if g not in Hs:
                    J = G.gen(list(Hs) + [g])
                    if J not in subs:
                        subs.add(J)
                        new.append(J)
        frontier = new
    return subs

subsD4, subsQ8 = all_subgroups(D4), all_subgroups(Q8)
assert sorted(len(Hs) for Hs in subsD4) == [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]
assert sorted(len(Hs) for Hs in subsQ8) == [1, 2, 4, 4, 4, 8]
charD4 = {Hs for Hs in subsD4 if all(frozenset(f[x] for x in Hs) == Hs for f in AD4)}
charQ8 = {Hs for Hs in subsQ8 if all(frozenset(f[x] for x in Hs) == Hs for f in AQ8)}
assert charD4 == {D4.gen([]), D4.gen([r2]), D4.gen([r]), D4.gen([r, s])}
assert charQ8 == {Q8.gen([]), Q8.gen([qm1]), Q8.gen([qi, qj])}
f11 = fD4[(1, 1)]
assert all(f11[D4.i((a, 1))] == D4.i(((a + 1) % 4, 1)) for a in range(4))
Pq = frozenset(D4.i(x) for x in [(0, 0), (2, 0), (0, 1), (2, 1)])
Qq = frozenset(D4.i(x) for x in [(0, 0), (2, 0), (1, 1), (3, 1)])
assert frozenset(f11[x] for x in Pq) == Qq
ok("x.grp.pgroups.automorphisms.04")

def maximal_subgroups(G, Phi):
    return sorted({G.gen(list(Phi) + [x]) for x in range(G.n) if x not in Phi}, key=min)

two_gen = [(groups8[k], data8[k]) for k in ("C4xC2", "D4", "Q8")] + \
          [(groups16[k], data16[k]) for k in groups16 if data16[k][0] == 2] + [(V4, datasmall["V4"])]
assert len(two_gen) == 12
for G, (d, Phi, A, K, im) in two_gen:
    ms = maximal_subgroups(G, Phi)
    assert len(ms) == 3
    perms3 = {tuple(ms.index(frozenset(f[x] for x in M)) for M in ms) for f in A}
    assert len(perms3) == im
    has_cycle = (1, 2, 0) in perms3
    assert (len(A) % 3 == 0) == has_cycle
    a_ = len(A) // (3 if has_cycle else 1)
    assert a_ & (a_ - 1) == 0
    types = [(len(M), G.subgroup(M).stats(), G.subgroup(M).is_abelian()) for M in ms]
    if len(set(types)) > 1:
        assert not has_cycle
instances("x.grp.pgroups.automorphisms.05", "the twelve groups of order 4, 8, 16 with d = 2")

assert [gl_order(d, 2) for d in range(5)] == [1, 1, 6, 168, 20160] and 20160 == 15 * 14 * 12 * 8 and 20160 % 5 == 0
for G, p, (d, Phi, A, K, im) in everything:
    if p == 2 and G.n < 16:
        assert len(A) % 5 == 0 or all(order_of(f) != 5 for f in A)
        assert len(A) % 5 != 0
assert len(aut_data(C2, 2)[2]) == 1
G24 = groups16["C2^4"]
b4 = [G24.i(v) for v in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]]
s4_ = G24.m(*b4)
five = next(f for f in data16["C2^4"][2] if tuple(f[v] for v in b4) == (b4[1], b4[2], b4[3], s4_))
assert five[s4_] == b4[0] and order_of(five) == 5
ok("x.grp.pgroups.automorphisms.06")

gp = [(u, v) for u in range(8) for v in range(8) if len(C4xC2.gen([u, v])) == 8]
assert len(gp) == 24 and len(AC) == 8 and (y_, x_) in gp and all(f[x_] != y_ for f in AC)
assert len(C4xC2.frattini(2)) == 2
ok("x.grp.pgroups.automorphisms.07")

for q, p in ((2, 2), (4, 2), (8, 2), (16, 2), (32, 2), (64, 2), (3, 3), (9, 3), (27, 3), (81, 3), (5, 5), (25, 5), (7, 7), (49, 7)):
    n = log_p(q, p)
    Kq = [k for k in range(1, q + 1) if gcd(k, q) == 1 and (k - 1) % p == 0]
    Kq = [k % q for k in Kq]
    assert len(Kq) == p ** (n - 1)
    G = cyclic(q)
    Phi = G.frattini(p)
    for k in range(1, q + 1):
        if gcd(k, q) == 1:
            in_K = all(((k * g - g) % q) in Phi for g in range(q))
            assert in_K == ((k % q) in Kq)
    is_cyc = any(len({pow(k, j, q) for j in range(1, q + 1)}) == len(Kq) for k in Kq)
    assert is_cyc == (p != 2 or n <= 2)
instances("x.grp.pgroups.automorphisms.08", "fourteen cyclic groups of order at most 81")

def affine(m):
    us = [u for u in range(m) if gcd(u, m) == 1]
    return Group([(u, b) for u in us for b in range(m)], lambda X, Y: ((X[0] * Y[0]) % m, (X[0] * Y[1] + X[1]) % m), "A%d" % m)

A4, A8 = affine(4), affine(8)
assert A4.n == 8 and A8.n == 32 and not A4.is_abelian() and is_iso(A4, D4)
assert A4.elts[A4.T[A4.i((1, 1))][A4.i((3, 0))]] == (3, 1) and A4.elts[A4.T[A4.i((3, 0))][A4.i((1, 1))]] == (3, 3)
assert A4.ordt[A4.i((3, 0))] == 2 == A4.ordt[A4.i((1, 2))]
assert {A8.elts[zz] for zz in A8.centre()} == {(1, 0), (1, 4)}
for m in (3, 4, 5, 6, 8):
    Dm = metacyclic(m, 2, m - 1, 0, "D%d" % m)
    Am = affine(m)
    auts = Dm.homs_from_generators([Dm.i((1, 0)), Dm.i((0, 1))], Dm)
    assert len(auts) == Am.n
    fub = {(u, b): tuple(Dm.i(((u * a + e * b) % m, e)) for (a, e) in Dm.elts) for (u, b) in Am.elts}
    assert set(fub.values()) == set(auts)
    for X in Am.elts:
        for Y in Am.elts:
            assert compose(fub[X], fub[Y]) == fub[Am.elts[Am.T[Am.i(X)][Am.i(Y)]]]
assert len(data16["D8"][2]) == 32 and affine(2).n == 2 and len(AV4) == 6
ok("x.grp.pgroups.automorphisms.09", "Aut(D_m) = A_m checked for m = 3, 4, 5, 6, 8")

for G, p, (d, Phi, A, K, im) in everything:
    if G.n >= p ** 3:
        assert len(A) % (p * p) == 0
    elif G.n == p * p:
        assert len(A) % p == 0 and len(A) % (p * p) != 0
assert len(datasmall["C4"][2]) == 2 and len(datasmall["V4"][2]) == 6 and len(datasmall["C9"][2]) == 6 and len(datasmall["C3xC3"][2]) == 48
instances("x.grp.pgroups.automorphisms.10", "all groups of order 8, 16, 27; the four groups of order 4 and 9")

sigV = {(a, b): ((2 * a) % 2, b) for a in range(2) for b in range(2)}
assert len(set(sigV.values())) == 2
for p in (3, 5, 7):
    assert all(pow(2, p, p) * a % p == 2 * a % p != a for a in range(1, p))
ok("x.grp.pgroups.automorphisms.12", "part (b)")

for G, p, (d, Phi, A, K, im) in everything:
    if G.is_abelian():
        is_cyclic = max(G.ordt) == G.n
        sample = A[:60]
        commute = all(compose(f, g) == compose(g, f) for f in (A if is_cyclic else sample) for g in (A if is_cyclic else sample))
        assert commute == is_cyclic
instances("x.grp.pgroups.automorphisms.13", "the abelian groups of order 4, 8, 9, 16, 27")

dist = {}
for f in AQ8:
    dist[order_of(f)] = dist.get(order_of(f), 0) + 1
assert dist == {1: 1, 2: 9, 3: 8, 4: 6}
assert sorted(order_of(f) for f in innQ8) == [1, 2, 2, 2]
assert dict(S4.stats()) == {1: 1, 2: 9, 3: 8, 4: 6} and sorted(len(c) for c in S4.classes()) == [1, 3, 6, 6, 8]
assert order_of(mu) == 2 and mu not in innQ8 and order_of(psi) == 4 and order_of(kappa) == 3 and order_of(c_i) == 2
ok("x.grp.pgroups.automorphisms.14")

F3 = range(3)
mats = [(a, b, c, d) for a in F3 for b in F3 for c in F3 for d in F3 if (a * d - b * c) % 3]
mmul = lambda X, Y: ((X[0] * Y[0] + X[1] * Y[2]) % 3, (X[0] * Y[1] + X[1] * Y[3]) % 3,
                     (X[2] * Y[0] + X[3] * Y[2]) % 3, (X[2] * Y[1] + X[3] * Y[3]) % 3)
GL = Group(mats, mmul, "GL2(F3)")
assert GL.n == 48 == (9 - 1) * (9 - 3)
I2, mI = (1, 0, 0, 1), (2, 0, 0, 2)
am, bm = (0, 2, 1, 0), (1, 1, 1, 2)
abm = mmul(am, bm)
negm = lambda X: tuple((-x) % 3 for x in X)
assert mmul(am, am) == mI == mmul(bm, bm) and abm == (2, 1, 1, 1) and mmul(bm, am) == negm(abm) == (1, 2, 2, 2)
assert mmul(abm, abm) == mI
Nm = [I2, mI, am, negm(am), bm, negm(bm), abm, negm(abm)]
assert len(set(Nm)) == 8 and all(mmul(X, Y) in Nm for X in Nm for Y in Nm)
assert mmul(am, abm) == negm(bm) and mmul(abm, am) == bm and mmul(bm, abm) == am
Nset = frozenset(GL.i(X) for X in Nm)
assert is_iso(GL.subgroup(Nset), Q8)
tr0det1 = {X for X in mats if (X[0] + X[3]) % 3 == 0 and (X[0] * X[3] - X[1] * X[2]) % 3 == 1}
assert len(tr0det1) == 6 and tr0det1 == set(Nm) - {I2, mI}
assert all(GL.conj(g, h) in Nset for g in range(48) for h in Nset)
cent = {g for g in range(48) if all(GL.T[g][h] == GL.T[h][g] for h in Nset)}
assert cent == {GL.i(I2), GL.i(mI)}
indep = [(x, y, z, w) for x in F3 for y in F3 for z in F3 for w in F3
         if all((x * I2[t] + y * am[t] + z * bm[t] + w * abm[t]) % 3 == 0 for t in range(4))]
assert indep == [(0, 0, 0, 0)]
conj_auts = {tuple(GL.conj(g, h) for h in sorted(Nset)) for g in range(48)}
assert len(conj_auts) == 24
Zc = frozenset(cent)
cos48 = cosets(GL, Zc)
where = {g: k for k, c in enumerate(cos48) for g in c}
PGL = Group(list(range(24)), lambda u, v: where[GL.T[min(cos48[u])][min(cos48[v])]], "GL2(F3)/{+-I}")
assert is_iso(PGL, S4)
ok("x.grp.pgroups.automorphisms.15")

for p, expect in ((3, 54), (5, 500)):
    G = metacyclic(p * p, p, 1 + p, 0, "C%d:C%d" % (p * p, p))
    a_, b_ = G.i((1, 0)), G.i((0, 1))
    assert G.conj(b_, a_) == G.pw(a_, 1 + p) and G.comm(b_, a_) == G.pw(a_, p)
    Z = G.centre()
    assert Z == G.gen([G.pw(a_, p)]) == G.frattini(p)
    Bset = {w for w in range(G.n) if all(G.comm(w, g) == G.pw(g, p) for g in range(G.n))}
    assert Bset == {G.T[b_][c] for c in Z}
    A = G.homs_from_generators([a_, b_], G)
    assert len(A) == expect == p ** 3 * (p - 1)
    assert all(f[b_] in Bset for f in A)
    cs = cosets(G, Z)
    K = [f for f in A if all(f[min(c)] in c for c in cs)]
    assert set(K) == inner(G) and len(K) == p * p and len(A) // len(K) == p * (p - 1)
    for m in range(1, p * p):
        if m % p:
            for l in range(p):
                target = G.m(G.pw(a_, m), G.pw(b_, l))
                assert any(f[a_] == target and f[b_] == b_ for f in A)
    Om = {g for g in range(G.n) if G.pw(g, p) == G.e}
    assert Om == set(G.gen([G.pw(a_, p), b_]))
instances("x.grp.pgroups.automorphisms.16", "p = 3 (54 automorphisms) and p = 5 (500), by listing")

exp17 = {"C4xC4": (4, 6, 96), "C8xC2": (4, 2, 16), "D8": (4, 2, 32), "C4:C4": (4, 2, 32)}
mtypes = {"C4xC4": ["C4xC2"] * 3, "C8xC2": ["C4xC2", "C8", "C8"], "D8": ["C8", "D4", "D4"], "C4:C4": ["C4xC2"] * 3}
ref = {"C4xC2": C4xC2, "C8": C8, "D4": D4, "Q8": Q8, "C2^3": E8}
def type_of(G, M):
    Hs = G.subgroup(M)
    return next(nm for nm, Rg in ref.items() if is_iso(Hs, Rg))
for name, (phi_, im_, aut_) in exp17.items():
    G = groups16[name]
    d, Phi, A, K, im = data16[name]
    assert (d, len(Phi), im, len(A)) == (2, phi_, im_, aut_)
    assert Phi == G.gen([G.pw(g, 2) for g in range(16)])
    assert sorted(type_of(G, M) for M in maximal_subgroups(G, Phi)) == mtypes[name]
G = groups16["C4xC4"]
xx, yy = G.i((1, 0)), G.i((0, 1))
al = next(f for f in data16["C4xC4"][2] if (f[xx], f[yy]) == (yy, G.i((3, 3))))
assert al[G.i((1, 1))] == G.i((3, 0)) and order_of(al) % 3 == 0 and G.m(G.pw(G.i((3, 3)), 3), G.invt[yy]) == xx
assert len(data16["C4xC4"][3]) == 16
G = groups16["C8xC2"]
xx, yy = G.i((1, 0)), G.i((0, 1))
assert sum(1 for g in range(16) if G.ordt[g] == 8) == 8
assert sorted(g for g in range(16) if G.ordt[g] == 2) == sorted([G.i((4, 0)), yy, G.i((4, 1))])
assert any((f[xx], f[yy]) == (G.i((1, 1)), yy) for f in data16["C8xC2"][2])
cosy = frozenset(G.i((2 * k, 1)) for k in range(4))
assert all(G.ordt[g] != 8 for g in cosy) and all(frozenset(f[g] for g in cosy) == cosy for f in data16["C8xC2"][2])
G = D8
assert all(G.pw(G.i((a, 1)), 2) == G.e for a in range(8))
assert any((f[rho], f[t]) == (rho, G.i((1, 1))) for f in data16["D8"][2])
G = E16
a_, b_ = G.i((1, 0)), G.i((0, 1))
a2, b2 = G.pw(a_, 2), G.pw(b_, 2)
assert G.conj(b_, a_) == G.invt[a_] and {a2, b2} <= set(G.centre())
for (m_, l_) in G.elts:
    sq = G.pw(G.i((m_, l_)), 2)
    assert sq == (G.pw(a_, 2 * m_) if l_ % 2 == 0 else b2)
assert sum(1 for g in range(16) if G.pw(g, 2) == a2) == 4 and sum(1 for g in range(16) if G.pw(g, 2) == b2) == 8
PhiE = data16["C4:C4"][1]
assert PhiE == frozenset({G.e, a2, b2, G.T[a2][b2]}) and all(G.ordt[g] == 4 for g in range(16) if g not in PhiE)
aPhi = frozenset(G.T[a_][h] for h in PhiE)
assert all(f[a2] == a2 and frozenset(f[g] for g in aPhi) == aPhi for f in data16["C4:C4"][2])
ab_ = G.T[a_][b_]
assert G.pw(ab_, 2) == b2 and G.conj(ab_, a_) == G.invt[a_]
assert any((f[a_], f[b_]) == (a_, ab_) for f in data16["C4:C4"][2])
table14 = {"C16": (1, 8, 1), "C8xC2": (2, 16, 2), "C4xC4": (2, 96, 6), "C4xC2xC2": (3, 192, 24), "C2^4": (4, 20160, 20160),
           "D8": (2, 32, 2), "Q16": (2, 32, 2), "SD16": (2, 16, 1), "M16": (2, 16, 2), "C4:C4": (2, 32, 2),
           "(C4xC2):C2": (2, 32, 2), "C2xD4": (3, 64, 8), "C2xQ8": (3, 192, 24), "C4oD4": (3, 48, 6)}
for name, (d_, aut_, im_) in table14.items():
    d, Phi, A, K, im = data16[name]
    assert (d, len(A), im) == (d_, aut_, im_)
    assert (2 ** (d * (4 - d)) * gl_order(d, 2)) % len(A) == 0
assert [2 ** (d * (4 - d)) * gl_order(d, 2) for d in (1, 2, 3, 4)] == [8, 96, 1344, 20160]
assert sorted(nm for nm, v in table14.items() if v[1] % 3 == 0) == sorted(["C4xC4", "C4xC2xC2", "C2^4", "C2xQ8", "C4oD4"])
assert sum(1 for v in table14.values() if v[1] & (v[1] - 1) == 0) == 9
Gs = groups16["SD16"]
assert sorted(type_of(Gs, M) for M in maximal_subgroups(Gs, data16["SD16"][1])) == ["C8", "D4", "Q8"]
ok("x.grp.pgroups.automorphisms.17", "the four groups by hand and the table of fourteen")
print("all checks passed")
