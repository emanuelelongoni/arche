"""Checks of the concrete claims in lessons/techniques/pass-through-a-characteristic-subgroup.md.

Run from the repository root:
    python3 lessons/techniques/checks/pass-through-a-characteristic-subgroup.py
Plain Python; sympy is used only to list primes.

Conventions. A permutation of 1..n is stored as a tuple p on 0..n-1 with p[i] the image of i,
and pmul(p, q) is "p after q": the lesson's product pq, composed right to left. A 2 x 2 matrix
over F_p is a tuple (a, b, c, d) for [[a, b], [c, d]]. A finite group is built by closing a
list of generators under a multiplication. Subgroups are listed by closing up joins of cyclic
subgroups; automorphisms of a subgroup are found by trying every assignment of images to a
generating set and building the map element by element. "Normal" and "characteristic" are
decided from these lists directly, so nothing here uses the move that the lesson teaches.
"""
from itertools import product
from math import gcd

from sympy import primerange


def done(unit):
    print("ok", unit)


# --- finite groups ----------------------------------------------------------------------
class Group:
    def __init__(self, gens, mul, e, name=""):
        self.mul, self.e, self.name = mul, e, name
        seen, todo = {e}, [e]
        while todo:
            g = todo.pop()
            for x in gens:
                h = mul(g, x)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        self.els = sorted(seen)
        self.all = frozenset(seen)
        self.gens = list(gens)
        self.n = len(self.els)
        self._inv = {}
        for g in self.els:
            if g in self._inv:
                continue
            x = g
            while True:
                y = mul(x, g)
                if y == e:
                    self._inv[g] = x
                    self._inv[x] = g
                    break
                x = y
            if g == e:
                self._inv[e] = e
        self._subs = None
        self._ord = {}

    def inv(self, g):
        return self._inv[g]

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def order(self, g):
        if g not in self._ord:
            k, x = 1, g
            while x != self.e:
                x, k = self.mul(x, g), k + 1
            self._ord[g] = k
        return self._ord[g]

    def gen(self, S):
        S = list(S)
        seen, todo = {self.e}, [self.e]
        while todo:
            g = todo.pop()
            for x in S:
                h = self.mul(g, x)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        return frozenset(seen)

    def subgroups(self):
        if self._subs is None:
            cyc = {self.gen([g]) for g in self.els}
            subs, frontier = set(cyc), set(cyc)
            while frontier:
                new = set()
                for H in frontier:
                    for C in cyc:
                        if not C <= H:
                            K = self.gen(H | C)
                            if K not in subs:
                                new.add(K)
                subs |= new
                frontier = new
            self._subs = sorted(subs, key=lambda H: (len(H), sorted(H)))
        return self._subs

    def is_normal(self, H, within=None):
        A = self.els if within is None else within
        return all(self.conj(g, h) in H for g in A for h in H)

    def centre(self, H=None):
        H = self.all if H is None else H
        return frozenset(z for z in H if all(self.mul(z, h) == self.mul(h, z) for h in H))

    def derived(self, H=None):
        H = self.els if H is None else list(H)
        return self.gen({self.mul(self.mul(a, b), self.mul(self.inv(a), self.inv(b))) for a in H for b in H})

    def normaliser(self, H, within=None):
        A = self.els if within is None else within
        return frozenset(g for g in A if all(self.conj(g, h) in H for h in H))

    def centraliser(self, x, within=None):
        A = self.els if within is None else within
        return frozenset(g for g in A if self.mul(g, x) == self.mul(x, g))

    def normal_subgroups(self):
        return [H for H in self.subgroups() if self.is_normal(H)]

    def minimal_normal(self):
        ns = [H for H in self.normal_subgroups() if len(H) > 1]
        return [H for H in ns if not any(K < H for K in ns)]

    def sylows(self, p, H=None):
        H = self.all if H is None else frozenset(H)
        m = len(H)
        q = 1
        while m % p == 0:
            m //= p
            q *= p
        return [K for K in self.subgroups() if len(K) == q and K <= H]


def small_gens(G, H):
    H = frozenset(H)
    gens, cur = [], frozenset([G.e])
    for h in sorted(H, key=lambda x: (-G.order(x), x)):
        if h not in cur:
            gens.append(h)
            cur = G.gen(gens)
        if cur == H:
            break
    return gens


def automorphisms(G, H):
    """All automorphisms of the subgroup H of G, as dicts."""
    H = frozenset(H)
    gens = small_gens(G, H)
    cands = [[x for x in sorted(H) if G.order(x) == G.order(g)] for g in gens]
    out = []
    for imgs in product(*cands):
        f, todo, ok = {G.e: G.e}, [G.e], True
        while todo and ok:
            x = todo.pop()
            for g, im in zip(gens, imgs):
                y, fy = G.mul(x, g), G.mul(f[x], im)
                if y in f:
                    if f[y] != fy:
                        ok = False
                        break
                else:
                    f[y] = fy
                    todo.append(y)
        if ok and len(f) == len(H) and len(set(f.values())) == len(H):
            out.append(f)
    return out


def is_char(G, K, H, auts=None):
    auts = automorphisms(G, H) if auts is None else auts
    return all(frozenset(f[k] for k in K) == frozenset(K) for f in auts)


def is_nilpotent(G, H):
    """A finite group is nilpotent iff it has one Sylow p-subgroup for each prime p."""
    H = frozenset(H)
    primes = [p for p in primerange(2, len(H) + 1) if len(H) % p == 0]
    return all(len(G.sylows(p, H)) == 1 for p in primes)


def fitting_by_search(G):
    nil = [N for N in G.normal_subgroups() if is_nilpotent(G, N)]
    big = max(nil, key=len)
    assert all(N <= big for N in nil)
    return big


def O_p(G, p, H=None):
    syl = G.sylows(p, H)
    return frozenset.intersection(*syl)


# --- concrete groups ----------------------------------------------------------------------
def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def sign(p):
    seen, s = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        if length % 2 == 0:
            s = -s
    return s


def sym(n):
    return Group([perm(n, (1, 2)), perm(n, tuple(range(1, n + 1)))], pmul, tuple(range(n)), f"S{n}")


def alt(n):
    return Group([perm(n, (1, 2, i)) for i in range(3, n + 1)], pmul, tuple(range(n)), f"A{n}")


def dihedral(n):
    """D_n of order 2n, acting on the vertices 0..n-1 of an n-gon."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    D = Group([r, s], pmul, tuple(range(n)), f"D{n}")
    D.r, D.s = r, s
    D.rot = lambda k: tuple((i + k) % n for i in range(n))
    return D


def cyclic(n):
    return Group([1 % n], lambda a, b: (a + b) % n, 0, f"C{n}")


def semidirect(m, n, t):
    """C_m x| C_n with the generator of C_n acting as x -> t x."""
    assert pow(t, n, m) == 1 % m

    def mul(a, b):
        return ((a[0] + pow(t, a[1], m) * b[0]) % m, (a[1] + b[1]) % n)
    return Group([(1, 0), (0, 1)], mul, (0, 0), f"C{m}:C{n}(t={t})")


def direct(A, B):
    def mul(a, b):
        return (A.mul(a[0], b[0]), B.mul(a[1], b[1]))
    gens = [(g, B.e) for g in A.gens] + [(A.e, g) for g in B.gens]
    return Group(gens, mul, (A.e, B.e), A.name + "x" + B.name)


def mat_mul3(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)


def det3(m):
    return (m[0] * m[3] - m[1] * m[2]) % 3


I2 = (1, 0, 0, 1)
MINUS_I = (2, 0, 0, 2)
GL = Group([m for m in product(range(3), repeat=4) if det3(m)], mat_mul3, I2, "GL2(F3)")
SL = frozenset(m for m in GL.els if det3(m) == 1)
S3, S4, A4, A5 = sym(3), sym(4), alt(4), alt(5)
A4_in_S4 = frozenset(A4.els)
V4 = frozenset([perm(4), perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))])
D4, D5, D6 = dihedral(4), dihedral(5), dihedral(6)
Q8 = Group([(0, 2, 1, 0), (1, 1, 1, 2)], mat_mul3, I2, "Q8")      # the matrices i, j of Q8 in SL2(F3)


def as_group(G, H, name=""):
    """The subgroup H of G as a group in its own right."""
    return Group(small_gens(G, H), G.mul, G.e, name)


# --- Problem 1 -----------------------------------------------------------------------------
for n in range(3, 13):
    D = dihedral(n)
    R = D.gen([D.r])
    for K in D.subgroups():
        if K <= R:
            assert D.is_normal(K)
c123 = perm(4, (1, 2, 3))
assert A4.conj(c123, perm(4, (1, 2), (3, 4))) == perm(4, (1, 4), (2, 3))
assert not A4.is_normal(A4.gen([perm(4, (1, 2), (3, 4))]))
assert S4.is_normal(V4) and A4.is_normal(V4)
done("Problem 1: subgroups of the rotations of D_n (n <= 12) are normal; <(12)(34)> is not normal in A_4")

# --- Problem 2 -----------------------------------------------------------------------------
assert len(Q8.centre()) == 2 and Q8.centre() == frozenset([I2, MINUS_I])
for G, N in [(Q8, Q8.all), (GL, Q8.all), (as_group(GL, SL), Q8.all)]:
    assert G.is_normal(N)
    z = [x for x in G.centre() if G.order(x) == 2]
    assert z, G.name
QC2 = direct(Q8, cyclic(2))
assert QC2.is_normal(frozenset((q, 0) for q in Q8.els))
assert any(QC2.order(x) == 2 for x in QC2.centre())
assert D4.centre() == frozenset([D4.e, D4.rot(2)])
assert A4.centre() == frozenset([A4.e])
autV = automorphisms(A4, V4)
assert len(autV) == 6
assert not any(is_char(A4, K, V4, autV) for K in A4.subgroups() if len(K) == 2)
done("Problem 2: Z(Q_8) has order 2; central involutions in Q_8, SL_2(F_3), GL_2(F_3), Q_8 x C_2; Z(D_4) = <r^2>; Z(A_4) = 1; V_4 has no characteristic subgroup of order 2")

# --- Problem 3 -----------------------------------------------------------------------------
series, H = [len(SL)], SL
while len(H) > 1:
    H = GL.derived(H)
    series.append(len(H))
assert series == [24, 8, 2, 1], series
A = GL.derived(GL.derived(SL))
assert A == frozenset([I2, MINUS_I]) and GL.is_normal(A)
done("Problem 3: derived series of SL_2(F_3) has orders 24, 8, 2, 1, with last non-trivial term {I, -I}")

# --- eg-klein-four-in-s4 -------------------------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.eg-klein-four-in-s4"
assert S4.is_normal(A4_in_S4) and len(A4_in_S4) == 12
assert sorted(S4.order(x) for x in A4_in_S4) == [1] + [2] * 3 + [3] * 8
four_in_A4 = [K for K in S4.subgroups() if len(K) == 4 and K <= A4_in_S4]
assert four_in_A4 == [V4]
assert is_char(S4, V4, A4_in_S4) and S4.is_normal(V4)
assert S4.derived(A4_in_S4) == V4
type22 = frozenset(x for x in S4.els if S4.order(x) == 2 and all(x[i] != i for i in range(4)))
assert V4 == type22 | {S4.e} and len(type22) == 3                   # e and all elements of type (2, 2)
four_in_S4 = [K for K in S4.subgroups() if len(K) == 4]
cyc4 = [K for K in four_in_S4 if any(S4.order(x) == 4 for x in K)]
assert len(four_in_S4) == 7 and len(cyc4) == 3 and len(four_in_S4) - len(cyc4) == 4
done(U)

# --- eg-quaternion-subgroup-of-gl2-f3 ------------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.eg-quaternion-subgroup-of-gl2-f3"
assert GL.n == 48 == (9 - 1) * (9 - 3) and len(SL) == 24 and GL.is_normal(SL)
assert {det3(m) for m in GL.els} == {1, 2}
tr = lambda m: (m[0] + m[3]) % 3
for A_ in SL:   # Cayley-Hamilton: A^2 = tA - I
    assert mat_mul3(A_, A_) == tuple((tr(A_) * a - b) % 3 for a, b in zip(A_, I2))
assert {m for m in SL if mat_mul3(m, m) == I2} == {I2, MINUS_I}
order4 = [m for m in SL if GL.order(m) == 4]
assert len(order4) == 6 and set(order4) == {m for m in SL if tr(m) == 0}
assert sum(1 for m in SL if m[0] == 0 and tr(m) == 0) == 2
assert sum(1 for m in SL if m[0] in (1, 2) and tr(m) == 0) == 4
assert not any(GL.order(m) == 8 for m in SL) and {t * t % 3 for t in range(3)} == {0, 1}
Q = frozenset(m for m in SL if GL.order(m) in (1, 2, 4, 8))
assert len(Q) == 8 and GL.gen(Q) == Q and Q == Q8.all
assert [K for K in GL.subgroups() if len(K) == 8 and K <= SL] == [Q]
assert is_char(GL, Q, SL) and GL.is_normal(Q)
assert sum(1 for K in GL.subgroups() if len(K) == 8) == 7
assert sum(1 for K in GL.subgroups() if len(K) == 16) == 3 and not any(len(K) == 32 for K in GL.subgroups())
assert sorted(GL.order(m) for m in Q) == [1, 2] + [4] * 6
assert all(24 % GL.order(m) == 0 for m in SL) and not any(GL.order(m) >= 16 for m in SL)   # no order 16 or more
order4_GL = [m for m in GL.els if GL.order(m) == 4]                 # second attack, objection 1
assert len(order4_GL) == 6 and set(order4_GL) <= SL and GL.gen(order4_GL) == Q
eight = [K for K in GL.subgroups() if len(K) == 8]
cyc8 = [K for K in eight if any(GL.order(x) == 8 for x in K)]
dih8 = [K for K in eight if sorted(GL.order(x) for x in K) == [1] + [2] * 5 + [4] * 2
        and any(GL.mul(x, y) != GL.mul(y, x) for x in K for y in K)]  # 5 involutions, non-abelian: D_4
quat8 = [K for K in eight if sorted(GL.order(x) for x in K) == [1, 2] + [4] * 6]
assert len(cyc8) == 3 and len(dih8) == 3 and quat8 == [Q] and len(cyc8) + len(dih8) + len(quat8) == 7
done(U)

# --- eg-minimal-normal-is-elementary-abelian ---------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.eg-minimal-normal-is-elementary-abelian"
assert A4.minimal_normal() == [V4] and S4.minimal_normal() == [V4]
assert GL.minimal_normal() == [frozenset([I2, MINUS_I])]
assert A5.minimal_normal() == [A5.all] and A5.derived() == A5.all
for G in (A4, S4, GL):
    for M in G.minimal_normal():
        assert G.derived(M) == frozenset([G.e])                       # abelian
        assert len({G.order(x) for x in M if x != G.e}) == 1          # prime exponent
done(U + " (instances A_4, S_4, GL_2(F_3), A_5)")

# --- eg-fitting-subgroup ---------------------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.eg-fitting-subgroup"
for G in (S4, A4, D6, GL, as_group(GL, SL, "SL2(F3)")):
    F = fitting_by_search(G)
    primes = [p for p in primerange(2, G.n + 1) if G.n % p == 0]
    prod = G.gen(frozenset().union(*[O_p(G, p) for p in primes]))
    assert F == prod, G.name
    assert len(F) == eval("*".join(str(len(O_p(G, p))) for p in primes))
assert fitting_by_search(S4) == V4 and fitting_by_search(GL) == Q
done(U + " (instances S_4, A_4, D_6, GL_2(F_3), SL_2(F_3))")

# --- eg-order-pqr ---------------------------------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.eg-order-pqr"
P60 = list(primerange(2, 60))
for p, q, r in ((p, q, r) for p in P60 for q in P60 for r in P60 if p < q < r):
    assert p * q * (r - 1) + r * (q - 1) + q * (p - 1) + 1 == p * q * r + (q - 1) * (r - 1) > p * q * r
    assert set(d for d in (1, p, q, p * q) if d % r == 1) <= {1, p * q}       # n_r is 1 or pq
    assert all(d == 1 or d >= r for d in (1, p, r, p * r) if d % q == 1)


def n_sylow_prime(G, r):
    return sum(1 for x in G.els if G.order(x) == r) // (r - 1)


order30 = [cyclic(30), dihedral(15), direct(cyclic(5), S3), direct(cyclic(3), D5)]
others = [dihedral(21), semidirect(7, 6, 3), direct(semidirect(7, 3, 2), cyclic(2)), direct(S3, cyclic(7)),
          direct(dihedral(7), cyclic(3)), cyclic(42), dihedral(33), direct(dihedral(11), cyclic(3)),
          dihedral(35), direct(dihedral(5), cyclic(7)), direct(dihedral(7), cyclic(5)),
          cyclic(105), direct(semidirect(7, 3, 2), cyclic(5))]
for G in order30 + others:
    r = max(p for p in primerange(2, G.n + 1) if G.n % p == 0)
    assert n_sylow_prime(G, r) == 1, G.name
done(U + " (inequality for p < q < r < 60; groups of order 30, 42, 66, 70, 105)")

# --- eg-normaliser-of-a-sylow-normaliser ------------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.eg-normaliser-of-a-sylow-normaliser"
SLG = as_group(GL, SL, "SL2(F3)")
for G in (S4, A4, D6, SLG):
    for p in (2, 3):
        for P in G.sylows(p):
            M = G.normaliser(P)
            assert G.normaliser(M) == M
P3 = S4.gen([c123])
M3 = S4.normaliser(P3)
assert M3 == frozenset(x for x in S4.els if x[3] == 3) and len(M3) == 6
done(U + " (instances S_4, A_4, D_6, SL_2(F_3))")

# --- false-normal-in-the-middle-will-do --------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.false-normal-in-the-middle-will-do"


def nn_witnesses(G, need_char=False):
    out = []
    for N in G.normal_subgroups():
        if need_char and not is_char(G, N, G.all):
            continue
        for K in G.subgroups():
            if K < N and G.is_normal(K, N) and not G.is_normal(K):
                out.append((K, N))
    return out


r, s = D4.r, D4.s
N4 = frozenset([D4.e, D4.rot(2), s, pmul(D4.rot(2), s)])
assert D4.is_normal(N4) and D4.gen([s]) < N4 and D4.is_normal(D4.gen([s]), N4)
assert D4.conj(r, s) == pmul(D4.rot(2), s) and not D4.is_normal(D4.gen([s]))
assert pmul(s, D4.inv(r)) == pmul(r, s)
for G in (S3, Q8, D5):
    assert nn_witnesses(G) == [], G.name
assert S3.normal_subgroups() == sorted([frozenset([S3.e]), S3.gen([perm(3, (1, 2, 3))]), S3.all], key=lambda H: (len(H), sorted(H)))
assert nn_witnesses(D4) and not nn_witnesses(D4, need_char=True)
assert {N for _, N in nn_witnesses(D4)} == {N4, frozenset([D4.e, D4.rot(2), pmul(r, s), pmul(D4.rot(3), s)])}
alpha = {}
for k in range(4):
    alpha[D4.rot(k)] = D4.rot(k)
    alpha[pmul(D4.rot(k), s)] = pmul(D4.rot(k), pmul(r, s))
assert all(alpha[D4.mul(x, y)] == D4.mul(alpha[x], alpha[y]) for x in D4.els for y in D4.els)
assert frozenset(alpha[x] for x in N4) == frozenset([D4.e, D4.rot(2), pmul(r, s), pmul(D4.rot(3), s)])
assert is_char(A4, V4, A4.all) and nn_witnesses(A4, need_char=True)
autD4 = automorphisms(D4, D4.all)
charD4 = [K for K in D4.subgroups() if is_char(D4, K, D4.all, autD4)]
assert set(charD4) == {frozenset([D4.e]), D4.centre(), D4.gen([r]), D4.all}
assert D4.centre() == D4.gen([D4.rot(2)])
for C in charD4[:-1]:                                   # {e}, Z(D_4), <r>: every subgroup is normal in D_4
    assert all(D4.is_normal(K) for K in D4.subgroups() if K <= C)
cr = {x: D4.conj(r, x) for x in N4}
assert cr[s] == pmul(D4.rot(2), s) and cr[pmul(D4.rot(2), s)] == s and cr[D4.rot(2)] == D4.rot(2)
done(U)

# --- false-a-chosen-subgroup-will-do -----------------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.false-a-chosen-subgroup-will-do"


def sylow_witnesses(G, proper=True):
    out = []
    for N in G.normal_subgroups():
        if len(N) == 1 or (proper and N == G.all):
            continue
        for p in primerange(2, len(N) + 1):
            if len(N) % p == 0:
                for P in G.sylows(p, N):
                    if not G.is_normal(P):
                        out.append((P, N))
    return out


for G in (S3, D4, Q8, D5):
    assert sylow_witnesses(G) == [], G.name
assert sylow_witnesses(S3, proper=False)
N6 = frozenset([D6.rot(k) for k in (0, 2, 4)] + [pmul(D6.rot(k), D6.s) for k in (0, 2, 4)])
P6 = D6.gen([D6.s])
assert D6.is_normal(N6) and len(automorphisms(D6, N6)) == 6 and D6.derived(N6) != frozenset([D6.e])
assert P6 in D6.sylows(2, N6) and D6.conj(D6.r, D6.s) == pmul(D6.rot(2), D6.s) and not D6.is_normal(P6)
assert D6.gen([pmul(D6.rot(2), D6.s)]) in D6.sylows(2, N6)
assert P3 in S4.sylows(3, A4_in_S4) and not S4.is_normal(P3)
done(U)

# --- false-the-middle-group-need-not-be-normal ---------------------------------------------------
U = "tech.pass-through-a-characteristic-subgroup.false-the-middle-group-need-not-be-normal"
H12 = S3.gen([perm(3, (1, 2))])
assert not S3.is_normal(H12) and S3.normaliser(H12) == H12
assert [K for K in S4.subgroups() if len(K) == 3 and K <= M3] == [P3]
assert is_char(S4, P3, M3) and not S4.is_normal(P3)
done(U)

# --- Near techniques ----------------------------------------------------------------------------
S4C2 = direct(S4, cyclic(2))
NS4 = frozenset((x, 0) for x in S4.els)
assert S4C2.is_normal(NS4)
for P in S4C2.sylows(2, NS4):
    core = frozenset.intersection(*[frozenset(S4C2.conj(g, h) for h in P) for g in S4C2.els])
    assert core == O_p(S4C2, 2, NS4) == frozenset((x, 0) for x in V4)
ds, H = [24], S4.all
while len(H) > 1:
    H = S4.derived(H)
    ds.append(len(H))
assert ds == [24, 12, 4, 1] and S4.derived(A4_in_S4) == V4
S3C3 = direct(S3, cyclic(3))
dser, H = [S3C3.all], S3C3.all
while len(H) > 1:
    H = S3C3.derived(H)
    dser.append(H)
assert [len(X) for X in dser] == [18, 3, 1]
A3x1 = frozenset((x, 0) for x in S3.gen([perm(3, (1, 2, 3))]))
oneC3 = frozenset((S3.e, k) for k in range(3))
assert dser[1] == A3x1 and S3C3.derived(A3x1) == frozenset([S3C3.e])     # last non-trivial term, abelian
three = [K for K in S3C3.subgroups() if len(K) == 3]
assert len(three) == 4                                                    # all cyclic, being of prime order
assert {K for K in three if S3C3.is_normal(K)} == {A3x1, oneC3}
done("Near techniques: cores in S_4 x C_2 equal O_2(S_4); derived series of S_4 is 24, 12, 4, 1; "
     "in S_3 x C_3 the derived series is 18, 3, 1, ending in A_3 x 1, one of 4 subgroups of order 3, 2 of them normal")

# --- Exercises ------------------------------------------------------------------------------
D12 = dihedral(12)
R12 = D12.gen([D12.r])
normal_in_R = [K for K in D12.subgroups() if K <= R12 and D12.is_normal(K)]
assert len(normal_in_R) == 6 and sorted(len(K) for K in normal_in_R) == [1, 2, 3, 4, 6, 12]
two = [K for K in D12.subgroups() if len(K) == 2]
assert len(two) == 13 and sum(1 for K in two if not D12.is_normal(K)) == 12
for k in range(12):
    assert D12.conj(D12.r, pmul(D12.rot(k), D12.s)) == pmul(D12.rot(k + 2), D12.s)
    assert D12.conj(D12.s, D12.rot(k)) == D12.rot(-k)                  # s r^d s^-1 = r^-d
assert sorted(len(K) for K in D12.subgroups() if K <= R12) == [1, 2, 3, 4, 6, 12]
assert all(K == D12.gen([D12.rot(12 // len(K))]) for K in D12.subgroups() if K <= R12)
done("x.tech.pass-through-a-characteristic-subgroup.01")

assert [d % 5 for d in (1, 3, 9)] == [1, 3, 4]
for G in (cyclic(45), direct(cyclic(3), cyclic(15))):
    assert n_sylow_prime(G, 5) == 1
done("x.tech.pass-through-a-characteristic-subgroup.02")

K = N4
assert D4.is_normal(K) and len(K) == 4 and D4.derived(K) == frozenset([D4.e])
autK = automorphisms(D4, K)
assert len(autK) == 6                                     # every permutation of the three involutions
assert any(f[s] == D4.rot(2) for f in autK) and any(f[s] == pmul(D4.rot(2), s) for f in autK)
assert not D4.is_normal(D4.gen([s]))
done("x.tech.pass-through-a-characteristic-subgroup.03")

for G in (S4, A4, D6, GL):
    for N in G.normal_subgroups():
        for p in primerange(2, len(N) + 1):
            if len(N) % p == 0:
                for P in G.sylows(p, N):
                    if G.is_normal(P, N):
                        assert G.is_normal(P)
done("x.tech.pass-through-a-characteristic-subgroup.04 (instances S_4, A_4, D_6, GL_2(F_3))")

syl2 = S4.sylows(2)
assert len(syl2) == 3
P = S4.gen([perm(4, (1, 2, 3, 4)), perm(4, (1, 3))])
assert P in syl2 and perm(4, (2, 3)) not in P
assert S4.conj(perm(4, (1, 2)), perm(4, (1, 2, 3, 4))) == perm(4, (1, 3, 4, 2))
assert S4.conj(perm(4, (1, 2)), perm(4, (1, 3))) == perm(4, (2, 3))
P_conj = S4.gen([perm(4, (1, 3, 4, 2)), perm(4, (2, 3))])
assert frozenset(S4.conj(perm(4, (1, 2)), x) for x in P) == P_conj and P_conj in syl2 and P_conj != P
core = frozenset.intersection(*syl2)
assert core == V4 and all(V4 <= Q_ for Q_ in syl2)
largest = max((K for K in S4.normal_subgroups() if K <= P), key=len)
assert largest == V4
transp = [x for x in S4.els if S4.order(x) == 2 and sign(x) == -1]
four_cycles = [x for x in S4.els if S4.order(x) == 4]
assert len(transp) == 6 and len(four_cycles) == 6 and S4.gen(transp) == S4.all
for x in transp + four_cycles:                                     # each class is a cycle type
    assert frozenset(S4.conj(g, x) for g in S4.els) == frozenset(transp if x in transp else four_cycles)
assert {S4.mul(x, x) for x in four_cycles} == V4 - {S4.e} and len(four_cycles) + 3 + 1 == 10 > 8
for Q_ in syl2:
    assert not Q_ <= A4_in_S4 and Q_ & A4_in_S4 == V4
    assert all(K <= A4_in_S4 for K in S4.normal_subgroups() if K <= Q_)
done("x.tech.pass-through-a-characteristic-subgroup.05")


def fitting_of_sub(G, N):
    N = frozenset(N)
    cands = [K for K in G.subgroups() if K <= N and G.is_normal(K, N) and is_nilpotent(G, K)]
    big = max(cands, key=len)
    assert all(K <= big for K in cands)
    return big


for G, N in ((S4, A4_in_S4), (S4, V4), (GL, SL)):
    assert fitting_of_sub(G, N) == fitting_by_search(G) & N
done("x.tech.pass-through-a-characteristic-subgroup.06 (instances A_4 and V_4 in S_4, SL_2(F_3) in GL_2(F_3))")

for G in (S4, D6):
    for N in G.normal_subgroups():
        for p in primerange(2, len(N) + 1):
            if len(N) % p == 0:
                for P in G.sylows(p, N):
                    NP = G.normaliser(P)
                    assert frozenset(G.mul(a, b) for a in N for b in NP) == G.all
done("x.tech.pass-through-a-characteristic-subgroup.07 (instances S_4, D_6)")

assert [d for d in (1, 2, 3, 6) if d % 5 == 1] == [1, 6] and [d for d in (1, 2, 5, 10) if d % 3 == 1] == [1, 10]
assert 6 * 4 + 10 * 2 == 44 > 30 and (5 - 1) % 3 != 0
assert [d for d in (1, 2, 3, 6) if d % 5 == 1] == [1, 6]           # line (8): 6 divides 6 and is 1 mod 5
G42 = semidirect(7, 6, 3)                                            # second attack, objection 4
assert G42.n == 42 and len(G42.sylows(3)) == 7 and len(G42.sylows(7)) == 1
for G in order30:
    assert n_sylow_prime(G, 5) == 1 and n_sylow_prime(G, 3) == 1
    P3_ = G.gen([x for x in G.els if G.order(x) == 3])
    P5_ = G.gen([x for x in G.els if G.order(x) == 5])
    H = frozenset(G.mul(a, b) for a in P3_ for b in P5_)
    assert len(H) == 15 and G.gen(H) == H and G.is_normal(H)
    assert any(G.order(x) == 15 for x in H)                 # cyclic
    assert all(x in H for x in G.els if G.order(x) % 2 == 1)  # the other route: odd order lies in H
    assert sum(1 for K in G.subgroups() if len(K) == 5 and K <= H) == 1
    assert sum(1 for K in G.subgroups() if len(K) == 3 and K <= H) == 1
done("x.tech.pass-through-a-characteristic-subgroup.08 (the four groups of order 30)")

D8 = dihedral(8)
rho, sig = D8.r, D8.s
N8 = D8.gen([D8.rot(2), sig])
assert len(N8) == 8 and D8.is_normal(N8) and D8.derived(N8) != frozenset([D8.e])
assert D8.conj(sig, D8.rot(2)) == D8.rot(6) and D8.order(D8.rot(2)) == 4
cyc4_N = [K for K in D8.subgroups() if len(K) == 4 and K <= N8 and any(D8.order(x) == 4 for x in K)]
assert cyc4_N == [D8.gen([D8.rot(2)])] and D8.is_normal(cyc4_N[0])
klein = [K for K in D8.subgroups() if len(K) == 4 and all(D8.order(x) <= 2 for x in K)]
assert len(klein) == 4 and all(D8.rot(4) in K for K in klein)
assert not any(D8.is_normal(K) for K in klein)
for a in range(8):
    assert D8.conj(rho, pmul(D8.rot(a), sig)) == pmul(D8.rot(a + 2), sig)
kleinN = [K for K in klein if K <= N8]
assert len(kleinN) == 2 and frozenset(D8.conj(rho, x) for x in kleinN[0]) == kleinN[1]
D4C2 = direct(D4, cyclic(2))
N_ = frozenset((x, 0) for x in D4.els)
c4 = [K for K in D4C2.subgroups() if len(K) == 4 and K <= N_ and any(D4C2.order(x) == 4 for x in K)]
assert len(c4) == 1 and D4C2.is_normal(c4[0])
done("x.tech.pass-through-a-characteristic-subgroup.09 (part (a) in D_8 and D_4 x C_2; the witness in (b))")

for G in (D6, direct(S3, cyclic(3)), direct(S3, S3)):
    found = 0
    for N in G.normal_subgroups():
        if len(N) == 6 and G.derived(N) != frozenset([G.e]):          # a normal copy of S_3
            found += 1
            C = frozenset(g for g in G.els if all(G.mul(g, x) == G.mul(x, g) for x in N))
            assert G.is_normal(C) and C & N == frozenset([G.e])
            assert frozenset(G.mul(a, b) for a in N for b in C) == G.all
    assert found, G.name
done("x.tech.pass-through-a-characteristic-subgroup.10 (instances D_6, S_3 x C_3, S_3 x S_3)")

classes = {frozenset(A4.conj(g, x) for g in A4.els) for x in A4.els}
assert sorted(len(c) for c in classes) == [1, 3, 4, 4]
assert [len(N) for N in A4.normal_subgroups()] == [1, 4, 12] and A4.minimal_normal() == [V4]
L = A4.gen([perm(4, (1, 2), (3, 4))])
assert A4.is_normal(L, V4) and not A4.is_normal(L)
for G in (A4, S4):                       # minimal normal V_4: no L of order 2 inside it is normal in G
    assert V4 in G.minimal_normal()
    two_in_V4 = [K for K in G.subgroups() if K < V4 and len(K) == 2]
    assert len(two_in_V4) == 3 and not any(G.is_normal(K) for K in two_in_V4)
assert A5.minimal_normal() == [A5.all] and A5.normal_subgroups() == [frozenset([A5.e]), A5.all]   # simple M
done("x.tech.pass-through-a-characteristic-subgroup.11")

for G in (S4, A4, A5):
    for M in G.minimal_normal():
        assert G.derived(M) in (frozenset([G.e]), M) and G.centre(M) in (frozenset([G.e]), M)
        assert G.is_normal(G.derived(M)) and G.is_normal(G.centre(M))
done("x.tech.pass-through-a-characteristic-subgroup.12 (instances S_4, A_4, A_5)")


def translation(G, g):
    idx = {x: i for i, x in enumerate(G.els)}
    return tuple(idx[G.mul(g, x)] for x in G.els)


def odd_m_groups(k):
    """Groups of order k*m, m odd, m <= 7, built here."""
    out = []
    for m in (1, 3, 5, 7):
        if k == 2:
            out += [cyclic(2 * m)] + ([dihedral(m)] if m >= 3 else [])
        else:
            out += [cyclic(4 * m)] + [semidirect(m, 4, t) for t in sorted({2, m - 1}) if 1 < t < m and pow(t, 4, m) == 1]
    return out


groups13 = odd_m_groups(2) + [direct(S3, cyclic(3))]
for G in groups13:
    m = G.n // 2
    t = next(x for x in G.els if G.order(x) == 2)
    assert sign(translation(G, t)) == -1
    assert any(len(H) == m and G.is_normal(H) for H in G.subgroups())
done("x.tech.pass-through-a-characteristic-subgroup.13 (groups of order 2m, m = 1, 3, 5, 7, and S_3 x C_3)")

groups14 = odd_m_groups(4)
assert sorted(G.n for G in groups14) == [4, 12, 12, 20, 20, 20, 28, 28]
for G in groups14:
    m = G.n // 4
    g = next(x for x in G.els if G.order(x) == 4)
    assert sign(translation(G, g)) == -1
    odd = frozenset(x for x in G.els if G.order(x) % 2 == 1)
    assert len(odd) == m and G.gen(odd) == odd and G.is_normal(odd)
    H = frozenset(x for x in G.els if sign(translation(G, x)) == 1)
    assert len(H) == 2 * m and odd <= H
done("x.tech.pass-through-a-characteristic-subgroup.14 (groups of order 4m with an element of order 4, m = 1, 3, 5, 7)")

# Exercise 15
c124 = perm(4, (1, 2, 4))
assert S4.conj(perm(4, (3, 4)), c123) == c124
assert P3 in S4.sylows(3, A4_in_S4) and not S4.is_normal(P3)
maxA4 = [K for K in S4.subgroups() if K < A4_in_S4 and not any(K < X < A4_in_S4 for X in S4.subgroups())]
assert P3 in maxA4 and not any(len(K) == 6 and K <= A4_in_S4 for K in S4.subgroups())
assert S4.centraliser(c123, A4.els) == P3 and S4.normaliser(P3, A4.els) == P3
assert len(S4.sylows(3, A4_in_S4)) == 4
for G, N in ((S4, A4_in_S4), (GL, SL)):
    maxN = [K for K in G.subgroups() if K < N and not any(K < X < N for X in G.subgroups())]
    yes = [G.centre(N), O_p(G, 2, N), O_p(G, 3, N), frozenset.intersection(*maxN),
           G.gen([x for x in N if G.order(x) == 2])]
    assert all(G.is_normal(Y) for Y in yes)
a = perm(4, (1, 2), (3, 4)); b = A4.conj(c123, a); c = A4.conj(c123, b)
assert len({a, b, c}) == 3 and A4.conj(c123, c) == a and {a, b, c} == V4 - {A4.e}
assert [K for K in A4.subgroups() if K < V4 and len(K) == 2] and not any(
    A4.is_normal(K) for K in A4.subgroups() if K < V4 and len(K) == 2)
done("x.tech.pass-through-a-characteristic-subgroup.15 (the witnesses; the 'yes' items in S_4 > A_4 and GL_2(F_3) > SL_2(F_3))")

print("all checks passed")
