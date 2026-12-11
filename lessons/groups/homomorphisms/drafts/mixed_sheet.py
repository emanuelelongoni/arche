"""Checks of the concrete claims in 13-mixed-sheet.md.

Run from anywhere: python3 lessons/groups/homomorphisms/checks/mixed_sheet.py
Plain Python, no imports beyond the standard library.
Permutations are tuples on the points 1..n and compose right to left, as in the
lesson: mul(p, q) applies q first, then p.
Homomorphisms out of a finite group are counted by brute force: every choice of
images of a generating set is tried, the map is built along the edges g -> g s of
the Cayley graph, a choice is kept exactly when no edge gives two different values,
and every kept map is then checked on all pairs of elements.
"""
from fractions import Fraction
from itertools import product
from math import gcd

U = "x.grp.homs.mixed-sheet."


def report(n, text):
    print(f"{U}{n:02d}: {text}")


# ---------------------------------------------------------------------------
# Finite groups


class Group:
    def __init__(self, name, elements, mul, e):
        self.name, self.el, self.mul, self.e = name, list(elements), mul, e
        self.index = {x: i for i, x in enumerate(self.el)}
        assert len(self.index) == len(self.el), name

    def __len__(self):
        return len(self.el)

    def inv(self, x):
        for y in self.el:
            if self.mul(x, y) == self.e:
                return y
        raise ValueError

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def power(self, x, k):
        y = self.e
        for _ in range(k):
            y = self.mul(y, x)
        return y

    def closure(self, gens):
        s, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in s:
                        s.add(y)
                        new.append(y)
            frontier = new
        return frozenset(s)

    def is_abelian(self, sub=None):
        xs = list(sub) if sub is not None else self.el
        return all(self.mul(a, b) == self.mul(b, a) for a in xs for b in xs)

    def centre(self):
        return frozenset(z for z in self.el if all(self.mul(z, g) == self.mul(g, z) for g in self.el))

    def is_normal(self, sub):
        return all(self.mul(self.mul(g, n), self.inv(g)) in sub for g in self.el for n in sub)

    def subgroups(self, k=2):
        subs = set()
        for gens in product(self.el, repeat=k):
            subs.add(self.closure(gens))
        return subs

    def normal_subgroups(self, k=2):
        return {s for s in self.subgroups(k) if self.is_normal(s)}

    def order_profile(self, sub=None):
        xs = list(sub) if sub is not None else self.el
        prof = {}
        for x in xs:
            o = self.order(x)
            prof[o] = prof.get(o, 0) + 1
        return dict(sorted(prof.items()))


def homs(G, gens, H):
    """All homomorphisms G -> H, as dicts, by brute force over images of gens."""
    found = []
    for imgs in product(H.el, repeat=len(gens)):
        f, frontier, ok = {G.e: H.e}, [G.e], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, h in zip(gens, imgs):
                    y, v = G.mul(x, g), H.mul(f[x], h)
                    if y in f:
                        if f[y] != v:
                            ok = False
                            break
                    else:
                        f[y] = v
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok and len(f) == len(G):
            assert all(f[G.mul(a, b)] == H.mul(f[a], f[b]) for a in G.el for b in G.el)
            found.append(f)
    return found


def kernel(G, H, f):
    return frozenset(x for x in G.el if f[x] == H.e)


def image(f):
    return frozenset(f.values())


def quotient(G, N):
    """G/N as a Group whose elements are cosets (frozensets)."""
    cosets = []
    seen = set()
    for g in G.el:
        if g not in seen:
            c = frozenset(G.mul(g, n) for n in N)
            cosets.append(c)
            seen |= c
    rep = {c: next(iter(c)) for c in cosets}
    find = {x: c for c in cosets for x in c}

    def m(a, b):
        return find[G.mul(rep[a], rep[b])]

    return Group(f"{G.name}/N", cosets, m, find[G.e])


def same_invariants(A, B):
    return len(A) == len(B) and A.order_profile() == B.order_profile() and A.is_abelian() == B.is_abelian()


# Models -------------------------------------------------------------------

def cyclic(n):
    return Group(f"C{n}", range(n), lambda a, b: (a + b) % n, 0)


def direct(G, H):
    return Group(f"{G.name}x{H.name}", [(a, b) for a in G.el for b in H.el],
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e))


def pmul(p, q):
    return tuple(p[q[i] - 1] for i in range(len(q)))


def pid(n):
    return tuple(range(1, n + 1))


def cyc(n, *cycles):
    p = pid(n)
    for c in reversed(cycles):
        q = list(pid(n))
        for i, a in enumerate(c):
            q[a - 1] = c[(i + 1) % len(c)]
        p = pmul(tuple(q), p)
    return p


def sign(p):
    n, seen, s = len(p), set(), 1
    for i in range(1, n + 1):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j - 1]
            length += 1
        if length % 2 == 0:
            s = -s
    return s


def perm_group(name, gens):
    n = len(gens[0])
    tmp = Group(name, [pid(n)], pmul, pid(n))
    return Group(name, sorted(tmp.closure(gens)), pmul, pid(n))


def sym(n):
    gens = [cyc(n, tuple(range(1, n + 1))), cyc(n, (1, 2))] if n > 2 else [cyc(n, (1, 2))]
    return perm_group(f"S{n}", gens)


def dihedral(n):
    """D_n of order 2n on the vertices 1..n: r = (1 2 ... n), s the reflection fixing 1."""
    r = cyc(n, tuple(range(1, n + 1)))
    s = tuple([1] + [n + 2 - i for i in range(2, n + 1)])
    G = perm_group(f"D{n}", [r, s])
    assert len(G) == 2 * n
    assert pmul(pmul(s, r), s) == G.inv(r)
    return G, r, s


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, MINUS = (1, 0, 0, 0), (-1, 0, 0, 0)
QI, QJ, QK = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
Q8 = Group("Q8", [ONE, MINUS, QI, qmul(MINUS, QI), QJ, qmul(MINUS, QJ), QK, qmul(MINUS, QK)], qmul, ONE)
assert qmul(QI, QJ) == QK and qmul(QJ, QI) == qmul(MINUS, QK)


def gl2(p):
    def m(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)
    els = [x for x in product(range(p), repeat=4) if (x[0] * x[3] - x[1] * x[2]) % p]
    return Group(f"GL2(F{p})", els, m, (1, 0, 0, 1))


def det(x, p):
    return (x[0] * x[3] - x[1] * x[2]) % p


def heis(p):
    def m(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)
    return Group(f"H{p}", list(product(range(p), repeat=3)), m, (0, 0, 0))


S3, S4 = sym(3), sym(4)
A4 = Group("A4", [p for p in S4.el if sign(p) == 1], pmul, pid(4))
V4inS4 = frozenset([pid(4), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))])
S3gens = [cyc(3, (1, 2, 3)), cyc(3, (1, 2))]
S4gens = [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))]
A4gens = [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))]
D5, r5, s5 = dihedral(5)
D6, r6, s6 = dihedral(6)
Q8gens = [QI, QJ]
C2, C3, C4, C5, C6 = (cyclic(n) for n in (2, 3, 4, 5, 6))

# ---------------------------------------------------------------------------
# Exercise 1: Hom(D5, S3) and Hom(S3, D5)

h = homs(D5, [r5, s5], S3)
assert len(h) == 4
assert sorted(len(image(f)) for f in h) == [1, 2, 2, 2]
h2 = homs(S3, S3gens, D5)
assert len(h2) == 6
assert sorted(len(image(f)) for f in h2) == [1, 2, 2, 2, 2, 2]
assert len(D5.normal_subgroups()) == 3 and len(S3.normal_subgroups()) == 3
report(1, "Hom(D5, S3) = 4 (three of image order 2), Hom(S3, D5) = 6 (five of image order 2); normal subgroups 3 and 3")

# Exercise 2: homomorphisms C6 -> Q8
h = homs(C6, [1], Q8)
assert len(h) == 2 and {f[1] for f in h} == {ONE, MINUS}
assert {q for q in Q8.el if Q8.power(q, 6) == ONE} == {ONE, MINUS}
assert Q8.power(QI, 6) == MINUS  # so q^(x+6) = -q^x for q = i
report(2, "Hom(C6, Q8) = 2 (generator to 1 or -1); i^6 = -1, so the rule is not well defined for q = i")

# Exercise 3: centres
assert S3.centre() == frozenset([pid(3)])
assert {sign(p) for p in S3.el} == {1, -1}
assert A4.centre() == frozenset([pid(4)])
assert A4.is_abelian(V4inS4) and V4inS4 <= frozenset(A4.el)
report(3, "Z(S3) = 1 and the sign is onto {1, -1}; V4 <= A4 abelian, Z(A4) = 1")

# Exercise 4: identify quotients
C44 = direct(C4, C4)
N = frozenset([(0, 0), (2, 2)])
assert C44.is_normal(N) and C44.closure([(2, 2)]) == N
f = {x: ((x[0] - x[1]) % 4, x[1] % 2) for x in C44.el}
C42 = direct(C4, C2)
assert all(f[C44.mul(a, b)] == C42.mul(f[a], f[b]) for a in C44.el for b in C44.el)
assert kernel(C44, C42, f) == N and image(f) == frozenset(C42.el)
assert same_invariants(quotient(C44, N), C42)
# (b): Z^2 / <(2,4), (0,6)>, checked on a box
B = range(-40, 41)
lattice = {(2 * u, 4 * u + 6 * v) for u in range(-30, 31) for v in range(-40, 41)}
fb = lambda x, y: (x % 2, (y - 2 * x) % 6)
for x in B:
    for y in B:
        assert (fb(x, y) == (0, 0)) == ((x, y) in lattice)
assert {fb(x, y) for x in range(2) for y in range(6)} == set(product(range(2), range(6)))
assert all(fb(x1 + x2, y1 + y2) == ((fb(x1, y1)[0] + fb(x2, y2)[0]) % 2, (fb(x1, y1)[1] + fb(x2, y2)[1]) % 6)
           for x1 in range(-5, 6) for y1 in range(-5, 6) for x2 in range(-5, 6) for y2 in range(-5, 6))
assert abs(2 * 6 - 4 * 0) == 12
# (c): the dyadic fractions in [0, 1) with denominator dividing 2^k number 2^k
for k in range(8):
    fr = {Fraction(a, 2 ** k) % 1 for a in range(-300, 300)}
    assert len(fr) == 2 ** k
# (d): x -> |x| on a sample of non-zero rationals
sample = [Fraction(a, b) for a in range(-6, 7) if a for b in range(1, 7)]
assert all(abs(x * y) == abs(x) * abs(y) for x in sample for y in sample)
assert {x for x in sample if abs(x) == 1} == {Fraction(1), Fraction(-1)}
report(4, "(C4xC4)/<(2,2)> ~ C4xC2 by (x-y, y mod 2); Z^2/<(2,4),(0,6)> ~ C2xC6 (kernel checked on a box); "
          "2^k dyadic classes; |xy| = |x||y| with kernel {1,-1}")

# Exercise 5: A4 has no chain of normal subgroups with prime indices
nA4 = A4.normal_subgroups()
assert sorted(len(n) for n in nA4) == [1, 4, 12]
report(5, "normal subgroups of A4 have orders 1, 4, 12, so no chain with prime indices")

# Exercise 6: which subgroups are characteristic
# D6: tau(r) = r, tau(s) = rs is an automorphism carrying <r^2, s> to <r^2, rs>
taus = [f for f in homs(D6, [r6, s6], D6) if f[r6] == r6 and f[s6] == pmul(r6, s6)]
assert len(taus) == 1 and len(image(taus[0])) == 12
tau = taus[0]
r2 = pmul(r6, r6)
Hs = D6.closure([r2, s6])
Hrs = D6.closure([r2, pmul(r6, s6)])
assert len(Hs) == 6 and Hs != Hrs and frozenset(tau[x] for x in Hs) == Hrs and D6.is_normal(Hs)
assert frozenset(x for x in D6.el if D6.order(x) in (1, 3)) == D6.closure([r2]) and len(D6.closure([r2])) == 3
C62 = direct(C6, C2)
g = {x: (x[0], (x[0] + x[1]) % 2) for x in C62.el}
assert all(g[C62.mul(a, b)] == C62.mul(g[a], g[b]) for a in C62.el for b in C62.el)
assert len(image(g)) == 12 and g[(3, 0)] == (3, 1)
C3S3 = direct(C3, S3)
comms = {C3S3.mul(C3S3.mul(x, y), C3S3.mul(C3S3.inv(x), C3S3.inv(y))) for x in C3S3.el for y in C3S3.el}
A3 = frozenset(p for p in S3.el if sign(p) == 1)
assert comms == {(0, p) for p in A3}
report(6, "tau(r)=r, tau(s)=rs carries <r^2,s> to <r^2,rs> in D6; <r^2> = elements of order dividing 3; "
          "(x,y)->(x,x+y) moves (3,0) to (3,1) in C6xC2; commutators of C3xS3 are 1xA3")

# Exercise 7: isomorphic subgroups and quotients
NA = frozenset((0, p) for p in A3)
MC = frozenset((c, pid(3)) for c in C3.el)
assert C3S3.is_normal(NA) and C3S3.is_normal(MC) and len(NA) == len(MC) == 3
QA, QC = quotient(C3S3, NA), quotient(C3S3, MC)
assert QA.is_abelian() and not QC.is_abelian() and max(QA.order(x) for x in QA.el) == 6
R = D6.closure([r6])
assert D6.is_normal(R) and D6.is_normal(Hs) and len(R) == len(Hs) == 6
assert D6.is_abelian(R) and not D6.is_abelian(Hs)
report(7, "in C3xS3: A3x1 and 1xC3 normal of order 3, quotients C6 and S3; in D6: <r> ~ C6 and <r^2,s> ~ S3, both of index 2")

# Exercise 8: homomorphisms into and out of Q8
C42gens = [(1, 0), (0, 1)]
h = homs(C42, C42gens, Q8)
assert len(h) == 16 and not any(len(image(f)) == 8 for f in h)
Q8C2 = direct(Q8, C2)
assert Q8C2.order_profile() == {1: 1, 2: 3, 4: 12}
h = homs(C42, C42gens, Q8C2)
assert len(h) == 64 and sum(1 for f in h if len(image(f)) == 8) == 24
h = homs(Q8, Q8gens, C42)
assert len(h) == 16 and not any(len(image(f)) == 8 for f in h)
assert C42.order_profile() == {1: 1, 2: 3, 4: 4}
report(8, "Hom(C4xC2, Q8) = 16, none injective; Hom(C4xC2, Q8xC2) = 64, 24 injective; Hom(Q8, C4xC2) = 16, none injective")

# Exercise 10: D6 modulo <r^2>
K = D6.closure([r2])
r3 = pmul(r2, r6)
H = frozenset([pid(6), r3, s6, pmul(r3, s6)])
assert D6.closure(list(H)) == H and D6.is_abelian(H) and all(D6.order(x) <= 2 for x in H)
assert D6.is_normal(K) and H & K == frozenset([pid(6)])
assert len({pmul(a, b) for a in H for b in K}) == 12
assert same_invariants(quotient(D6, K), direct(C2, C2))
report(10, "in D6: K = <r^2> normal of order 3, H = {e, r^3, s, r^3 s} ~ V4, H cap K = 1, HK = D6, D6/K ~ V4")

# Exercise 11
assert len(homs(D5, [r5, s5], C5)) == 1
C15 = cyclic(15)
h = homs(C15, [1], S3)
assert any(f[1] == cyc(3, (1, 2, 3)) for f in h) and len(h) == 3
Rot5 = D5.closure([r5])
assert D5.is_normal(Rot5) and len(Rot5) == 5 and not D5.is_abelian()
report(11, "Hom(D5, C5) is trivial; C15 -> S3 with 1 -> (1 2 3) is a homomorphism; D5 is non-abelian with <r> cyclic normal of index 2")

# Exercise 12: extending homomorphisms from 6Z
assert sorted({(6 * x) % 4 for x in range(4)}) == [0, 2]
sixth = {S3.power(x, 6) for x in S3.el}
assert sixth == {pid(3)}
assert sorted({(6 * x) % 5 for x in range(5)}) == list(range(5))
report(12, "6Z -> Z/4: 2 of 4 extend; 6Z -> S3: 1 of 6 extends; 6Z -> C5: all 5 extend")

# Exercise 13: central quotients of products
Q8C2 = direct(Q8, C2)
N1 = frozenset([(ONE, 0), (MINUS, 1)])
assert Q8C2.is_normal(N1) and same_invariants(quotient(Q8C2, N1), Q8)
phi = {x: (x[0] if x[1] == 0 else qmul(MINUS, x[0])) for x in Q8C2.el}
assert all(phi[Q8C2.mul(a, b)] == qmul(phi[a], phi[b]) for a in Q8C2.el for b in Q8C2.el)
assert kernel(Q8C2, Q8, phi) == N1 and image(phi) == frozenset(Q8.el)
D4, r4, s4 = dihedral(4)
D4C2 = direct(D4, C2)
rr = pmul(r4, r4)
N2 = frozenset([(pid(4), 0), (rr, 1)])
psi = {x: (x[0] if x[1] == 0 else pmul(rr, x[0])) for x in D4C2.el}
assert all(psi[D4C2.mul(a, b)] == pmul(psi[a], psi[b]) for a in D4C2.el for b in D4C2.el)
assert kernel(D4C2, D4, psi) == N2 and image(psi) == frozenset(D4.el)
assert not same_invariants(D4, Q8)
N3 = Q8C2.closure([(QI, 1)])
assert len(N3) == 4 and Q8C2.is_normal(N3)
q3 = quotient(Q8C2, N3)
assert len(q3) == 4 and all(q3.order(x) <= 2 for x in q3.el)
report(13, "(Q8xC2)/<(-1,b)> ~ Q8 and (D4xC2)/<(r^2,b)> ~ D4 by the maps with those kernels; (Q8xC2)/<(i,b)> has order 4 and exponent 2")

# Exercise 14: Z[1/2] with f(x) = -2x
a = Fraction(-1, 3)
assert -a + (-2 * a) == 1
den = a.denominator
while den % 2 == 0:
    den //= 2
assert den != 1
report(14, "in Z[1/2] with f(x) = -2x, -a + f(a) = -3a = 1 forces a = -1/3, whose denominator is not a power of 2")

# Exercise 15
C3S3 = direct(C3, S3)
eps = {x: (x[0], 0 if sign(x[1]) == 1 else 1) for x in C3S3.el}
C3C2 = direct(C3, C2)
assert all(eps[C3S3.mul(a, b)] == C3C2.mul(eps[a], eps[b]) for a in C3S3.el for b in C3S3.el)
assert image(eps) == frozenset(C3C2.el) and C3C2.order((1, 1)) == 6
assert kernel(C3S3, C3C2, eps) == frozenset((0, p) for p in A3)
C222 = direct(direct(C2, C2), C2)
assert max(len(C222.closure([x, y])) for x in C222.el for y in C222.el) == 4
assert max(len(image(f)) for f in homs(Q8, Q8gens, C4)) == 2
report(15, "(c, s) -> (c, sign s) maps C3xS3 onto C3xC2 ~ C6 with kernel 1xA3; two elements of C2^3 generate at most 4; "
           "every image of Q8 in C4 has at most 2 elements")

# Exercise 16: Q8 in SL2(F3) is normal in GL2(F3)
G48 = gl2(3)
assert len(G48) == 48
SL = frozenset(x for x in G48.el if det(x, 3) == 1)
assert len(SL) == 24 and G48.is_normal(SL)
Q = frozenset(x for x in SL if G48.power(x, 4) == (1, 0, 0, 1))
assert len(Q) == 8 and G48.closure(list(Q)) == Q and G48.is_normal(Q)
assert G48.order_profile(Q) == {1: 1, 2: 1, 4: 6}
assert gcd(8, 3) == 1
report(16, "|GL2(F3)| = 48, |SL2(F3)| = 24 normal; the 8 matrices of SL2(F3) with A^4 = I form a subgroup, normal in GL2(F3)")

# Exercise 17: the diagonal of C3 x C3
C33 = direct(C3, C3)
Dg = frozenset((k, k) for k in range(3))
assert C33.is_normal(Dg)
assert {a for (a, b) in Dg if b == 0} == {0} and {b for (a, b) in Dg if a == 0} == {0}
assert len(quotient(C33, Dg)) == 3 and len(C33) == 9
report(17, "diagonal of C3xC3: N_A = N_B = 1, (C3xC3)/N has order 3, C3xC3 has order 9")

# Exercise 18: the Heisenberg group
for p in (3, 5):
    Hp = heis(p)
    assert Hp.centre() == frozenset((0, 0, c) for c in range(p))
    fp = {x: (x[0], x[1]) for x in Hp.el}
    assert all(fp[Hp.mul(a, b)] == ((a[0] + b[0]) % p, (a[1] + b[1]) % p) for a in Hp.el for b in Hp.el)
    assert {x for x in Hp.el if fp[x] == (0, 0)} == Hp.centre()
    assert Hp.inv((1, 2, 1)) == ((-1) % p, (-2) % p, (-1 + 2) % p)
H3 = heis(3)
x, y = (1, 0, 0), (0, 1, 0)
assert H3.mul(H3.mul(x, y), H3.mul(H3.inv(x), H3.inv(y))) == (0, 0, 1)
assert H3.closure([x, y]) == frozenset(H3.el)
assert len(homs(H3, [x, y], C3)) == 9
assert len(homs(H3, [x, y], S3)) == 9
report(18, "Z(H_p) = {(0,0,c)} and (a,b,c) -> (a,b) has kernel Z(H_p) for p = 3, 5; [x,y] = (0,0,1); "
           "Hom(H_3, C3) = 9, Hom(H_3, S3) = 9")

# Exercise 19: the infinite dihedral group as maps of Z
s_ = lambda t: -t
t_ = lambda t: 1 - t
for n in range(-50, 51):
    assert s_(s_(n)) == n and t_(t_(n)) == n and s_(t_(n)) == n - 1
report(19, "s(x) = -x and t(x) = 1 - x are involutions of Z and st(x) = x - 1 (checked for |x| <= 50)")

# Exercise 20
GL22 = gl2(2)
assert len(GL22) == 6 and GL22.order_profile() == {1: 1, 2: 3, 3: 2}
assert len(homs(Q8, Q8gens, GL22)) == 10
assert len(homs(S4, S4gens, Q8)) == 2
assert len(homs(A4, A4gens, D6)) == 3
assert sum(1 for x in D6.el if D6.order(x) == 3) == 2 and not same_invariants(A4, D6)
assert sorted(len(n) for n in S4.normal_subgroups()) == [1, 4, 12, 24]
report(20, "Hom(Q8, GL2(F2)) = 10, Hom(S4, Q8) = 2, Hom(A4, D6) = 3")

# Exercise 21: Z with f = -1 and N = 2Z
assert all((-n) % 2 == n % 2 for n in range(-10, 11))
report(21, "x -> -x induces the identity on Z/2Z")

# Exercise 22: End(S4)
h = homs(S4, S4gens, S4)
assert len(h) == 58
by_kernel = {}
for f in h:
    by_kernel[len(kernel(S4, S4, f))] = by_kernel.get(len(kernel(S4, S4, f)), 0) + 1
assert by_kernel == {1: 24, 4: 24, 12: 9, 24: 1}
assert sum(1 for x in S4.el if S4.order(x) == 2) == 9
inner = {tuple(pmul(pmul(g, x), S4.inv(g)) for x in S4.el) for g in S4.el}
auts = {tuple(f[x] for x in S4.el) for f in h if len(kernel(S4, S4, f)) == 1}
assert auts == inner and len(inner) == 24
six = {Hh for Hh in S4.subgroups() if len(Hh) == 6}
stabs = {frozenset(p for p in S4.el if p[i - 1] == i) for i in range(1, 5)}
assert six == stabs
for i in range(1, 5):
    for j in range(i + 1, 5):
        k, l = [m for m in range(1, 5) if m not in (i, j)]
        Hk = frozenset(p for p in S4.el if p[k - 1] == k)
        Hl = frozenset(p for p in S4.el if p[l - 1] == l)
        assert Hk & Hl == frozenset([pid(4), cyc(4, (i, j))])
report(22, "End(S4) = 58: kernels 1, V4, A4, S4 give 24, 24, 9, 1; the 24 automorphisms are the conjugations; "
           "the subgroups of order 6 are the 4 point stabilisers, two of which meet in a transposition subgroup")

# Exercise 23: surjections onto V4 and the kernels
V4 = direct(C2, C2)
D4gens = [r4, s4]
table = []
for G, gens in ((Q8, Q8gens), (D4, D4gens), (C42, C42gens), (C222, [((1, 0), 0), ((0, 1), 0), ((0, 0), 1)])):
    hh = homs(G, gens, V4)
    epi = [f for f in hh if len(image(f)) == 4]
    kers = {kernel(G, V4, f) for f in epi}
    normal_v4 = {Nn for Nn in G.normal_subgroups(k=3) if len(Nn) * 4 == len(G)
                 and all(q == 1 or q == 2 for q in quotient(G, Nn).order_profile())}
    assert kers == normal_v4
    assert len(epi) == 6 * len(kers)
    table.append((G.name, len(hh), len(epi), len(kers)))
assert [t[1:] for t in table] == [(16, 6, 1), (16, 6, 1), (16, 6, 1), (64, 42, 7)]
hh = homs(C42, C42gens, C4)
epi = [f for f in hh if len(image(f)) == 4]
assert len(hh) == 8 and len(epi) == 4 and len({kernel(C42, C4, f) for f in epi}) == 2
C33 = direct(C3, C3)
assert len(homs(C33, [(1, 0), (0, 1)], C3)) == 9
assert sum(1 for Ss in C33.subgroups() if len(Ss) == 3) == 4
epi = [f for f in homs(S4, S4gens, S3) if len(image(f)) == 6]
assert len(epi) == 6
report(23, "onto V4: Q8, D4, C4xC2 give 16 homs, 6 onto, 1 kernel; C2^3 gives 64, 42, 7; C4xC2 onto C4: 4 with 2 kernels; "
           "Hom(Z^2, C3) via (Z/3)^2 is 9 with 4 kernels of index 3; S4 onto S3: 6")

print("mixed_sheet: all assertions passed")
