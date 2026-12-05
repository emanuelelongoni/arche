"""Checks for lessons/techniques/recognise-a-product-from-inside.md.

Plain Python, no external packages. Every finite group is built concretely
(permutations, pairs with a twisted product, matrices over F_p, residues) and
subgroups, normality, intersections, product sets, centres and element orders
are found by brute force. Each assertion names the unit it checks; one line is
printed per unit checked.

Permutations act on 1..n and compose right to left: (st)(i) = s(t(i)).
"""

from fractions import Fraction
from itertools import product
from math import gcd

# ---------------------------------------------------------------------------
# A small toolkit for finite groups


class Grp:
    def __init__(self, elements, mul, name=""):
        self.E = list(elements)
        self.mul = mul
        self.name = name
        self.n = len(self.E)
        self.e = next(x for x in self.E if all(mul(x, y) == y for y in self.E[:8]) and mul(x, x) == x)
        assert all(mul(self.e, y) == y and mul(y, self.e) == y for y in self.E)
        self.inv = {}
        for x in self.E:
            if x in self.inv:
                continue
            y = next(y for y in self.E if mul(x, y) == self.e)
            self.inv[x] = y
            self.inv[y] = x

    def m(self, *xs):
        r = self.e
        for x in xs:
            r = self.mul(r, x)
        return r

    def conj(self, g, x):
        return self.m(g, x, self.inv[g])

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y = self.mul(y, x)
            k += 1
        return k

    def gen(self, gens):
        S = {self.e}
        frontier = [self.e]
        gens = list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return frozenset(S)

    def is_normal(self, S):
        return all(self.conj(g, s) in S for g in self.E for s in S)

    def prod(self, A, B):
        return frozenset(self.mul(a, b) for a in A for b in B)

    def centre(self):
        return frozenset(z for z in self.E if all(self.mul(z, g) == self.mul(g, z) for g in self.E))

    def abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.E for y in self.E)

    def subgroups(self):
        """All subgroups. Every subgroup is the join of its cyclic subgroups, so start from the
        cyclic subgroups and keep joining a known subgroup with a cyclic one until nothing new
        appears."""
        subs = {frozenset([self.e])}
        for x in self.E:
            subs.add(self.gen([x]))
        cyc = list(subs)
        for A in cyc:
            for B in cyc:
                subs.add(self.gen(list(A) + list(B)))
        changed = True
        while changed:
            changed = False
            cur = list(subs)
            for A in cur:
                for B in cyc:
                    if not B <= A:
                        C = self.gen(list(A) + list(B))
                        if C not in subs:
                            subs.add(C)
                            changed = True
        return subs

    def count_order(self, k):
        return sum(1 for x in self.E if self.order(x) == k)


def cyclic(n):
    return Grp(range(n), lambda a, b: (a + b) % n, f"C{n}")


def direct(G, H):
    return Grp([(g, h) for g in G.E for h in H.E], lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])),
               f"{G.name}x{H.name}")


def dihedral(n):
    """D_n of order 2n: (i, f) stands for r^i s^f, with s r s^-1 = r^-1."""
    def mul(x, y):
        i, f = x
        j, g = y
        return ((i + (j if f == 0 else -j)) % n, (f + g) % 2)
    return Grp([(i, f) for i in range(n) for f in range(2)], mul, f"D{n}")


def dicyclic(m):
    """Dic_m of order 4m: (i, f) stands for a^i b^f with a^(2m) = e, b^2 = a^m, b a b^-1 = a^-1."""
    def mul(x, y):
        i, f = x
        j, g = y
        if f == 0:
            return ((i + j) % (2 * m), g)
        if g == 0:
            return ((i - j) % (2 * m), 1)
        return ((i - j + m) % (2 * m), 0)
    return Grp([(i, f) for i in range(2 * m) for f in range(2)], mul, f"Dic{m}")


def semidirect_cyclic(m, k, t):
    """C_m x| C_k, the generator of C_k acting on C_m as x -> t x (needs t^k = 1 mod m)."""
    assert pow(t, k, m) == 1 % m
    def mul(x, y):
        return ((x[0] + pow(t, x[1], m) * y[0]) % m, (x[1] + y[1]) % k)
    return Grp([(x, y) for x in range(m) for y in range(k)], mul, f"C{m}:{t}C{k}")


def perm(n, *cycles):
    img = list(range(1, n + 1))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            img[a - 1] = b
    return tuple(img)


def pmul(s, t):
    return tuple(s[t[i] - 1] for i in range(len(s)))


def all_perms(n):
    from itertools import permutations
    return [tuple(p) for p in permutations(range(1, n + 1))]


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
        s *= (-1) ** (length - 1)
    return s


def symmetric(n):
    return Grp(all_perms(n), pmul, f"S{n}")


def alternating(n):
    return Grp([p for p in all_perms(n) if sign(p) == 1], pmul, f"A{n}")


def is_iso_by_map(G, H, f):
    """f: dict from G to H; check it is a bijective homomorphism."""
    if len(set(f.values())) != G.n or H.n != G.n:
        return False
    return all(f[G.mul(x, y)] == H.mul(f[x], f[y]) for x in G.E for y in G.E)


def ok(unit, note=""):
    print(f"ok  {unit}" + (f"  ({note})" if note else ""))


# ---------------------------------------------------------------------------
# Standard groups

S3, S4, A4 = symmetric(3), symmetric(4), alternating(4)
e4 = S4.e
V = frozenset([e4, perm(4, [1, 2], [3, 4]), perm(4, [1, 3], [2, 4]), perm(4, [1, 4], [2, 3])])
stab4 = frozenset(p for p in S4.E if p[3] == 4)

# ---------------------------------------------------------------------------
# The three opening problems (not units)

assert S4.gen(V) == V and S4.is_normal(V)
assert S4.gen(stab4) == stab4 and len(stab4) == 6
assert V & stab4 == {e4}
assert S4.prod(V, stab4) == frozenset(S4.E)
assert not S4.is_normal(stab4)
assert S4.conj(perm(4, [1, 4]), perm(4, [1, 2])) == perm(4, [2, 4])
assert S4.centre() == {e4}
partner = {perm(4, [1, 4], [2, 3]): 1, perm(4, [2, 4], [1, 3]): 2, perm(4, [3, 4], [1, 2]): 3}
for h in stab4:
    for v, i in partner.items():
        assert partner[S4.conj(h, v)] == h[i - 1]
VxS3 = direct(Grp(sorted(V), pmul), S3)
assert len(VxS3.centre()) == 4
ok("Problem 1", "S4 = V x| Stab(4), faithful action, not V x S3")

assert [d for d in (1, 3, 9) if d % 5 == 1] == [1] and [d for d in (1, 5) if d % 3 == 1] == [1]
C45, C3C3C5 = cyclic(45), direct(direct(cyclic(3), cyclic(3)), cyclic(5))
assert C45.count_order(45) > 0 and C3C3C5.abelian() and max(C3C3C5.order(x) for x in C3C3C5.E) == 15
ok("Problem 2", "n_5 = n_3 = 1 for order 45")


def upper(p):
    els = [(a, b, d) for a in range(1, p) for b in range(p) for d in range(1, p)]
    mul = lambda x, y: ((x[0] * y[0]) % p, (x[0] * y[1] + x[1] * y[2]) % p, (x[2] * y[2]) % p)
    return Grp(els, mul, f"B{p}")


for p in (5, 7):
    B = upper(p)
    U = frozenset(x for x in B.E if x[0] == 1 and x[2] == 1)
    T = frozenset(x for x in B.E if x[1] == 0)
    assert B.is_normal(U) and U & T == {B.e} and B.prod(U, T) == frozenset(B.E)
    for (a, b, d) in B.E:  # the factorisation u(b/d) diag(a, d)
        assert B.mul((1, b * pow(d, -1, p) % p, 1), (a, 0, d)) == (a, b, d)
    for (a, _, d) in T:
        for x in range(p):  # diag(a, d) u(x) diag(a, d)^-1 = u(a x / d)
            assert B.conj((a, 0, d), (1, x, 1)) == (1, a * x * pow(d, -1, p) % p, 1)
    assert not B.is_normal(T) and not B.abelian()
    assert B.conj((1, 1, 1), (2, 0, 1)) == (2, (1 - 2) % p, 1)
ok("Problem 3", "checked over F_5 and F_7")

# The cue (not a unit): the elements of order dividing m need not be the only subgroup of their order.
C2C4 = direct(cyclic(2), cyclic(4))
A2 = frozenset(x for x in C2C4.E if C2C4.mul(x, x) == C2C4.e)
assert len(A2) == 4 and len([S for S in C2C4.subgroups() if len(S) == 4]) == 3
ok("The cue", "in C2 x C4 the elements with a^2 = e form one of three subgroups of order 4")

# The move (not a unit): S3 x S3 with N = S3 x 1 and H the diagonal. N is normal, N cap H = e, NH = G,
# H is not normal, and still G is abstractly isomorphic to N x H (both factors are copies of S3).
S3S3 = direct(S3, S3)
Nm = frozenset((x, S3.e) for x in S3.E)
Hd = frozenset((x, x) for x in S3.E)
assert S3S3.gen(Hd) == Hd and S3S3.is_normal(Nm) and not S3S3.is_normal(Hd)
assert Nm & Hd == {S3S3.e} and S3S3.prod(Nm, Hd) == frozenset(S3S3.E)
ok("The move", "S3 x S3: N = S3 x 1, H the diagonal, H not normal, G still isomorphic to N x H")

# ---------------------------------------------------------------------------
# Worked instances

U_ = "tech.recognise-a-product-from-inside.eg-hexagon"
D6 = dihedral(6)
r = lambda i: (i % 6, 0)
s = (0, 1)
rot = D6.gen([r(1)])
H1 = D6.gen([s])
assert len(rot) == 6 and D6.is_normal(rot) and rot & H1 == {D6.e} and D6.prod(rot, H1) == frozenset(D6.E), U_
assert D6.conj(s, r(1)) == r(-1) and D6.conj(r(1), s) == (2, 1) and not D6.is_normal(H1), U_
Z = D6.gen([r(3)])
tri = D6.gen([r(2), s])
assert Z == D6.centre() and tri == frozenset([r(0), r(2), r(4), s, (2, 1), (4, 1)]), U_
assert D6.is_normal(Z) and D6.is_normal(tri) and Z & tri == {D6.e} and D6.prod(Z, tri) == frozenset(D6.E), U_
assert not D6.gen(list(tri)) == D6.gen([]) and not all(D6.mul(x, y) == D6.mul(y, x) for x in tri for y in tri), U_
C3 = D6.gen([r(2)])
K4 = frozenset([r(0), r(3), s, (3, 1)])
assert D6.gen(K4) == K4 and all(D6.order(x) <= 2 for x in K4), U_
assert D6.is_normal(C3) and C3 & K4 == {D6.e} and D6.prod(C3, K4) == frozenset(D6.E), U_
assert D6.conj(r(3), r(2)) == r(2) and D6.conj(s, r(2)) == r(-2) and not D6.is_normal(K4), U_
ok(U_)

U_ = "tech.recognise-a-product-from-inside.eg-order-pq (instances)"
for (p, q) in [(2, 3), (2, 5), (3, 5), (3, 7), (5, 11)]:
    assert [d for d in (1, p) if d % q == 1] == [1], U_
    ts = [t for t in range(2, q) if pow(t, p, q) == 1]
    assert bool(ts) == ((q - 1) % p == 0), U_
    for t in ts:
        G = semidirect_cyclic(q, p, t)
        Q = frozenset((x, 0) for x in range(q))
        P = G.gen([(0, 1)])
        assert G.n == p * q and G.is_normal(Q) and P & Q == {G.e} and G.prod(Q, P) == frozenset(G.E), U_
        assert not G.is_normal(P) and not G.abelian(), U_
ok(U_)


def sylow_count(G, order):
    """Number of subgroups of the given prime-power order (order 3 or 4 here)."""
    if order == 3:
        return len({G.gen([x]) for x in G.E if G.order(x) == 3})
    return len({S for S in G.subgroups() if len(S) == order})


U_ = "tech.recognise-a-product-from-inside.eg-order-twelve"
C12 = cyclic(12)
C6C2 = direct(cyclic(6), cyclic(2))
Dic3 = dicyclic(3)
a_, b_ = (1, 0), (0, 1)
table = [
    (C12, 1, 1, frozenset({0, 4, 8}), frozenset({0, 3, 6, 9}), True),
    (C6C2, 1, 1, frozenset(x for x in C6C2.E if C6C2.order(x) in (1, 3)),
     frozenset(x for x in C6C2.E if C6C2.order(x) in (1, 2)), True),
    (A4, 4, 1, frozenset(V), A4.gen([perm(4, [1, 2, 3])]), False),
    (D6, 1, 3, C3, K4, False),
    (Dic3, 1, 3, Dic3.gen([(2, 0)]), Dic3.gen([b_]), False),
]
for G, n3, n2, A, B, direct_ in table:
    assert G.n == 12 and sylow_count(G, 3) == n3 and sylow_count(G, 4) == n2, (U_, G.name)
    N, H = A, B  # the normal piece first, as in the table of the lesson
    assert G.is_normal(N) and N & H == {G.e} and G.prod(N, H) == frozenset(G.E), (U_, G.name)
    assert G.is_normal(H) == direct_, (U_, G.name)
assert sorted(len(row[4]) for row in table) == [3, 4, 4, 4, 4], U_
assert Dic3.order(b_) == 4 and Dic3.conj(b_, (2, 0)) == (4, 0), U_
assert len(Dic3.gen([b_])) == 4 and all(Dic3.order(x) != 2 or x == (3, 0) for x in Dic3.E), U_
ok(U_)

U_ = "tech.recognise-a-product-from-inside.eg-all-sylows-normal (instances)"
Q8 = dicyclic(2)
for G in (direct(Q8, cyclic(3)), direct(dihedral(4), cyclic(3))):
    P2 = frozenset(x for x in G.E if G.order(x) in (1, 2, 4, 8))
    P3 = frozenset(x for x in G.E if G.order(x) in (1, 3))
    assert len(P2) == 8 and len(P3) == 3 and G.is_normal(P2) and G.is_normal(P3), U_
    assert P2 & P3 == {G.e} and G.prod(P2, P3) == frozenset(G.E), U_
    assert all(G.mul(x, y) == G.mul(y, x) for x in P2 for y in P3), U_


def sl2(p):
    els = [(a, b, c, d) for a, b, c, d in product(range(p), repeat=4) if (a * d - b * c) % p == 1]
    mul = lambda x, y: ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
                        (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)
    return Grp(els, mul, f"SL2({p})")


SL = sl2(3)
assert SL.n == 24
Q = frozenset(x for x in SL.E if SL.order(x) in (1, 2, 4, 8))
assert len(Q) == 8 and SL.gen(Q) == Q and SL.is_normal(Q), U_
assert sum(1 for x in Q if SL.order(x) == 2) == 1 and sum(1 for x in Q if SL.order(x) == 4) == 6, U_
threes = {SL.gen([x]) for x in SL.E if SL.order(x) == 3}
assert len(threes) == 4, U_
for C in threes:
    assert C & Q == {SL.e} and SL.prod(Q, C) == frozenset(SL.E) and not SL.is_normal(C), U_
ok(U_)

U_ = "tech.recognise-a-product-from-inside.eg-coprime-exponents (instances)"
A4set, A3set = {x for x in range(12) if 4 * x % 12 == 0}, {x for x in range(12) if 3 * x % 12 == 0}
assert A4set == {0, 3, 6, 9} and A3set == {0, 4, 8} and 1 * 4 - 1 * 3 == 1, U_
assert (-3 * 1) % 12 == 9 and (4 * 1) % 12 == 4 and (9 + 4) % 12 == 1, U_
for N in range(2, 61):
    for m in range(1, N + 1):
        if N % m or gcd(m, N // m) != 1:
            continue
        n = N // m
        u = next(u for u in range(-N, N) if (u * m - 1) % n == 0)
        v = (1 - u * m) // n
        assert u * m + v * n == 1
        Am = {x for x in range(N) if m * x % N == 0}
        An = {x for x in range(N) if n * x % N == 0}
        assert Am & An == {0} and {(x + y) % N for x in Am for y in An} == set(range(N)), (U_, N, m)
        for a in range(N):
            assert (v * n * a) % N in Am and (u * m * a) % N in An and (v * n * a + u * m * a) % N == a
sq = [x for x in S3.E if S3.mul(x, x) == S3.e]
assert len(sq) == 4 and S3.gen(sq) != frozenset(sq), U_
ok(U_)

U_ = "tech.recognise-a-product-from-inside.eg-plane-isometries (instances)"
Fr = Fraction
mats = [((Fr(1), Fr(0)), (Fr(0), Fr(1))), ((Fr(0), Fr(-1)), (Fr(1), Fr(0))),
        ((Fr(3, 5), Fr(-4, 5)), (Fr(4, 5), Fr(3, 5))), ((Fr(1), Fr(0)), (Fr(0), Fr(-1))),
        ((Fr(3, 5), Fr(4, 5)), (Fr(4, 5), Fr(-3, 5)))]


def app(A, x):
    return (A[0][0] * x[0] + A[0][1] * x[1], A[1][0] * x[0] + A[1][1] * x[1])


def tr(A):
    return ((A[0][0], A[1][0]), (A[0][1], A[1][1]))


for A in mats:
    assert app(A, app(tr(A), (Fr(1), Fr(0)))) == (1, 0) and app(A, app(tr(A), (Fr(0), Fr(1)))) == (0, 1)
    for a in [(Fr(1), Fr(2)), (Fr(-3), Fr(1, 2))]:
        for x in [(Fr(0), Fr(0)), (Fr(5), Fr(-7)), (Fr(1, 3), Fr(2))]:
            y = app(tr(A), x)  # s^-1(x), the inverse of an orthogonal matrix being its transpose
            lhs = app(A, (y[0] + a[0], y[1] + a[1]))
            sa = app(A, a)
            assert lhs == (x[0] + sa[0], x[1] + sa[1]), U_
rho = mats[1]
assert app(rho, (1, 0)) == (0, 1), U_
ok(U_)

# ---------------------------------------------------------------------------
# Where it fails

U_ = "tech.recognise-a-product-from-inside.false-every-normal-subgroup-has-a-complement"
C4 = cyclic(4)
N2 = C4.gen([2])
assert [S for S in C4.subgroups() if len(S) == 2] == [N2], U_
assert all(C4.order(x) == 4 for x in (1, 3)), U_
for k in (1, 2, 3):
    G = cyclic(k)
    assert {len(S) for S in G.subgroups()} <= {1, k}, U_
minus1 = (2, 0)
subsQ8 = Q8.subgroups()
assert sorted({len(S) for S in subsQ8}) == [1, 2, 4, 8] and all(Q8.is_normal(S) for S in subsQ8), U_
assert all(minus1 in S for S in subsQ8 if len(S) > 1), U_
for N in subsQ8:
    if 1 < len(N) < 8:
        assert not any(N & H == {Q8.e} and Q8.prod(N, H) == frozenset(Q8.E) for H in subsQ8), U_
iQ = Q8.gen([(1, 0)])
assert [S for S in subsQ8 if len(S) == 2] == [frozenset([Q8.e, minus1])] and minus1 in iQ, U_
# The abstract reading: no semidirect product of N by G/N is isomorphic to G.
C2C2 = direct(cyclic(2), cyclic(2))
assert max(C2C2.order(x) for x in C2C2.E) == 2 and C4.count_order(4) == 2, U_  # C2 x| C2 = C2 x C2
assert [t for t in range(1, 4) if gcd(t, 4) == 1] == [1, 3], U_  # Aut(C4) = {x -> x, x -> -x}
C4C2a, C4C2b = semidirect_cyclic(4, 2, 1), semidirect_cyclic(4, 2, 3)
assert C4C2a.abelian() and C4C2a.count_order(2) == 3, U_  # C4 x C2
assert not C4C2b.abelian() and C4C2b.count_order(2) == 5, U_  # D4
assert Q8.count_order(2) == 1 and not Q8.abelian(), U_
m1 = frozenset([Q8.e, minus1])
assert len(iQ) == 4 and all(Q8.mul(x, x) in m1 for x in Q8.E), U_  # Q8/<-1> has order 4, exponent 2: V4
C2V4 = direct(cyclic(2), C2C2)
assert C2V4.abelian() and C2V4.n == 8, U_  # C2 x| V4 = C2 x V4, since Aut(C2) = 1
ok(U_)

U_ = "tech.recognise-a-product-from-inside.false-one-factor-must-be-normal"
D4 = dihedral(4)
C2D4 = direct(cyclic(2), D4)
E_, z = (0, 0), 1
r4 = lambda i: (i % 4, 0)
s4 = (0, 1)
H = frozenset([(0, E_), (0, s4), (z, r4(2)), (z, (2, 1))])
K = frozenset([(0, E_), (0, (1, 1)), (z, E_), (z, (1, 1))])
for X in (H, K):
    assert C2D4.gen(X) == X and len(X) == 4 and all(C2D4.order(x) <= 2 for x in X), U_
    assert not C2D4.is_normal(X), U_
assert C2D4.mul((0, s4), (z, r4(2))) == (z, (2, 1)), U_
assert H & K == {C2D4.e} and C2D4.prod(H, K) == frozenset(C2D4.E), U_
assert C2D4.conj((0, r4(1)), (0, s4)) == (0, (2, 1)) and C2D4.conj((0, r4(1)), (0, (1, 1))) == (0, (3, 1)), U_


def has_factorisation_without_normal(G):
    subs = [S for S in G.subgroups() if not G.is_normal(S)]
    return any(A & B == {G.e} and len(A) * len(B) == G.n for A in subs for B in subs)


assert has_factorisation_without_normal(C2D4), U_
# Abstractly C2 x D4 is still V4 x| V4: N = 1 x <r^2, s> is normal and K is a complement of it.
Nv = frozenset([(0, E_), (0, r4(2)), (0, s4), (0, (2, 1))])
assert C2D4.gen(Nv) == Nv and C2D4.is_normal(Nv) and all(C2D4.order(x) <= 2 for x in Nv), U_
assert Nv & K == {C2D4.e} and C2D4.prod(Nv, K) == frozenset(C2D4.E), U_
groups8 = [cyclic(8), direct(cyclic(4), cyclic(2)), direct(direct(cyclic(2), cyclic(2)), cyclic(2)), D4, Q8]
below16 = ([cyclic(k) for k in (1, 2, 3, 5, 7, 11, 13)] + [cyclic(4), direct(cyclic(2), cyclic(2))]
           + [cyclic(6), S3] + groups8 + [cyclic(9), direct(cyclic(3), cyclic(3))]
           + [cyclic(10), dihedral(5)] + [C12, C6C2, A4, D6, Dic3] + [cyclic(14), dihedral(7)] + [cyclic(15)])
assert len(below16) == 28, U_  # the groups of order 1..15, one of each isomorphism type (cited, not checked)
for G in below16:
    assert not has_factorisation_without_normal(G), (U_, G.name)
assert sorted({len(S) for S in S4.subgroups() if S4.is_normal(S)}) == [1, 4, 12, 24], U_
assert [S for S in S4.subgroups() if S4.is_normal(S) and len(S) == 4] == [V], U_
C4in = S4.gen([perm(4, [1, 2, 3, 4])])
assert len(C4in) == 4 and all(p[3] != 4 for p in C4in if p != e4), U_
assert C4in & stab4 == {e4} and S4.prod(stab4, C4in) == frozenset(S4.E), U_
ok(U_, "C2 x D4, S4, and no witness among the 28 groups of order below 16")

U_ = "tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement (window)"
W = range(-6, 7)
Nw = {(x, 0) for x in W}
Hw = {(0, y) for y in W if y % 2 == 0}
assert Nw & Hw == {(0, 0)}, U_
sums = {(a[0] + b[0], a[1] + b[1]) for a in Nw for b in Hw}
assert (0, 1) not in sums and all(y % 2 == 0 for _, y in sums), U_
ok(U_)

# ---------------------------------------------------------------------------
# Near techniques (not units)

t12 = perm(4, [1, 2])
D = S4.gen(list(V) + [t12])
assert len(D) == 8 and S4.conj(t12, perm(4, [1, 2], [3, 4])) == perm(4, [1, 2], [3, 4])
assert S4.conj(t12, perm(4, [1, 3], [2, 4])) == perm(4, [1, 4], [2, 3])
Dg = Grp(sorted(D), pmul)
assert not Dg.abelian() and Dg.count_order(2) == 5 and Dg.count_order(4) == 2  # as in D_4
homs = [t for t in (1, 2) if pow(t, 4, 3) == 1]  # images of a generator of C_4 in Aut(C_3) = {1, 2}
assert homs == [1, 2]
G34 = semidirect_cyclic(3, 4, 2)
f = {(x, y): Dic3.m(*([(2, 0)] * x + [b_] * y)) for (x, y) in G34.E}
assert is_iso_by_map(G34, Dic3, f)
C2c = direct(direct(cyclic(2), cyclic(2)), cyclic(2))
M1, M2 = C2c.gen([((1, 0), 0)]), C2c.gen([((0, 1), 0)])
assert M1 & M2 == {C2c.e} and len(C2c.prod(M1, M2)) == 4
assert {(k % 2, k % 3) for k in range(6)} == set(product(range(2), range(3)))
ok("Near techniques", "S4 subgroup of order 8, C3 x| C4 = Dic3, subgroups of C2^3, Z/6")

# ---------------------------------------------------------------------------
# Exercises

U_ = "x.tech.recognise-a-product-from-inside.01"
units = [u for u in range(1, 20) if gcd(u, 20) == 1]
UG = Grp(units, lambda a, b: a * b % 20)
g3, g11 = UG.gen([3]), UG.gen([11])
assert units == [1, 3, 7, 9, 11, 13, 17, 19] and g3 == {1, 3, 9, 7} and g11 == {1, 11}, U_
assert g3 & g11 == {1} and UG.prod(g3, g11) == frozenset(units), U_
assert (11 * 3) % 20 == 13 and (11 * 9) % 20 == 19 and (11 * 7) % 20 == 17, U_
assert max(UG.order(x) for x in units) == 4, U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.02"
assert not any(S4.is_normal(S) for S in S4.subgroups() if len(S) == 2), U_
A4s = frozenset(A4.E)
assert S4.is_normal(A4s) and A4s & S4.gen([t12]) == {e4} and S4.prod(A4s, S4.gen([t12])) == frozenset(S4.E), U_
A4C2 = direct(A4, cyclic(2))
assert (A4.e, 1) in A4C2.centre() and S4.centre() == {e4}, U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.03"
assert [d for d in (1, 3, 9) if d % 11 == 1] == [1] and [d for d in (1, 11) if d % 3 == 1] == [1], U_
C99, C3C3C11 = cyclic(99), direct(direct(cyclic(3), cyclic(3)), cyclic(11))
assert C99.count_order(99) > 0 and all(33 % C3C3C11.order(x) == 0 for x in C3C3C11.E), U_
assert C3C3C11.abelian(), U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.04"
one_involution = [G.name for G in groups8 if G.count_order(2) == 1]
assert one_involution == ["C8", "Dic2"], U_
for G in groups8:
    if G.count_order(2) == 1:
        z_ = next(x for x in G.E if G.order(x) == 2)
        subs = [S for S in G.subgroups() if len(S) > 1]
        assert all(z_ in S for S in subs), U_
        assert not any(A & B == {G.e} for A in subs for B in subs), U_
ok(U_, "the groups of order 8 with one involution are C8 and Q8")

U_ = "x.tech.recognise-a-product-from-inside.05"
S5 = symmetric(5)
c = perm(5, [1, 2, 3, 4, 5])
h = perm(5, [2, 3, 5, 4])
assert S5.order(c) == 5 and S5.order(h) == 4, U_
assert S5.conj(h, c) == perm(5, [1, 3, 5, 2, 4]) == S5.mul(c, c), U_
F20 = S5.gen([c, h])
assert len(F20) == 20, U_
lab = lambda i: i % 5  # the point 5 is labelled 0
assert all(lab(c[i - 1]) == (lab(i) + 1) % 5 for i in range(1, 6)), U_
assert all(lab(h[i - 1]) == (2 * lab(i) - 1) % 5 for i in range(1, 6)), U_
fives = {S5.gen([x]) for x in S5.E if S5.order(x) == 5}
assert len(fives) == 6, U_
C5 = S5.gen([c])
normaliser = frozenset(g for g in S5.E if all(S5.conj(g, x) in C5 for x in C5))
assert normaliser == F20, U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.06"
B5 = upper(5)
Zs = frozenset((l, 0, l) for l in range(1, 5))
Ks = frozenset(x for x in B5.E if x[2] == 1)
assert B5.n == 80 and Zs <= B5.centre() and len(Zs) == 4, U_
assert max(B5.order(x) for x in Zs) == 4 and B5.order((2, 0, 2)) == 4, U_
assert len(Ks) == 20 and B5.gen(Ks) == Ks and B5.is_normal(Ks), U_
assert all(B5.mul(x, y)[2] == x[2] * y[2] % 5 for x in B5.E for y in B5.E), U_
assert Zs & Ks == {B5.e} and B5.prod(Zs, Ks) == frozenset(B5.E), U_
Aff = Grp([(p_, t_) for p_ in range(1, 5) for t_ in range(5)],
          lambda f1, f2: (f1[0] * f2[0] % 5, (f1[0] * f2[1] + f1[1]) % 5))  # f1 after f2
K_G = Grp(sorted(Ks), B5.mul)
assert is_iso_by_map(K_G, Aff, {(p_, t_, 1): (p_, t_) for (p_, t_, _) in Ks}), U_
assert not Aff.abelian(), U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.07"
assert [d for d in (1, 3, 9) if d % 7 == 1] == [1], U_
assert [t for t in range(1, 7) if pow(t, 9, 7) == 1] == [1, 2, 4] == [t for t in range(1, 7) if pow(t, 3, 7) == 1], U_
G2, G4 = semidirect_cyclic(7, 9, 2), semidirect_cyclic(7, 9, 4)
assert is_iso_by_map(G2, G4, {(x, y): (x, 2 * y % 9) for (x, y) in G2.E}), U_


def c7_by_c3c3(t1, t2):
    def mul(x, y):
        return ((x[0] + pow(t1, x[1], 7) * pow(t2, x[2], 7) * y[0]) % 7, (x[1] + y[1]) % 3, (x[2] + y[2]) % 3)
    return Grp(list(product(range(7), range(3), range(3))), mul)


def iso_to(Gs, Gt, t1, t2):
    """Find generators B1, B2 of Gt satisfying the relations of the action (t1, t2) on A = (1, 0, 0),
    and check that the map defined on normal forms is an isomorphism Gs -> Gt."""
    A = (1, 0, 0)
    cand = [x for x in Gt.E if Gt.order(x) in (1, 3)]
    for B1 in cand:
        if Gt.conj(B1, A) != Gt.m(*([A] * t1)):
            continue
        for B2 in cand:
            if Gt.conj(B2, A) != Gt.m(*([A] * t2)) or Gt.mul(B1, B2) != Gt.mul(B2, B1):
                continue
            f = {(x, y1, y2): Gt.m(*([A] * x + [B1] * y1 + [B2] * y2)) for (x, y1, y2) in Gs.E}
            if is_iso_by_map(Gs, Gt, f):
                return True
    return False


standard = c7_by_c3c3(2, 1)
nontriv = [(t1, t2) for t1 in (1, 2, 4) for t2 in (1, 2, 4) if (t1, t2) != (1, 1)]
assert len(nontriv) == 8, U_
for t1, t2 in nontriv:
    assert iso_to(c7_by_c3c3(t1, t2), standard, t1, t2), (U_, t1, t2)
trivial = c7_by_c3c3(1, 1)
four = {
    "C63": cyclic(63),
    "C3xC21": trivial,
    "C7:C9": G2,
    "C3x(C7:C3)": standard,
}
inv = {k: (G.abelian(), max(G.order(x) for x in G.E), G.count_order(9) > 0) for k, G in four.items()}
assert inv == {"C63": (True, 63, True), "C3xC21": (True, 21, False),
               "C7:C9": (False, 21, True),
               "C3x(C7:C3)": (False, 21, False)}, (U_, inv)
assert not G2.abelian() and G2.count_order(9) > 0 and all(21 % standard.order(x) == 0 for x in standard.E), U_
L = standard.gen([(0, 0, 1)])
assert L <= standard.centre(), U_
A7 = (1, 0, 0)
for t1, t2 in nontriv:
    G = c7_by_c3c3(t1, t2)
    N7 = G.gen([A7])
    P9 = frozenset(x for x in G.E if x[0] == 0)
    Lk = frozenset(p for p in P9 if G.conj(p, A7) == A7)  # the kernel of the action
    assert len(N7) == 7 and len(P9) == 9 and len(Lk) == 3 and Lk <= G.centre(), (U_, t1, t2)
    for b in P9 - Lk:
        Bb = G.gen([b])
        Nb = G.gen([A7, b])
        assert len(Nb) == 21 and G.is_normal(Nb) and Lk & Nb == {G.e}, (U_, t1, t2)
        assert P9 & Nb == Bb and G.prod(Lk, Nb) == frozenset(G.E), (U_, t1, t2)
        assert G.conj(b, A7) in (G.m(A7, A7), G.m(*[A7] * 4)), (U_, t1, t2)
ok(U_, "four groups; the eight non-trivial actions of C3 x C3 give isomorphic groups; second splitting")

U_ = "x.tech.recognise-a-product-from-inside.09"
quot = lambda G, S, g: frozenset(G.mul(g, x) for x in S)


def quotient_is_c4(G, S):
    return G.n == 4 * len(S) and any(len({quot(G, S, G.m(*[g] * k)) for k in range(4)}) == 4 for g in G.E)


C4C4 = direct(cyclic(4), cyclic(4))
found = set()
for G_ in C4C4.subgroups():
    if {x for x, _ in G_} == set(range(4)) and {y for _, y in G_} == set(range(4)):
        Gs = Grp(sorted(G_), C4C4.mul)
        found.add((Gs.n, max(Gs.order(x) for x in Gs.E), Gs.count_order(2)))
        Mk = frozenset(x for x in G_ if x[0] == 0)  # kernel of the first projection
        Nk = frozenset(x for x in G_ if x[1] == 0)
        assert Mk & Nk == {C4C4.e} and quotient_is_c4(Gs, Mk) and quotient_is_c4(Gs, Nk), U_
        # Round 2, the case split of the choice paragraph: |M| = |N| = |G|/4, |MN| = |M| |N|,
        # |N| is 1, 2 or 4, and MN = G exactly when |N| = 4.
        assert len(Mk) == len(Nk) == Gs.n // 4 and len(Nk) in (1, 2, 4), U_
        assert len(Gs.prod(Mk, Nk)) == len(Mk) * len(Nk), U_
        assert (Gs.prod(Mk, Nk) == frozenset(Gs.E)) == (len(Nk) == 4), U_
assert found == {(4, 4, 1), (8, 4, 3), (16, 4, 3)}, (U_, found)  # C4, C4 x C2, C4 x C4
# Round 2, the case |N| = 2 by brute force: among the five groups of order 8 (C8, C4 x C2, C2^3, D4, Q8)
# only C4 x C2 has normal M, N with M meet N = e and both quotients C4; there M and N are distinct
# central subgroups of order 2, so |Z(G)| >= 4.
for i, G in enumerate(groups8):
    pairs = [(A, B) for A in G.subgroups() for B in G.subgroups()
             if G.is_normal(A) and G.is_normal(B) and A & B == {G.e}
             and quotient_is_c4(G, A) and quotient_is_c4(G, B)]
    assert bool(pairs) == (i == 1), (U_, i)
    for A, B in pairs:
        Z = G.centre()
        assert len(A) == len(B) == 2 and A != B and A <= Z and B <= Z and len(Z) >= 4, U_
ab8 = {"C8": cyclic(8), "C4xC2": direct(cyclic(4), cyclic(2)), "C2^3": direct(direct(cyclic(2), cyclic(2)), cyclic(2))}
assert {k: max(G.order(x) for x in G.E) for k, G in ab8.items()} == {"C8": 8, "C4xC2": 4, "C2^3": 2}, U_
G42 = direct(cyclic(4), cyclic(2))
M9, N9 = G42.gen([(0, 1)]), G42.gen([(2, 1)])
assert M9 & N9 == {G42.e} and quotient_is_c4(G42, M9) and quotient_is_c4(G42, N9), U_
assert G42.prod(M9, N9) == frozenset([(0, 0), (0, 1), (2, 1), (2, 0)]), U_  # order 4, not 8
assert (2, 0) not in M9 and (2, 0) not in N9, U_
C4_ = cyclic(4)
assert quotient_is_c4(C4_, frozenset([0])), U_
Mx, Ny = frozenset(x for x in C4C4.E if x[1] == 0), frozenset(x for x in C4C4.E if x[0] == 0)
assert quotient_is_c4(C4C4, Mx) and quotient_is_c4(C4C4, Ny) and C4C4.prod(Mx, Ny) == frozenset(C4C4.E), U_
ok(U_, "C4, C4 x C2, C4 x C4; in C4 x C2 the product MN has order 4")

U_ = "x.tech.recognise-a-product-from-inside.11"
H123 = A4.gen([perm(4, [1, 2, 3])])
assert A4.is_normal(V) and len(H123) == 3 and V & H123 == {A4.e} and A4.prod(V, H123) == frozenset(A4.E), U_
assert A4.conj(perm(4, [1, 2], [3, 4]), perm(4, [1, 2, 3])) == perm(4, [1, 4, 2]) not in H123, U_
assert not A4.abelian(), U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.12 (instances)"
for G, primes in ((direct(Q8, cyclic(3)), (2, 3)), (direct(dihedral(4), cyclic(3)), (2, 3)),
                  (direct(direct(Q8, cyclic(3)), cyclic(5)), (2, 3, 5)), (cyclic(60), (2, 3, 5))):
    def ppart(p):
        return frozenset(x for x in G.E if all(q == p or G.order(x) % q for q in primes))
    Ps = [ppart(p) for p in primes]
    assert all(G.is_normal(P) for P in Ps), (U_, G.name)
    Mk = Ps[0]
    for P in Ps[1:]:
        assert Mk & P == {G.e} and G.is_normal(Mk), (U_, G.name)
        new_ = G.prod(Mk, P)
        assert len(new_) == len(Mk) * len(P), (U_, G.name)
        Mk = new_
    assert Mk == frozenset(G.E), (U_, G.name)
ok(U_, "Q8 x C3, D4 x C3, Q8 x C3 x C5, C60")

U_ = "x.tech.recognise-a-product-from-inside.13 (instances)"
intmats = [((a, b), (c_, d)) for a, b, c_, d in product(range(-2, 3), repeat=4)
           if a * a + c_ * c_ == 1 and b * b + d * d == 1 and a * b + c_ * d == 0]
assert len(intmats) == 8 and all(sorted(map(abs, (a, b, c_, d))) == [0, 0, 1, 1] for (a, b), (c_, d) in intmats), U_


def mmul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def iso_mul(f, g):  # (t_v A)(t_w B) = t_(v + A w) AB
    (v, A), (w, B) = f, g
    Aw = (A[0][0] * w[0] + A[0][1] * w[1], A[1][0] * w[0] + A[1][1] * w[1])
    return ((v[0] + Aw[0], v[1] + Aw[1]), mmul(A, B))


I2 = ((1, 0), (0, 1))
quarter = ((0, -1), (1, 0))
gens = [((1, 0), I2), ((0, 1), I2), ((0, 0), quarter), ((0, 0), ((1, 0), (0, -1)))]
window = [((x, y), A) for x in range(-2, 3) for y in range(-2, 3) for A in intmats]
central = [g for g in window if all(iso_mul(g, k) == iso_mul(k, g) for k in gens)]
assert central == [((0, 0), I2)], U_
for A in intmats:
    Ainv = next(B for B in intmats if mmul(A, B) == I2)
    for a in [(1, 0), (2, -1)]:
        conj = iso_mul(iso_mul(((0, 0), A), (a, I2)), ((0, 0), Ainv))
        assert conj == ((A[0][0] * a[0] + A[0][1] * a[1], A[1][0] * a[0] + A[1][1] * a[1]), I2), U_
ok(U_)

U_ = "x.tech.recognise-a-product-from-inside.14 (instances)"
for n in range(3, 17):
    G = dihedral(n)
    normals = [S for S in G.subgroups() if G.is_normal(S) and 1 < len(S) < G.n]
    split = any(A & B == {G.e} and len(A) * len(B) == G.n for A in normals for B in normals)
    assert split == (n % 4 == 2), (U_, n)
    if n % 4 == 2 and n >= 6:
        m = n // 2
        A, B = G.gen([(m, 0)]), G.gen([(2, 0), (0, 1)])
        assert G.is_normal(A) and G.is_normal(B) and A & B == {G.e} and len(B) == n, (U_, n)
for n in range(3, 17):
    G = dihedral(n)
    for d in range(2, n + 1):
        e_ = n // d
        if n % d or gcd(d, e_) != 1 or e_ < 3:
            continue
        A_, B_ = G.gen([(e_, 0)]), G.gen([(d, 0), (0, 1)])
        assert len(A_) == d and len(B_) == 2 * e_ and G.is_normal(A_), (U_, n, d)
        assert A_ & B_ == {G.e} and G.prod(A_, B_) == frozenset(G.E), (U_, n, d)
D12 = dihedral(12)
A_, B_ = D12.gen([(3, 0)]), D12.gen([(4, 0), (0, 1)])
assert len(A_) == 4 and len(B_) == 6 and gcd(len(A_), len(B_)) == 2, U_  # orders not coprime
assert D12.is_normal(A_) and A_ & B_ == {D12.e} and D12.prod(A_, B_) == frozenset(D12.E), U_
D15 = dihedral(15)
A_, B_ = D15.gen([(3, 0)]), D15.gen([(5, 0), (0, 1)])
assert len(A_) == 5 and len(B_) == 6 and D15.is_normal(A_) and A_ & B_ == {D15.e}, U_
assert D15.prod(A_, B_) == frozenset(D15.E), U_
ok(U_, "n = 3..16, and every splitting C_d x| D_e with gcd(d, e) = 1")

U_ = "x.tech.recognise-a-product-from-inside.15 (instance)"
assert [S for S in C4.subgroups() if len(S) == 2] == [N2] and all(C4.order(x) == 4 for x in (1, 3)), U_
assert max(C2C2.order(x) for x in C2C2.E) == 2 and C4.count_order(4) == 2, U_  # C2 x| C2 = C2 x C2 is not C4
ok(U_, "part (b): C4")
