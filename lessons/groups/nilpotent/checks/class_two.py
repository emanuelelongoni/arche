"""Checks of the concrete claims in 07-class-two.md.

Runs from any directory: python3 lessons/groups/nilpotent/checks/class_two.py
Needs sympy only for the polynomial identity behind the Pfaffian (pip install sympy).
Groups are built concretely: as pairs r^k s^f, as quaternion units, as affine maps
x -> ux + b of Z/m, as the twisted product A x W of the lesson's generalised Heisenberg
theorem, or as a wreath product; a hand-written product is tested for associativity on
all triples (or on a large sample, for the biggest groups) before it is used.

Conventions as in the lesson: [x, y] = x^-1 y^-1 x y; maps compose right to left, so the
product gh of two maps is "apply h, then g"; D_n has order 2n.
"""
import random
from itertools import product
from math import gcd, isqrt

import sympy


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# A finite group given by generators and a multiplication


class Group:
    def __init__(self, gens, mul, e, name, assoc="all"):
        self.mul, self.e, self.name = mul, e, name
        self.gens = [g for g in gens if g != e]
        self.elts = self.closure(gens)
        self.order = len(self.elts)
        E = list(self.elts)
        if assoc == "all" and self.order <= 64:
            triples = product(E, E, E)
        else:
            rng = random.Random(7)
            triples = [(rng.choice(E), rng.choice(E), rng.choice(E)) for _ in range(4000)]
        for a, b, c in triples:
            assert mul(mul(a, b), c) == mul(a, mul(b, c)), name
        self._inv = {}

    def closure(self, S):
        S = [s for s in S if s != self.e]
        H, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for s in S:
                    y = self.mul(x, s)
                    if y not in H:
                        H.add(y)
                        new.append(y)
            frontier = new
        return frozenset(H)

    def inv(self, x):
        if x not in self._inv:
            y, prev = x, self.e
            while y != self.e:
                prev, y = y, self.mul(y, x)
            self._inv[x] = prev
        return self._inv[x]

    def pw(self, x, n):
        if n < 0:
            x, n = self.inv(x), -n
        out = self.e
        for _ in range(n):
            out = self.mul(out, x)
        return out

    def comm(self, x, y):
        return self.mul(self.mul(self.inv(x), self.inv(y)), self.mul(x, y))

    def conj(self, x, g):  # x^g = g^-1 x g
        return self.mul(self.mul(self.inv(g), x), g)

    def order_of(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def centre(self):
        """Elements commuting with every generator (that is, with every element)."""
        return frozenset(z for z in self.elts if all(self.mul(z, g) == self.mul(g, z) for g in self.gens))

    def commutators(self):
        return frozenset(self.comm(x, y) for x in self.elts for y in self.elts)

    def derived(self):
        """The normal closure of the commutators of the generators, which is G'."""
        D = self.closure({self.comm(a, b) for a in self.gens for b in self.gens})
        while True:
            bigger = self.closure(set(D) | {self.conj(d, g) for d in D for g in self.gens})
            if bigger == D:
                return D
            D = bigger

    def exponent_of(self, S):
        k = 1
        for x in S:
            o = self.order_of(x)
            k = k * o // gcd(k, o)
        return k

    def is_class_at_most_two(self):
        return self.derived() <= self.centre()

    def classes(self):
        seen, out = set(), []
        for x in self.elts:
            if x not in seen:
                cl = frozenset(self.conj(x, g) for g in self.elts)
                seen |= cl
                out.append(cl)
        return out

    def quotient_exponent(self, N):
        """The exponent of G/N: the least k >= 1 with x^k in N for every x."""
        k = 1
        while not all(self.pw(x, k) in N for x in self.elts):
            k += 1
        return k

    def upper_central_length(self):
        """Class of a nilpotent group, by the lower central series."""
        g, c = self.elts, 0
        while len(g) > 1:
            g = self.closure({self.comm(a, b) for a in g for b in self.elts})
            c += 1
        return c


def is_square(n):
    return isqrt(n) ** 2 == n


def quotient_is_b_times_b(G, Z):
    """G/Z is B x B for an abelian B iff, for every k, the number of elements of G/Z of
    order dividing k is a square (multiplicities of the cyclic factors are then even)."""
    index = G.order // len(Z)
    for k in range(1, index + 1):
        if index % k == 0:
            count = len({frozenset(G.mul(x, z) for z in Z) for x in G.elts if G.pw(x, k) in Z})
            if not is_square(count):
                return False
    return True


# --- the groups ------------------------------------------------------------------------

def dihedral(n):  # r^k s^f as (k, f); s r s = r^-1
    def mul(a, b):
        k, f = a
        l, g = b
        return ((k + (l if f == 0 else -l)) % n, (f + g) % 2)
    return Group([(1, 0), (0, 1)], mul, (0, 0), f"D_{n}"), (1, 0), (0, 1)


def qmul(a, b):  # quaternions as 4-tuples (1, i, j, k coefficients)
    a1, a2, a3, a4 = a
    b1, b2, b3, b4 = b
    return (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4,
            a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3,
            a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2,
            a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1)


QI, QJ, QK, Q1, QM = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (-1, 0, 0, 0)
Q8 = Group([QI, QJ], qmul, Q1, "Q_8")


def direct(G, H, name):
    def mul(a, b):
        return (G.mul(a[0], b[0]), H.mul(a[1], b[1]))
    gens = [(g, H.e) for g in G.elts] + [(G.e, h) for h in H.elts]
    return Group(gens, mul, (G.e, H.e), name, assoc="sample")


def cyclic(n):
    return Group([1], lambda a, b: (a + b) % n, 0, f"C_{n}")


def affine(m, units):
    """Maps x -> ux + b of Z/m with u in the given multiplicative group; (u, b)."""
    def mul(f, g):  # f g = f o g
        u, b = f
        v, c = g
        return (u * v % m, (u * c + b) % m)
    gens = [(u, 0) for u in units] + [(1, 1)]
    return Group(gens, mul, (1, 0), f"affine maps of Z/{m}")


def twisted(A_mods, W_mods, beta, name, assoc="all"):
    """The lesson's generalised Heisenberg group: A x W with
    (a, w)(a', w') = (a + a', w + w' + beta(a, a'))."""
    def add(x, y, mods):
        return tuple((s + t) % m for s, t, m in zip(x, y, mods))

    def mul(g, h):
        a, w = g
        b, v = h
        return (add(a, b, A_mods), add(add(w, v, W_mods), beta(a, b), W_mods))
    gens = []
    for i in range(len(A_mods)):
        gens.append((tuple(1 if j == i else 0 for j in range(len(A_mods))), tuple(0 for _ in W_mods)))
    for i in range(len(W_mods)):
        gens.append((tuple(0 for _ in A_mods), tuple(1 if j == i else 0 for j in range(len(W_mods)))))
    return Group(gens, mul, (tuple(0 for _ in A_mods), tuple(0 for _ in W_mods)), name, assoc=assoc)


def heisenberg(n):  # (a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b') over Z/n
    G = twisted((n, n), (n,), lambda x, y: ((x[0] * y[1]) % n,), f"H(Z/{n})")
    return G


def wedge_beta(d, p):
    pairs = [(i, j) for i in range(d) for j in range(d) if i < j]

    def beta(a, b):
        return tuple((a[i] * b[j]) % p for i, j in pairs)
    return beta, pairs


def wedge(a, b, pairs, p):
    return tuple((a[i] * b[j] - a[j] * b[i]) % p for i, j in pairs)


def check_identities(G, unit, ns=range(-5, 10)):
    """The four identities of grp.nilpotent.class-two-identities on all elements."""
    E = list(G.elts)
    for x in E:
        for z in E:
            for y in E:
                assert G.comm(G.mul(x, y), z) == G.mul(G.comm(x, z), G.comm(y, z)), (G.name, unit)
                assert G.comm(x, G.mul(y, z)) == G.mul(G.comm(x, y), G.comm(x, z)), (G.name, unit)
    for x in E:
        for y in E:
            c = G.comm(y, x)
            for n in ns:
                assert G.comm(G.pw(x, n), y) == G.pw(G.comm(x, y), n) == G.comm(x, G.pw(y, n))
                assert G.pw(G.mul(x, y), n) == G.mul(G.mul(G.pw(x, n), G.pw(y, n)), G.pw(c, n * (n - 1) // 2))


D3, _, _ = dihedral(3)
D4, r, s = dihedral(4)
D8, r8, s8 = dihedral(8)
H3 = heisenberg(3)
M27 = affine(9, [4])
assert D4.order == 8 and Q8.order == 8 and H3.order == 27 and M27.order == 27 and D8.order == 16


def is_abelian(G):
    return all(G.mul(a, b) == G.mul(b, a) for a in G.gens for b in G.gens)


# --- preamble: the model M_{p^3} ------------------------------------------------------------
# for odd p: order p^3, not abelian, the translation z -> z + 1 has order p^2
for p_ in (3, 5, 7):
    Mp = affine(p_ * p_, [1 + p_])
    assert Mp.order == p_ ** 3 and not is_abelian(Mp) and Mp.order_of((1, 1)) == p_ * p_
# for p = 2: M_8 is D_4 (five elements of order 2, z -> z + 1 of order 4, z -> -z of order 2),
# and Q_8 is also non-abelian of order 8 with elements of order 4
M8 = affine(4, [3])
assert M8.order == 8 and not is_abelian(M8)
assert len([g for g in M8.elts if M8.order_of(g) == 2]) == 5 == len([g for g in D4.elts if D4.order_of(g) == 2])
assert M8.order_of((1, 1)) == 4 and M8.order_of((3, 0)) == 2
assert M8.conj((1, 1), (3, 0)) == M8.inv((1, 1))
assert not is_abelian(Q8) and Q8.order_of(QI) == 4
done("preamble: the model M_{p^3}")

# --- grp.nilpotent.pair-d4-and-order-27 ------------------------------------------------
# D_4: x = r, y = s; c = [s, r] = r^2; the discrepancies (x^n y^n)^-1 (xy)^n for n = 1..4
c4 = D4.comm(s, r)
assert c4 == D4.pw(r, 2) and c4 in D4.centre()
assert D4.pw(D4.mul(r, s), 2) == D4.e and D4.mul(D4.pw(r, 2), D4.pw(s, 2)) == D4.pw(r, 2)
disc = [D4.mul(D4.inv(D4.mul(D4.pw(r, n), D4.pw(s, n))), D4.pw(D4.mul(r, s), n)) for n in range(1, 5)]
assert disc == [D4.e, c4, c4, D4.e]
assert D4.pw(D4.mul(r, s), 3) == D4.mul(r, s) and D4.mul(D4.pw(r, 3), s) == (3, 1)
# the group of order 27: x = translation z -> z + 1, y = z -> 4z (maps of Z/9, composed right to left)
x27, y27 = (1, 1), (4, 0)
assert M27.mul(y27, x27) == (4, 4) and M27.mul(x27, y27) == (4, 1)
c27 = M27.comm(y27, x27)
assert c27 == (1, 3)  # translation by 3
assert c27 in M27.centre() and M27.order_of(c27) == 3
assert M27.pw(M27.mul(x27, y27), 2) == (7, 5) and M27.mul(M27.pw(x27, 2), M27.pw(y27, 2)) == (7, 2)
assert M27.pw(M27.mul(x27, y27), 3) == (1, 3) == M27.mul(M27.pw(x27, 3), M27.pw(y27, 3))
disc = [M27.mul(M27.inv(M27.mul(M27.pw(x27, n), M27.pw(y27, n))), M27.pw(M27.mul(x27, y27), n))
        for n in range(1, 7)]
assert disc == [M27.e, c27, M27.e, M27.e, c27, M27.e]
assert M27.order_of(x27) == 9 and M27.order_of(y27) == 3
assert M27.pw(M27.mul(x27, y27), 3) != M27.e
assert D4.pw(D4.mul(r, s), 4) == D4.e == D4.mul(D4.pw(r, 4), D4.pw(s, 4))
# both groups have class 2: not abelian, and G' <= Z(G)
for G in (D4, M27):
    assert not is_abelian(G) and G.derived() <= G.centre()
# the correction factor at n is c^(n(n-1)/2), for n = 1..12
for n in range(1, 13):
    for G, xx_, yy_, cc in ((D4, r, s, c4), (M27, x27, y27, c27)):
        assert G.mul(G.inv(G.mul(G.pw(xx_, n), G.pw(yy_, n))), G.pw(G.mul(xx_, yy_), n)) == G.pw(cc, n * (n - 1) // 2)
done("grp.nilpotent.pair-d4-and-order-27")

# --- grp.nilpotent.alternating-pairing ---------------------------------------------------
# skew symmetry from alternating and biadditive: checked on the pairing of H(Z/4)
H4 = heisenberg(4)
for g in H4.elts:
    for h in H4.elts:
        assert H4.comm(h, g) == H4.inv(H4.comm(g, h))
done("grp.nilpotent.alternating-pairing")

# --- grp.nilpotent.class-two-identities --------------------------------------------------
for G in (D4, Q8, H3, M27, H4):
    assert G.is_class_at_most_two(), G.name
    check_identities(G, "grp.nilpotent.class-two-identities")
done("grp.nilpotent.class-two-identities")

# --- grp.nilpotent.class-two-commutator-pairing ------------------------------------------
C2D4 = direct(cyclic(2), D4, "C_2 x D_4")
# C_4 x| C_4 = <a, b | a^4 = b^4 = e, b^-1 a b = a^-1> as pairs (i, j) = a^i b^j


def c4c4_mul(x, y):
    i, j = x
    k, l = y
    return ((i + (k if j % 2 == 0 else -k)) % 4, (j + l) % 4)


C4C4 = Group([(1, 0), (0, 1)], c4c4_mul, (0, 0), "C_4 x| C_4")


def m16_mul(x, y):  # a^i b^j with a^8 = b^2 = e, b a b = a^5
    i, j = x
    k, l = y
    return ((i + k * (5 if j else 1)) % 8, (j + l) % 2)


M16 = Group([(1, 0), (0, 1)], m16_mul, (0, 0), "M_16")
class_two_list = [D4, Q8, H3, M27, H4, C2D4, C4C4, M16]
for G in class_two_list:
    Z, D = G.centre(), G.derived()
    assert D <= Z, G.name
    # well defined and alternating; the radical is the centre
    for x in G.elts:
        for z in Z:
            for y in G.elts:
                assert G.comm(G.mul(x, z), y) == G.comm(x, y)
        assert G.comm(x, x) == G.e
        assert (all(G.comm(x, y) == G.e for y in G.elts)) == (x in Z)
    # exponents of G/Z and of G' are equal
    assert G.quotient_exponent(Z) == G.exponent_of(D), G.name
done("grp.nilpotent.class-two-commutator-pairing")

# --- grp.nilpotent.power-map-in-class-two ------------------------------------------------
for G in class_two_list:
    eD = G.exponent_of(G.derived())
    for n in range(-6, 19):
        endo = all(G.pw(G.mul(x, y), n) == G.mul(G.pw(x, n), G.pw(y, n)) for x in G.elts for y in G.elts)
        assert endo == ((n * (n - 1) // 2) % eD == 0), (G.name, n)
for G, p in ((H3, 3), (M27, 3), (heisenberg(5), 5)):
    Z = G.centre()
    omega = {x for x in G.elts if G.pw(x, p) == G.e}
    assert G.closure(omega) == frozenset(omega)
    assert {G.pw(x, p) for x in G.elts} <= Z
done("grp.nilpotent.power-map-in-class-two")

# --- grp.nilpotent.centre-index-square ----------------------------------------------------
for G in class_two_list:
    Z, D = G.centre(), G.derived()
    cyclic_D = any(G.closure([d]) == D for d in D)
    if cyclic_D:
        assert is_square(G.order // len(Z)), G.name
        assert quotient_is_b_times_b(G, Z), G.name
# every maximal abelian subgroup M has |M : Z|^2 = |G : Z| (checked in D_4, Q_8, H(Z/3), M_27, H(Z/4))
for G in (D4, Q8, H3, M27, H4):
    Z = G.centre()
    E = list(G.elts)
    # maximal abelian subgroups are centralisers C(M) = M; build them by growing abelian sets
    found = set()
    tried = set()
    for x in E:
        for y in E:
            M = G.closure([x, y] + list(Z))
            if M in tried:
                continue
            tried.add(M)
            if all(G.mul(a, b) == G.mul(b, a) for a in M for b in M):
                cent = frozenset(g for g in E if all(G.mul(g, a) == G.mul(a, g) for a in M))
                if cent == M:
                    found.add(M)
    assert found
    for M in found:
        assert (len(M) // len(Z)) ** 2 == G.order // len(Z), G.name
# S_3 drops G' <= Z(G): G' = A_3 cyclic, centre trivial, index 6
assert len(D3.centre()) == 1 and len(D3.derived()) == 3 and not is_square(6)
done("grp.nilpotent.centre-index-square")

# --- grp.nilpotent.generalised-heisenberg ------------------------------------------------
# a sample bilinear map on A = (Z/4)^2 x Z/2 into W = Z/4 x Z/2, and the U x V x W case
def beta_sample(a, b):
    return ((a[0] * b[1] + 2 * a[2] * b[0]) % 4, (a[1] * b[2] + a[2] * b[2]) % 2)


S = twisted((4, 4, 2), (4, 2), beta_sample, "sample twisted group", assoc="sample")
assert S.order == 32 * 8
for g in S.elts:
    a, w = g
    assert S.inv(g) == (tuple((-t) % m for t, m in zip(a, (4, 4, 2))),
                        tuple((-t + bb) % m for t, bb, m in zip(w, beta_sample(a, a), (4, 2))))
rng = random.Random(1)
E = list(S.elts)
for _ in range(3000):
    g, h = rng.choice(E), rng.choice(E)
    expect = (tuple(0 for _ in range(3)),
              tuple((u - v) % m for u, v, m in zip(beta_sample(g[0], h[0]), beta_sample(h[0], g[0]), (4, 2))))
    assert S.comm(g, h) == expect
W_part = {g for g in S.elts if all(t == 0 for t in g[0])}
for wv in W_part:
    for h in E[:200]:
        assert S.mul(wv, h) == S.mul(h, wv)
done("grp.nilpotent.generalised-heisenberg")

# --- grp.nilpotent.dedekind-groups -------------------------------------------------------


def all_subgroups_normal(G):
    for x in G.elts:
        C = G.closure([x])
        for g in G.elts:
            if G.conj(x, g) not in C:
                return False
    return True


assert all_subgroups_normal(Q8) and not all_subgroups_normal(D4)
assert Q8.is_class_at_most_two()
done("grp.nilpotent.dedekind-groups")

# --- grp.nilpotent.eg-pairing-in-small-groups ---------------------------------------------
for G in (D4, Q8, H3, M27):
    Z, D = G.centre(), G.derived()
    assert Z == D and len(Z) in (2, 3) and G.order // len(Z) in (4, 9)
assert D4.quotient_exponent(D4.centre()) == 2 and H3.quotient_exponent(H3.centre()) == 3
assert D4.exponent_of(D4.elts) == 4 and Q8.exponent_of(Q8.elts) == 4
assert H3.exponent_of(H3.elts) == 3 and M27.exponent_of(M27.elts) == 9
# squaring on D_4 and Q_8: not an endomorphism; image = {e, centre} and number of x with x^2 = e
assert {D4.pw(x, 2) for x in D4.elts} == set(D4.centre())
assert len([x for x in D4.elts if D4.pw(x, 2) == D4.e]) == 6
assert len([x for x in Q8.elts if Q8.pw(x, 2) == Q8.e]) == 2
# cubing on the groups of order 27: trivial on H(F_3); on M_27 image = Z of order 3, kernel of order 9
assert {H3.pw(x, 3) for x in H3.elts} == {H3.e}
assert {M27.pw(x, 3) for x in M27.elts} == set(M27.centre())
assert len([x for x in M27.elts if M27.pw(x, 3) == M27.e]) == 9
for G, p_ in ((D4, 2), (Q8, 2), (H3, 3), (M27, 3)):
    Z = G.centre()
    # G/Z is C_p x C_p: abelian of order p^2 and exponent p; G' has exponent p
    assert G.order // len(Z) == p_ * p_ and G.quotient_exponent(Z) == p_ and G.exponent_of(G.derived()) == p_
    assert G.derived() <= Z
    # the values of the pairing are the powers of one commutator
    vals = G.commutators()
    assert any(frozenset(G.pw(c_, k) for k in range(p_)) == vals for c_ in vals)
# D_4: Z = G' = {e, r^2}, [r, s] = r^2; squaring not an endomorphism; squares e and r^2;
# the six solutions of x^2 = e do not form a subgroup
assert D4.centre() == D4.derived() == frozenset({D4.e, D4.pw(r, 2)}) and D4.comm(r, s) == D4.pw(r, 2)
assert not all(D4.pw(D4.mul(x, y), 2) == D4.mul(D4.pw(x, 2), D4.pw(y, 2)) for x in D4.elts for y in D4.elts)
assert {D4.pw(x, 2) for x in D4.elts} == {D4.e, D4.pw(r, 2)}
inv_d4 = {x for x in D4.elts if D4.pw(x, 2) == D4.e}
assert D4.closure(inv_d4) != frozenset(inv_d4)
# Q_8: Z = G' = {1, -1}, [i, j] = -1, (ij)^2 = -1, i^2 j^2 = 1; solutions of x^2 = e: {1, -1}, a subgroup
assert Q8.centre() == Q8.derived() == frozenset({Q1, QM}) and Q8.comm(QI, QJ) == QM
assert Q8.pw(Q8.mul(QI, QJ), 2) == QM and Q8.mul(Q8.pw(QI, 2), Q8.pw(QJ, 2)) == Q1
assert {x for x in Q8.elts if Q8.pw(x, 2) == Q8.e} == {Q1, QM}
# H(F_3): Z = G' = {(0, 0, c)}; cubing is an endomorphism (it is trivial)
assert H3.centre() == H3.derived() == frozenset(((0, 0), (t,)) for t in range(3))
# M_27: Z = G' = translations by 0, 3, 6; cubing is an endomorphism, image Z
assert M27.centre() == M27.derived() == frozenset({(1, 0), (1, 3), (1, 6)})
for G in (H3, M27):
    assert all(G.pw(G.mul(x, y), 3) == G.mul(G.pw(x, 3), G.pw(y, 3)) for x in G.elts for y in G.elts)
done("grp.nilpotent.eg-pairing-in-small-groups")

# --- grp.nilpotent.eg-heisenberg-over-rings ---------------------------------------------
# over Z: the power formula and the commutator on a range of triples (exact integer arithmetic)


def hz_mul(g, h):
    return (g[0] + h[0], g[1] + h[1], g[2] + h[2] + g[0] * h[1])


def hz_pow(g, n):
    if n < 0:
        g = (-g[0], -g[1], -g[2] + g[0] * g[1])
        n = -n
    out = (0, 0, 0)
    for _ in range(n):
        out = hz_mul(out, g)
    return out


def hz_inv(g):
    return (-g[0], -g[1], -g[2] + g[0] * g[1])


def hz_comm(g, h):
    return hz_mul(hz_mul(hz_inv(g), hz_inv(h)), hz_mul(g, h))


for a, b, c in product(range(-2, 3), repeat=3):
    g = (a, b, c)
    assert hz_mul(g, hz_inv(g)) == (0, 0, 0) == hz_mul(hz_inv(g), g)
    for n in range(-5, 8):
        assert hz_pow(g, n) == (n * a, n * b, n * c + n * (n - 1) // 2 * a * b)
    for a2, b2, c2 in product(range(-2, 3), repeat=3):
        assert hz_comm(g, (a2, b2, c2)) == (0, 0, a * b2 - a2 * b)
for n in (2, 3, 4, 5, 6):
    G = heisenberg(n)
    Z, D = G.centre(), G.derived()
    assert G.order == n ** 3 and Z == D == frozenset(((0, 0), (t,)) for t in range(n))
    assert quotient_is_b_times_b(G, Z)
assert heisenberg(3).exponent_of(heisenberg(3).elts) == 3
assert heisenberg(5).exponent_of(heisenberg(5).elts) == 5
H2 = heisenberg(2)
assert H2.order_of(((1, 1), (0,))) == 4
assert len([x for x in H2.elts if H2.order_of(x) == 2]) == 5  # so H(F_2) is D_4, not Q_8
done("grp.nilpotent.eg-heisenberg-over-rings")

# --- grp.nilpotent.eg-extraspecial-from-a-dot-product -----------------------------------


def dot_group(p, n, assoc="sample"):
    def beta(a, b):  # a = (u, v), b = (u', v'); beta = u . v'
        return (sum(a[i] * b[n + i] for i in range(n)) % p,)
    return twisted(tuple([p] * (2 * n)), (p,), beta, f"dot group p={p} n={n}", assoc=assoc)


for p, n in ((2, 1), (3, 1), (2, 2), (3, 2)):
    G = dot_group(p, n)
    Z, D = G.centre(), G.derived()
    assert G.order == p ** (2 * n + 1) and Z == D and len(Z) == p
    if p == 3:
        assert all(G.pw(x, 3) == G.e for x in G.elts)
    # the pairing on G/Z is u.v' - u'.v
    for g in list(G.elts)[:300]:
        for h in list(G.elts)[:300]:
            a, b = g[0], h[0]
            omega = (sum(a[i] * b[n + i] - b[i] * a[n + i] for i in range(n))) % p
            assert G.comm(g, h) == (tuple([0] * (2 * n)), (omega,))
done("grp.nilpotent.eg-extraspecial-from-a-dot-product")

# --- grp.nilpotent.eg-centre-larger-than-derived ----------------------------------------
a, b = (1, 0), (0, 1)
assert C4C4.order == 16 and C4C4.comm(a, b) == (2, 0)
assert C4C4.centre() == C4C4.closure([(2, 0), (0, 2)]) and len(C4C4.centre()) == 4
assert C4C4.derived() == frozenset({(0, 0), (2, 0)})
assert M16.order == 16 and M16.comm(a, b) == (4, 0)
assert M16.centre() == M16.closure([(2, 0)]) and len(M16.centre()) == 4
assert M16.derived() == frozenset({(0, 0), (4, 0)})
for G in (C4C4, M16):
    assert G.order // len(G.centre()) == 4 and quotient_is_b_times_b(G, G.centre())
    assert G.derived() < G.centre() and G.quotient_exponent(G.centre()) == 2  # G/Z = C_2 x C_2
assert (2, 0) in C4C4.centre() and (0, 2) in C4C4.centre()  # a^2 and b^2 central
assert C4C4.conj((2, 0), b) == (2, 0) and C4C4.conj(a, C4C4.pw(b, 2)) == a
assert M16.mul(M16.mul(b, (2, 0)), b) == (2, 0) and (4, 0) in M16.centre()  # b a^2 b = a^2; a^4 central
assert M16.order_of(a) == 8
done("grp.nilpotent.eg-centre-larger-than-derived")

# --- grp.nilpotent.eg-d8-not-bilinear ----------------------------------------------------
rs8 = D8.mul(r8, s8)
assert D8.comm(r8, s8) == D8.pw(r8, -2)
assert D8.comm(rs8, s8) == D8.pw(r8, 2)
assert D8.mul(D8.comm(r8, s8), D8.comm(s8, s8)) == D8.pw(r8, -2) != D8.pw(r8, 2)
assert D8.pw(rs8, 2) == D8.e
assert D8.mul(D8.mul(D8.pw(r8, 2), D8.pw(s8, 2)), D8.comm(s8, r8)) == D8.pw(r8, 4) != D8.e
assert D8.upper_central_length() == 3 and D8.comm(r8, s8) not in D8.centre()
assert D8.mul(D8.comm(r8, s8), s8) != D8.mul(s8, D8.comm(r8, s8)) and D8.pw(r8, 4) != D8.e
assert D8.order == 16
done("grp.nilpotent.eg-d8-not-bilinear")

# --- grp.nilpotent.false-power-of-product-in-class-two ------------------------------------
assert D4.pw(D4.mul(r, s), 2) == D4.e != D4.mul(D4.pw(r, 2), D4.pw(s, 2))
assert D4.mul(D4.pw(r, 2), D4.pw(s, 2)) == D4.pw(r, 2) and D4.comm(s, r) == D4.pw(r, 2) in D4.centre()
done("grp.nilpotent.false-power-of-product-in-class-two")

# --- grp.nilpotent.false-elements-of-order-p-form-subgroup --------------------------------
rs = D4.mul(r, s)
assert D4.order_of(s) == 2 and D4.order_of(rs) == 2 and D4.mul(s, rs) == D4.pw(r, 3)
assert D4.order_of(D4.mul(s, rs)) == 4
# C_3 wr C_3: (b, k) with b in (Z/3)^3, (b, k)(b', k') = (b + sigma^k b', k + k')


def shift(v, k):
    k %= 3
    return tuple(v[(i - k) % 3] for i in range(3))


def wr_mul(x, y):
    bx, kx = x
    by, ky = y
    sb = shift(by, kx)
    return (tuple((s1 + s2) % 3 for s1, s2 in zip(bx, sb)), (kx + ky) % 3)


W3 = Group([((1, 0, 0), 0), ((0, 0, 0), 1)], wr_mul, ((0, 0, 0), 0), "C_3 wr C_3")
assert W3.order == 81
omega = [x for x in W3.elts if W3.pw(x, 3) == W3.e]
assert len(omega) == 27 + 18 and W3.closure(omega) == W3.elts
assert W3.upper_central_length() == 3 and W3.exponent_of(W3.derived()) == 3
# for p = 3 the groups of order 27 are not witnesses (the two non-abelian ones checked here)
for G in (H3, M27):
    om = {x for x in G.elts if G.pw(x, 3) == G.e}
    assert G.closure(om) == frozenset(om)
# and the cube map of C_3 wr C_3 is not an endomorphism although its G' has exponent 3
assert not all(W3.pw(W3.mul(x, y), 3) == W3.mul(W3.pw(x, 3), W3.pw(y, 3)) for x in W3.elts for y in W3.elts)
done("grp.nilpotent.false-elements-of-order-p-form-subgroup")

# --- grp.nilpotent.false-derived-equals-centre-in-class-two -------------------------------
assert C2D4.order == 16 and len(C2D4.centre()) == 4 and len(C2D4.derived()) == 2
assert C2D4.is_class_at_most_two()
for G in (D4, Q8):
    assert G.centre() == G.derived() and len(G.centre()) == 2
done("grp.nilpotent.false-derived-equals-centre-in-class-two")

# --- grp.nilpotent.false-centre-index-square-in-class-two ---------------------------------
for p in (2, 3):
    def beta_uvw(a, b, p=p):  # A = U + V with U = F_p (coordinate 0), V = F_p^2; b(u, v') = u v'
        return ((a[0] * b[1]) % p, (a[0] * b[2]) % p)
    G = twisted((p, p, p), (p, p), beta_uvw, f"U x V x W, p={p}", assoc="sample")
    Z, D = G.centre(), G.derived()
    assert G.order == p ** 5 and len(Z) == p ** 2 and Z == D
    assert G.order // len(Z) == p ** 3 and not is_square(p ** 3)
    assert not any(G.closure([d]) == D for d in D)  # G' is not cyclic
done("grp.nilpotent.false-centre-index-square-in-class-two")

# --- grp.nilpotent.false-derived-elements-are-commutators-in-class-two --------------------
# the Pfaffian vanishes on decomposable 2-vectors, as a polynomial identity over Z
av = sympy.symbols("a1:5")
bv = sympy.symbols("b1:5")


def om(i, j):
    return av[i] * bv[j] - av[j] * bv[i]


pf = om(0, 1) * om(2, 3) - om(0, 2) * om(1, 3) + om(0, 3) * om(1, 2)
assert sympy.expand(pf) == 0
for p in (2, 3):
    beta, pairs = wedge_beta(4, p)
    assert pairs == [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    target = (1, 0, 0, 0, 0, 1)  # e_12 + e_34
    vecs = list(product(range(p), repeat=4))
    comms = {wedge(x, y, pairs, p) for x in vecs for y in vecs}
    assert target not in comms
    assert len(comms) < p ** 6
    # the target lies in G' = W: it is the sum of the commutators e_12 and e_34
    assert (1, 0, 0, 0, 0, 0) in comms and (0, 0, 0, 0, 0, 1) in comms
# the group itself for p = 2 (order 1024): products, commutators, centre W, on a sample
beta2, pairs2 = wedge_beta(4, 2)
G = twisted((2, 2, 2, 2), (2,) * 6, beta2, "the order-1024 group", assoc="sample")
assert G.order == 1024
rng = random.Random(3)
E = list(G.elts)
for _ in range(2000):
    g, h = rng.choice(E), rng.choice(E)
    assert G.comm(g, h) == ((0, 0, 0, 0), wedge(g[0], h[0], pairs2, 2))
for a4 in product(range(2), repeat=4):
    if any(a4):  # (a, w) with a != 0 is not central
        assert any(wedge(a4, bb, pairs2, 2) != (0,) * 6 for bb in product(range(2), repeat=4))
done("grp.nilpotent.false-derived-elements-are-commutators-in-class-two")

# --- x.grp.nilpotent.class-two.01 --------------------------------------------------------
QI3 = Q8.pw(QI, 3)
assert Q8.comm(QI, QJ) == QM and Q8.comm(QI3, QJ) == QM
assert Q8.pw(Q8.mul(QI, QJ), 2) == QM and Q8.mul(Q8.pw(QI, 2), Q8.pw(QJ, 2)) == Q1
good = [n for n in range(1, 9) if Q8.pw(Q8.mul(QI, QJ), n) == Q8.mul(Q8.pw(QI, n), Q8.pw(QJ, n))]
assert good == [1, 4, 5, 8]
assert Q8.commutators() <= {Q1, QM} == set(Q8.centre())  # class 2
done("x.grp.nilpotent.class-two.01")

# --- x.grp.nilpotent.class-two.02 --------------------------------------------------------
x, y = (1, 0, 0), (0, 1, 0)
assert hz_comm(x, y) == (0, 0, 1) and hz_comm(y, x) == (0, 0, -1)
for n in range(-6, 9):
    assert hz_pow(x, n) == (n, 0, 0) and hz_pow(y, n) == (0, n, 0)
    assert hz_mul(hz_pow(x, n), hz_pow(y, n)) == (n, n, n * n)
    assert hz_pow(hz_mul(x, y), n) == (n, n, n * (n + 1) // 2)
assert hz_pow(hz_mul(x, y), -1) == (-1, -1, 0) and hz_pow(hz_mul(x, y), 3) == (3, 3, 6)
done("x.grp.nilpotent.class-two.02")

# --- x.grp.nilpotent.class-two.03 --------------------------------------------------------
for p in (3, 5, 7):
    H = heisenberg(p)
    assert {H.pw(g, p) for g in H.elts} == {H.e}
    M = affine(p * p, [1 + p])
    assert M.order == p ** 3
    img = {M.pw(g, p) for g in M.elts}
    ker = [g for g in M.elts if M.pw(g, p) == M.e]
    assert img == set(M.centre()) and len(img) == p and len(ker) == p * p
    assert img == {(1, (p * t) % (p * p)) for t in range(p)}
    for g in M.elts:
        u, bb = g
        assert M.pw(g, p) == (1, (p * bb) % (p * p))
done("x.grp.nilpotent.class-two.03")

# --- x.grp.nilpotent.class-two.04 --------------------------------------------------------
# (a) instances: H(F_3), H(F_5) and the dot groups for p = 3 are generated by elements of order p
for G, p in ((H3, 3), (heisenberg(5), 5), (dot_group(3, 2), 3)):
    assert G.closure([g for g in G.elts if G.pw(g, p) == G.e]) == G.elts
    assert all(G.pw(g, p) == G.e for g in G.elts)
# (b) D_4 = <s, rs>, both of order 2, has an element of order 4
assert D4.closure([s, rs]) == D4.elts and D4.order_of(r) == 4
done("x.grp.nilpotent.class-two.04")

# --- x.grp.nilpotent.class-two.05 --------------------------------------------------------
Z = H4.centre()
assert quotient_is_b_times_b(H4, Z) and H4.order // len(Z) == 16 and H4.quotient_exponent(Z) == 4
assert len(H4.derived()) == 4
assert len({frozenset(H4.mul(g, z) for z in Z) for g in H4.elts if H4.pw(g, 2) in Z}) == 4  # so C_4 x C_4
done("x.grp.nilpotent.class-two.05")

# --- x.grp.nilpotent.class-two.06 --------------------------------------------------------
for G in (D3, D4, D8, Q8, H3, C2D4, W3):
    Z = G.centre()
    # Z_2: x with [x, g] central for every g
    Z2 = {x for x in G.elts if all(G.comm(x, g) in Z for g in G.elts)}
    for x in G.elts:
        hom = all(G.comm(x, G.mul(g, h)) == G.mul(G.comm(x, g), G.comm(x, h)) for g in G.elts for h in G.elts)
        assert hom == (x in Z2), G.name
    assert (Z2 == set(G.elts)) == G.is_class_at_most_two()
done("x.grp.nilpotent.class-two.06")

# --- x.grp.nilpotent.class-two.07 (instances of the formula it proves) ------------------
for G in (D4, Q8, H3, M27):
    E = list(G.elts)
    for x in E:
        for y in E[:9]:
            for z in E[:9]:
                for n in range(1, 7):
                    N = n * (n - 1) // 2
                    rhs = G.mul(G.mul(G.mul(G.pw(x, n), G.pw(y, n)), G.pw(z, n)),
                                G.mul(G.mul(G.pw(G.comm(y, x), N), G.pw(G.comm(z, x), N)), G.pw(G.comm(z, y), N)))
                    assert G.pw(G.mul(G.mul(x, y), z), n) == rhs
done("x.grp.nilpotent.class-two.07")

# --- x.grp.nilpotent.class-two.08 --------------------------------------------------------
assert (2 * 1) // 2 == 1 and all((p * (p - 1) // 2) % p == 0 for p in (3, 5, 7, 11, 13))
assert D4.pw(D4.mul(s, rs), 2) != D4.mul(D4.pw(s, 2), D4.pw(rs, 2))
done("x.grp.nilpotent.class-two.08")

# --- x.grp.nilpotent.class-two.09 --------------------------------------------------------
# in the free group on x, y, w: exactly one expression u^w v, with u and v commutators of two of
# the letters, equals [xw, y], namely [x, y]^w [w, y]


def fred(word):
    out = []
    for letter in word:
        if out and out[-1] == (letter[0], -letter[1]):
            out.pop()
        else:
            out.append(letter)
    return tuple(out)


def finv(word):
    return tuple((a_, -e_) for a_, e_ in reversed(word))


def fmul(*words):
    return fred(sum(words, ()))


def fcomm(u, v):
    return fmul(finv(u), finv(v), u, v)


FL = {c_: ((c_, 1),) for c_ in "xyw"}
target9 = fcomm(fmul(FL["x"], FL["w"]), FL["y"])
cands = {(a_, b_): fcomm(FL[a_], FL[b_]) for a_ in "xyw" for b_ in "xyw" if a_ != b_}
fits = [(ku, kv) for ku, u in cands.items() for kv, v in cands.items()
        if fmul(finv(FL["w"]), u, FL["w"], v) == target9]
assert fits == [(("x", "y"), ("w", "y"))]
# the equality after it fails in D_8, where [r, s]^s != [r, s]
assert D8.conj(D8.comm(r8, s8), s8) == D8.pw(r8, 2) != D8.comm(r8, s8)
done("x.grp.nilpotent.class-two.09")

# --- x.grp.nilpotent.class-two.10 --------------------------------------------------------
for G, p in ((D4, 2), (Q8, 2), (H3, 3), (M27, 3), (C2D4, 2), (C4C4, 2), (M16, 2), (H2, 2)):
    Z = G.centre()
    if G.order // len(Z) == p * p:
        assert len(G.derived()) == p and G.is_class_at_most_two()
        assert all(len(cl) in (1, p) for cl in G.classes())
done("x.grp.nilpotent.class-two.10")

# --- x.grp.nilpotent.class-two.11 --------------------------------------------------------
for d, p in ((2, 2), (3, 2), (2, 3), (3, 3)):
    beta, pairs = wedge_beta(d, p)
    G = twisted(tuple([p] * d), tuple([p] * len(pairs)), beta, f"wedge d={d} p={p}", assoc="sample")
    Z, D = G.centre(), G.derived()
    k = d * (d - 1) // 2
    assert len(D) == p ** k and Z == D and G.order // len(Z) == p ** d
    assert G.quotient_exponent(Z) == p
done("x.grp.nilpotent.class-two.11")

# --- x.grp.nilpotent.class-two.12 --------------------------------------------------------
# (a) instances: with three generators modulo the centre every element of G' is a commutator
for p in (2, 3, 5):
    beta, pairs = wedge_beta(3, p)
    vecs = list(product(range(p), repeat=3))
    comms = {wedge(x, y, pairs, p) for x in vecs for y in vecs}
    assert len(comms) == p ** 3
# the explicit formula of the solution: g = x^d y^s z^t, h = y^alpha' z^beta' with s beta' - t alpha' = gamma
for al, be, ga in product(range(-6, 7), repeat=3):
    if al == be == 0:
        continue
    d = gcd(al, be)
    a1, b1 = al // d, be // d
    sol = next((s_, t_) for s_ in range(-40, 41) for t_ in range(-40, 41) if s_ * b1 - t_ * a1 == ga)
    g_vec, h_vec = (d, sol[0], sol[1]), (0, a1, b1)
    # coefficients of [x,y], [x,z], [y,z] in [g, h], by bilinearity and alternation
    c_xy = g_vec[0] * h_vec[1] - g_vec[1] * h_vec[0]
    c_xz = g_vec[0] * h_vec[2] - g_vec[2] * h_vec[0]
    c_yz = g_vec[1] * h_vec[2] - g_vec[2] * h_vec[1]
    assert (c_xy, c_xz, c_yz) == (al, be, ga)
done("x.grp.nilpotent.class-two.12")

# --- x.grp.nilpotent.class-two.13 --------------------------------------------------------
QC2 = direct(Q8, cyclic(2), "Q_8 x C_2")
QC3 = direct(Q8, cyclic(3), "Q_8 x C_3")
QC4 = direct(Q8, cyclic(4), "Q_8 x C_4")
assert all_subgroups_normal(QC2) and all_subgroups_normal(QC3) and not all_subgroups_normal(QC4)
xx = (QI, 1)
Cx = QC4.closure([xx])
assert Cx == frozenset({(Q1, 0), (QI, 1), (QM, 2), (Q8.pw(QI, 3), 3)})
assert QC4.conj(xx, (QJ, 0)) == (Q8.pw(QI, 3), 1) and (Q8.pw(QI, 3), 1) not in Cx
assert QC3.mul(QC3.pw((QI, 1), 7), (Q1, 0)) == (Q8.pw(QI, 3), 1)
assert QC2.pw((QI, 1), 3) == (Q8.pw(QI, 3), 1)  # m = 3 in Q_8 x C_2
# Q_8 x Z (second coordinate an integer): (i, 1)^m = (i^m, m), and (j, 0) conjugates (i, 1) to (-i, 1)
for m_ in range(-12, 13):
    g_, k_ = Q1, 0
    for _ in range(abs(m_)):
        g_ = Q8.mul(g_, QI if m_ > 0 else Q8.inv(QI))
        k_ += 1 if m_ > 0 else -1
    assert (g_, k_) == (Q8.pw(QI, m_), m_)
assert Q8.conj(QI, QJ) == Q8.pw(QI, 3) != QI
done("x.grp.nilpotent.class-two.13")

# --- x.grp.nilpotent.class-two.14 --------------------------------------------------------
table = {}
for G in (D4, Q8, H3, M27):
    table[G.name] = [n for n in range(0, 10)
                     if all(G.pw(G.mul(x, y), n) == G.mul(G.pw(x, n), G.pw(y, n)) for x in G.elts for y in G.elts)]
assert table["D_4"] == [0, 1, 4, 5, 8, 9] and table["Q_8"] == [0, 1, 4, 5, 8, 9]
assert table["H(Z/3)"] == [0, 1, 3, 4, 6, 7, 9]
assert table["affine maps of Z/9"] == [0, 1, 3, 4, 6, 7, 9]
assert [n for n in range(0, 7) if all(D3.pw(D3.mul(x, y), n) == D3.mul(D3.pw(x, n), D3.pw(y, n))
                                       for x in D3.elts for y in D3.elts)] == [0, 1, 6]
# instances of "what else": with m = exp(G'), the good n are periodic modulo 2m (m if m is odd)
# and closed under n -> 1 - n
for G in class_two_list:
    m_ = G.exponent_of(G.derived())
    period = m_ if m_ % 2 else 2 * m_

    def good_n(n, G=G):
        return all(G.pw(G.mul(x, y), n) == G.mul(G.pw(x, n), G.pw(y, n)) for x in G.elts for y in G.elts)
    goods = {n: good_n(n) for n in range(-period, 2 * period + 1)}
    for n in range(-period, period + 1):
        assert goods[n] == goods[n + period] == goods[1 - n], (G.name, n)
done("x.grp.nilpotent.class-two.14")

# --- x.grp.nilpotent.class-two.15 --------------------------------------------------------
for p, n in ((2, 1), (3, 1), (2, 2), (3, 2)):
    G = dot_group(p, n)
    Z = G.centre()
    dim = 2 * n
    vecs = list(product(range(p), repeat=dim))

    def omega_f(a, b):
        return sum(a[i] * b[n + i] - b[i] * a[n + i] for i in range(n)) % p
    # the subgroup {(u, 0, w)} is abelian of order p^(n+1)
    L = [((tuple(u) + tuple([0] * n)), (w,)) for u in product(range(p), repeat=n) for w in range(p)]
    assert len(L) == p ** (n + 1) and all(G.mul(g, h) == G.mul(h, g) for g in L for h in L)
    # no isotropic subspace of dimension n + 1. For n = 1 that subspace is the whole plane;
    # for n = 2 it is a hyperplane, the kernel of a non-zero linear form f
    if n == 1:
        assert any(omega_f(a, b) != 0 for a in vecs for b in vecs)
    else:
        for f in vecs:
            if any(f):
                hyper = [v for v in vecs if sum(fi * vi for fi, vi in zip(f, v)) % p == 0]
                assert len(hyper) == p ** 3
                assert any(omega_f(a, b) != 0 for a in hyper for b in hyper)
done("x.grp.nilpotent.class-two.15")

# --- x.grp.nilpotent.class-two.16 --------------------------------------------------------
p = 3
H = heisenberg(p)
Z = H.centre()
# automorphisms = pairs (x', y') whose images in H/Z form a basis: (p^2 - 1)(p^2 - p) p^2 of them
basis_pairs = 0
for g in H.elts:
    for h in H.elts:
        if H.closure([g, h]) == H.elts:
            basis_pairs += 1
assert basis_pairs == (p * p - 1) * (p * p - p) * p * p == 432
# the symmetric model: (v, w)(v', w') = (v + v', w + w' + (v1 v2' - v2 v1')/2) and phi_M(v, w) = (Mv, det(M) w)
half = (p + 1) // 2


def sym_mul(g, h):
    (v1, v2), (w,) = g
    (u1, u2), (t,) = h
    return (((v1 + u1) % p, (v2 + u2) % p), ((w + t + half * (v1 * u2 - v2 * u1)) % p,))


Hs = Group([((1, 0), (0,)), ((0, 1), (0,))], sym_mul, ((0, 0), (0,)), "symmetric model")
assert Hs.order == p ** 3


def psi(g):  # model 1 -> model 2: (v, w) -> (v, w - v1 v2 / 2)
    (v1, v2), (w,) = g
    return ((v1, v2), ((w - half * v1 * v2) % p,))


for g in H.elts:
    for h in H.elts:
        assert psi(H.mul(g, h)) == Hs.mul(psi(g), psi(h))
assert len({psi(g) for g in H.elts}) == p ** 3
count = 0
for m11, m12, m21, m22 in product(range(p), repeat=4):
    det = (m11 * m22 - m12 * m21) % p
    if det == 0:
        continue
    count += 1

    def phi(g):
        (v1, v2), (w,) = g
        return (((m11 * v1 + m12 * v2) % p, (m21 * v1 + m22 * v2) % p), ((det * w) % p,))
    for g in Hs.elts:
        for h in Hs.elts:
            assert phi(Hs.mul(g, h)) == Hs.mul(phi(g), phi(h))
assert count == (p * p - 1) * (p * p - p) == 48
assert p ** 3 * (p - 1) ** 2 * (p + 1) == 432
done("x.grp.nilpotent.class-two.16")

# --- x.grp.nilpotent.class-two.17 --------------------------------------------------------
for p, n in ((2, 1), (3, 1), (2, 2), (3, 2)):
    G = dot_group(p, n)
    assert len(G.classes()) == p ** (2 * n) + p - 1
done("x.grp.nilpotent.class-two.17")
