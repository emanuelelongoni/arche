"""Checks of the concrete claims in 04-order-of-element.md.

Run from anywhere: python3 lessons/groups/foundations/checks/order_of_element.py
Needs sympy (pip install sympy). Points of permutations are numbered from 0 here, from 1 in the lesson.
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd

from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import DihedralGroup, SymmetricGroup


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Finite groups as (elements, multiplication, identity)

class Group:
    def __init__(self, name, elements, mul, e):
        self.name, self.elements, self.mul, self.e = name, list(elements), mul, e

    def power(self, g, k):
        assert k >= 0
        out = self.e
        for _ in range(k):
            out = self.mul(out, g)
        return out

    def order(self, g):
        x, k = g, 1
        while x != self.e:
            x, k = self.mul(x, g), k + 1
            assert k <= len(self.elements), "element of infinite order in a finite group?"
        return k

    def inverse(self, g):
        return next(h for h in self.elements if self.mul(g, h) == self.e)


def residues(n):
    return Group(f"Z/{n}", range(n), lambda a, b: (a + b) % n, 0)


def units(n):
    return Group(f"U({n})", [a for a in range(1, n) if gcd(a, n) == 1] if n > 1 else [0],
                 lambda a, b: (a * b) % n, 1 % n)


def perm_group(name, gens):
    els = list(PermutationGroup(gens).generate())
    n = gens[0].size
    return Group(name, els, lambda a, b: b * a, Permutation(list(range(n))))  # (a b)(i) = a(b(i))


def matmul(X, Y):
    (a, b), (c, d) = X
    (p, q), (r, s) = Y
    return ((a * p + b * r, a * q + b * s), (c * p + d * r, c * q + d * s))


I2 = ((1, 0), (0, 1))


def quaternion_group():
    i = ((1j, 0), (0, -1j))
    j = ((0, 1), (-1, 0))
    els = {I2}
    frontier = [I2]
    while frontier:
        x = frontier.pop()
        for g in (i, j):
            y = matmul(x, g)
            if y not in els:
                els.add(y)
                frontier.append(y)
    return Group("Q8", els, matmul, I2)


def isomorphic(G, H):
    """Brute force: is there a bijection G -> H respecting products? (small groups only)"""
    if len(G.elements) != len(H.elements):
        return False
    if sorted(G.order(g) for g in G.elements) != sorted(H.order(h) for h in H.elements):
        return False
    gs = G.elements
    for image in permutations(H.elements):
        f = dict(zip(gs, image))
        if all(f[G.mul(a, b)] == H.mul(f[a], f[b]) for a in gs for b in gs):
            return True
    return False


S3 = perm_group("S3", [Permutation([[0, 1]], size=3), Permutation([[0, 1, 2]], size=3)])
S4 = Group("S4", list(SymmetricGroup(4).generate()), lambda a, b: b * a, Permutation(list(range(4))))
D5 = Group("D5", list(DihedralGroup(5).generate()), lambda a, b: b * a, Permutation(list(range(5))))
D4 = Group("D4", list(DihedralGroup(4).generate()), lambda a, b: b * a, Permutation(list(range(4))))
Q8 = quaternion_group()

# --- grp.foundations.pair-powers-repeat -----------------------------------------------
assert [pow(3, k, 7) for k in range(1, 9)] == [3, 2, 6, 4, 5, 1, 3, 2]
assert (3 * 5) % 7 == 1 and pow(3, 5, 7) == 5
A = ((0, -1), (1, 0))
A2, A3 = matmul(A, A), matmul(matmul(A, A), A)
assert A2 == ((-1, 0), (0, -1)) and A3 == ((0, 1), (-1, 0)) and matmul(A3, A) == I2
assert matmul(A3, A) == I2 and matmul(A, A3) == I2  # A^{-1} = A^3
for k in range(0, 40):
    assert (pow(3, k, 7) == 1) == (k % 6 == 0)
assert len({pow(3, k, 7) for k in range(60)}) == 6
done("grp.foundations.pair-powers-repeat")

# --- grp.foundations.eg-orders-of-residues-mod-12 --------------------------------------
Z12 = residues(12)
table = [1, 12, 6, 4, 3, 12, 2, 12, 3, 4, 6, 12]
assert [Z12.order(k) for k in range(12)] == table
assert [12 // gcd(12, k) for k in range(12)] == table
assert [k for k in range(12) if Z12.order(k) == 12] == [1, 5, 7, 11]
assert [k for k in range(12) if Z12.order(k) == 2] == [6]
assert [(8 * m) % 12 for m in (1, 2, 3)] == [8, 4, 0]
done("grp.foundations.eg-orders-of-residues-mod-12")

# --- grp.foundations.eg-quarter-turn-and-shear -----------------------------------------
P = I2
powers_of_A = []
for k in range(1, 5):
    P = matmul(P, A)
    powers_of_A.append(P)
assert powers_of_A[3] == I2 and all(M != I2 for M in powers_of_A[:3])
assert len(set(powers_of_A)) == 4
B = ((1, 1), (0, 1))


def B_power(m):
    return ((1, m), (0, 1))


P = I2
for m in range(0, 21):
    assert P == B_power(m)
    P = matmul(P, B)
for m in range(1, 21):
    assert matmul(B_power(m), B_power(-m)) == I2 and matmul(B_power(-m), B_power(m)) == I2
assert all(B_power(m) != I2 for m in range(-20, 21) if m != 0)
done("grp.foundations.eg-quarter-turn-and-shear")

# --- grp.foundations.eg-orders-of-units-mod-15 -----------------------------------------
U15 = units(15)
assert U15.elements == [1, 2, 4, 7, 8, 11, 13, 14]
assert {a: (a * a) % 15 for a in U15.elements} == {1: 1, 2: 4, 4: 1, 7: 4, 8: 4, 11: 1, 13: 4, 14: 1}
orders15 = {a: U15.order(a) for a in U15.elements}
assert orders15 == {1: 1, 4: 2, 11: 2, 14: 2, 2: 4, 7: 4, 8: 4, 13: 4}
assert 8 not in orders15.values()
done("grp.foundations.eg-orders-of-units-mod-15")

# --- grp.foundations.eg-conjugation-relation-and-a-congruence --------------------------
def affine(u, v):
    """The bijection x -> u x + v of the residues mod 7, as a tuple of images."""
    return tuple((u * x + v) % 7 for x in range(7))


def compose(f, g):  # (f g)(x) = f(g(x))
    return tuple(f[g[x]] for x in range(7))


Aff = Group("affine maps mod 7", {affine(u, v) for u in range(1, 7) for v in range(7)}, compose, affine(1, 0))
a, b = affine(2, 0), affine(1, 1)
assert compose(a, affine(4, 0)) == Aff.e  # a^{-1}(x) = 4x
assert compose(compose(a, b), affine(4, 0)) == affine(1, 2) == compose(b, b)
assert Aff.order(a) == 3 and Aff.order(b) == 7 and (2 ** 3 - 1) % 7 == 0
# the general claim, on every pair in the affine group and in S4 and D5
for G in (Aff, S4, D5):
    for x in G.elements:
        for y in G.elements:
            conj = G.mul(G.mul(x, y), G.inverse(x))
            q = G.order(y)
            for k in range(q):
                if conj == G.power(y, k):
                    assert (k ** G.order(x) - 1) % q == 0
done("grp.foundations.eg-conjugation-relation-and-a-congruence")

# --- grp.foundations.false-order-of-power-is-n-over-k ----------------------------------
Z6 = residues(6)
assert Z6.order(1) == 6 and Z6.order(4) == 3 == 6 // gcd(6, 4)
assert [(4 * m) % 6 for m in (1, 2, 3)] == [4, 2, 0]
assert Z6.order(0) == 1 and Z6.order((-1) % 6) == 6  # k = 0 and k = -1
for n in range(1, 40):  # |g^k| is the least m >= 1 with n | mk, which is n/gcd(n, k); n/k only for k | n
    for k in range(1, 40):
        least = next(m for m in range(1, n + 1) if (m * k) % n == 0)
        assert least == n // gcd(n, k) and (least * k == n) == (n % k == 0)
done("grp.foundations.false-order-of-power-is-n-over-k")

# --- grp.foundations.false-kth-power-trivial-means-order-k -----------------------------
assert (12 * 6) % 12 == 0 and Z12.order(6) == 2
done("grp.foundations.false-kth-power-trivial-means-order-k")

# --- grp.foundations.false-order-divisible-by-four-gives-order-four ---------------------
# corners of the rectangle 0, 1, 2, 3 in order round it; the long sides are 0-1 and 2-3
rect = perm_group("rectangle", [Permutation([[0, 2], [1, 3]], size=4), Permutation([[0, 1], [2, 3]], size=4)])
assert len(rect.elements) == 4
assert sorted(rect.order(g) for g in rect.elements) == [1, 2, 2, 2]
assert Permutation([[0, 3], [1, 2]], size=4) in rect.elements
assert all(rect.power(g, 4) == rect.e for g in rect.elements)  # all four elements solve g^4 = e
assert len(U15.elements) == 8 and all(U15.order(g) != 8 for g in U15.elements)
done("grp.foundations.false-order-divisible-by-four-gives-order-four")

# --- x.grp.foundations.order-of-element.01 ---------------------------------------------
assert [30 // gcd(30, k) for k in (12, 25, 7, -18, 30)] == [5, 6, 30, 5, 1]
Z30, Z18 = residues(30), residues(18)
assert [Z30.order((k * 1) % 30) for k in (12, 25, 7, -18, 30)] == [5, 6, 30, 5, 1]
assert [k for k in range(18) if Z18.order(k) == 6] == [3, 15]
assert [k for k in range(18) if Z18.order(k) == 18] == [1, 5, 7, 11, 13, 17]
done("x.grp.foundations.order-of-element.01")

# --- x.grp.foundations.order-of-element.02 ---------------------------------------------
assert Z12.order(6) == 2  # (a)
for m in range(1, 200):  # m plays the role of |g|
    if 12 % m == 0 and 18 % m == 0:
        assert 6 % m == 0  # (b)
    if 4 % m != 0 and 8 % m == 0:
        assert m == 8  # (c)
assert (6 * 3) % 12 == 6 and (12 * 3) % 12 == 0 and Z12.order(3) == 4  # (d)
assert sorted(m for m in range(1, 13) if 12 % m == 0 and 6 % m != 0) == [4, 12]
done("x.grp.foundations.order-of-element.02")

# --- x.grp.foundations.order-of-element.03 ---------------------------------------------
U16, U20 = units(16), units(20)
assert {a: U16.order(a) for a in U16.elements} == {1: 1, 7: 2, 9: 2, 15: 2, 3: 4, 5: 4, 11: 4, 13: 4}
assert {a: U20.order(a) for a in U20.elements} == {1: 1, 9: 2, 11: 2, 19: 2, 3: 4, 7: 4, 13: 4, 17: 4}
assert [a * a % 16 for a in U16.elements] == [1, 9, 9, 1, 1, 9, 9, 1]
assert [a * a % 20 for a in U20.elements] == [1, 9, 9, 1, 1, 9, 9, 1]
for G in (U15, U16, U20):
    assert len(G.elements) == 8 and max(G.order(g) for g in G.elements) == 4
assert isomorphic(U15, U16) and isomorphic(U16, U20)
done("x.grp.foundations.order-of-element.03")

# --- x.grp.foundations.order-of-element.04 ---------------------------------------------
for N in range(2, 13):
    ZN = residues(N)
    assert len({(k * 1) % N for k in range(1, N + 1)}) == N
    assert ZN.order(1) == N
done("x.grp.foundations.order-of-element.04")

# --- x.grp.foundations.order-of-element.07 ---------------------------------------------
def involutions(G):
    return [g for g in G.elements if G.order(g) == 2]


Z8, U24 = residues(8), units(24)
assert involutions(Z8) == [4]
assert U24.elements == [1, 5, 7, 11, 13, 17, 19, 23] and len(involutions(U24)) == 7
assert [a * a - 1 for a in U24.elements[1:]] == [24, 48, 120, 168, 288, 360, 528]
assert len(involutions(U15)) == 3 and len(involutions(D4)) == 5 and len(involutions(Q8)) == 1
assert len(D4.elements) == len(Q8.elements) == 8
assert sorted(D4.order(g) for g in D4.elements) == [1, 2, 2, 2, 2, 2, 4, 4]
assert involutions(Q8) == [((-1, 0), (0, -1))]
done("x.grp.foundations.order-of-element.07")

# --- x.grp.foundations.order-of-element.08 ---------------------------------------------
assert {d: Z12.order((12 // d) % 12) for d in (1, 2, 3, 4, 6, 12)} == {d: d for d in (1, 2, 3, 4, 6, 12)}
for n in range(1, 60):  # |a^r| = s whenever |a| = rs, coprime or not
    Zn = residues(n)
    for r in range(1, n + 1):
        if n % r == 0:
            assert Zn.order(r % n) == n // r
done("x.grp.foundations.order-of-element.08")

# --- x.grp.foundations.order-of-element.09 ---------------------------------------------
cubes_S4 = [g for g in S4.elements if S4.power(g, 3) == S4.e]
assert len(cubes_S4) == 9 and 24 % 9 != 0
assert sum(1 for g in cubes_S4 if g.cycle_structure == {3: 1, 1: 1}) == 8
done("x.grp.foundations.order-of-element.09")

# --- x.grp.foundations.order-of-element.10 ---------------------------------------------
assert (3 ** 3 - 1) % 7 != 0 and (4 ** 3 - 1) == 63 and (2 ** 2 - 1) % 5 != 0 and (4 ** 2 - 1) % 5 == 0
a, b = affine(4, 0), affine(1, 1)
assert compose(a, affine(2, 0)) == Aff.e
assert compose(compose(a, b), affine(2, 0)) == affine(1, 4) == Aff.power(b, 4)
assert [pow(4, m, 7) for m in (1, 2, 3)] == [4, 2, 1]
assert Aff.order(a) == 3 and Aff.order(b) == 7
done("x.grp.foundations.order-of-element.10")

# --- x.grp.foundations.order-of-element.13 ---------------------------------------------
# (a) roots of unity, modelled exactly as Q/Z: r <-> e^{2 pi i r}; the order of m/n in lowest terms is n
for n in range(1, 40):
    for m in range(n):
        if gcd(m, n) == 1:
            r = Fraction(m, n)
            k = next(k for k in range(1, n + 1) if (k * r).denominator == 1)
            assert k == n
# (b) H_n modelled as pairs (j mod n, k); orders: finite exactly when k = 0, and then dividing n
import cmath
for n in range(1, 9):
    zeta = cmath.exp(2j * cmath.pi / n)
    for j in range(n):
        assert abs(zeta ** (j * n) - 1) < 1e-9
        for k in range(-3, 4):
            z = zeta ** j * 2 ** k
            if k != 0:
                assert all(abs(abs(z ** m) - 1) >= 0.5 - 1e-9 for m in range(1, 6))
    # distinct (j, k) give distinct numbers
    pts = [zeta ** j * 2 ** k for j in range(n) for k in range(-3, 4)]
    assert all(abs(p - q) > 1e-9 for i, p in enumerate(pts) for q in pts[i + 1:])
done("x.grp.foundations.order-of-element.13")

# --- x.grp.foundations.order-of-element.15 ---------------------------------------------
expected = {
    5: {1: [1], 2: [4], 4: [2, 3]},
    7: {1: [1], 2: [6], 3: [2, 4], 6: [3, 5]},
    11: {1: [1], 2: [10], 5: [3, 4, 5, 9], 10: [2, 6, 7, 8]},
    13: {1: [1], 2: [12], 3: [3, 9], 4: [5, 8], 6: [4, 10], 12: [2, 6, 7, 11]},
}


def totient(d):
    return sum(1 for j in range(1, d + 1) if gcd(j, d) == 1)


for p, rows in expected.items():
    Up = units(p)
    got = {}
    for g in Up.elements:
        got.setdefault(Up.order(g), []).append(g)
    assert got == rows, p
    assert all(len(v) == totient(d) for d, v in rows.items())
    assert sorted(rows) == [d for d in range(1, p) if (p - 1) % d == 0]
    assert min(rows[p - 1]) == {5: 2, 7: 3, 11: 2, 13: 2}[p]
for p in (17, 19, 23, 29, 31, 37):
    Up = units(p)
    counts = {}
    for g in Up.elements:
        counts[Up.order(g)] = counts.get(Up.order(g), 0) + 1
    assert counts == {d: totient(d) for d in range(1, p) if (p - 1) % d == 0}
assert pow(4, 2, 13) == 3 and pow(4, 3, 13) == 12 and pow(4, 6, 13) == 1
assert [x for x in range(15) if (x * x) % 15 == 1] == [1, 4, 11, 14]
done("x.grp.foundations.order-of-element.15")

# ---------------------------------------------------------------------------
# Instances only (these do not earn the mark `script`)

# grp.foundations.order-of-power: |g^k| = n / gcd(n, k) in Z/n
for n in range(1, 61):
    Zn = residues(n)
    for k in range(-60, 61):
        assert Zn.order(k % n) == n // gcd(n, k)

small = [residues(n) for n in range(1, 31)] + [units(n) for n in range(2, 41)] + [S3, S4, D4, D5, Q8, Aff]
for G in small:
    N = len(G.elements)
    orders = {g: G.order(g) for g in G.elements}
    # grp.foundations.finite-group-is-torsion: every order is at most |G|
    assert all(o <= N for o in orders.values())
    # grp.foundations.even-order-has-involution, parts 1-3
    sq = sum(1 for o in orders.values() if o <= 2)
    inv = sum(1 for o in orders.values() if o == 2)
    assert sq % 2 == N % 2
    assert (inv > 0) == (N % 2 == 0)
    if N % 2 == 0:
        assert inv % 2 == 1
    # Exercise 9: the number of solutions of x^3 = e is odd
    assert sum(1 for o in orders.values() if 3 % o == 0) % 2 == 1
    # Exercise 12: for d >= 3 the number of elements of order d is even
    for d in set(orders.values()):
        if d >= 3:
            assert sum(1 for o in orders.values() if o == d) % 2 == 0
    # the remark under grp.foundations.false-order-divisible-by-four-gives-order-four (Frobenius, not proved there):
    # when 4 divides |G|, the number of solutions of x^4 = e is a multiple of 4
    if N % 4 == 0:
        assert sum(1 for o in orders.values() if 4 % o == 0) % 4 == 0
    # Exercise 14: |G| odd iff squaring is a bijection
    squares = {G.mul(g, g) for g in G.elements}
    assert (len(squares) == N) == (N % 2 == 1)

# Exercise 12, d = 2: the residues modulo 2 and modulo 4 each have exactly one involution
assert involutions(residues(2)) == [1] and involutions(residues(4)) == [2]

# grp.foundations.order-of-conjugate: |ab| = |ba| in S4, and conjugates have equal orders
for x in S4.elements:
    for y in S4.elements:
        assert S4.order(S4.mul(x, y)) == S4.order(S4.mul(y, x))
        assert S4.order(S4.mul(S4.mul(x, y), S4.inverse(x))) == S4.order(y)

# Exercise 16: the sign of lambda_t is odd when |G| = 2m with m odd, and an index-2 subgroup exists
for G in (S3, D5, residues(6), residues(10)):
    els = G.elements
    idx = {g: i for i, g in enumerate(els)}
    t = next(g for g in els if G.order(g) == 2)
    lam_t = Permutation([idx[G.mul(t, x)] for x in els])
    assert lam_t.is_odd and len(lam_t.cyclic_form) == len(els) // 2
    K = [g for g in els if Permutation([idx[G.mul(g, x)] for x in els]).is_even]
    assert 2 * len(K) == len(els)
    assert all(G.mul(x, y) in K for x in K for y in K)
# and the comparison in the text: in A4 every lambda_t is even
A4 = Group("A4", [g for g in S4.elements if g.is_even], lambda a, b: b * a, S4.e)
idx = {g: i for i, g in enumerate(A4.elements)}
for t in A4.elements:
    if A4.order(t) == 2:
        assert Permutation([idx[A4.mul(t, x)] for x in A4.elements]).is_even

print("ok instances: order-of-power, even-order-has-involution, the Frobenius remark, order-of-conjugate, exercises 9, 12, 14, 16")
