"""Checks of the concrete claims in 06-order-of-power.md.

Run from anywhere: python3 lessons/groups/foundations/checks/order_of_power.py
Plain Python; no third-party packages. Permutations act on 1..n and compose right to left,
as in the lesson: (a b)(i) = a(b(i)).
"""
import cmath
from fractions import Fraction
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Helpers

def add_order(k, n):
    """Order of the residue k in the residues modulo n under addition."""
    k %= n
    m = 1
    while (m * k) % n != 0:
        m += 1
    return m


def mult_order(a, n):
    a %= n
    x, m = a, 1
    while x != 1 % n:
        x, m = (x * a) % n, m + 1
        assert m <= n
    return m


def multiples(k, n):
    """The set of multiples of k modulo n: the 'powers' of the residue k."""
    return frozenset((j * k) % n for j in range(n))


def mult_powers(a, n):
    return frozenset(pow(a, j, n) for j in range(n))


def perm(cycles, n):
    """Permutation of 1..n from a list of cycles, as a tuple p with p[i-1] = image of i."""
    img = list(range(1, n + 1))
    for c in cycles:
        for i, x in enumerate(c):
            img[x - 1] = c[(i + 1) % len(c)]
    return tuple(img)


def comp(*ps):
    """comp(a, b, c) = a b c, applied right to left."""
    n = len(ps[0])
    out = tuple(range(1, n + 1))
    for p in reversed(ps):
        out = tuple(p[out[i] - 1] for i in range(n))
    return out


def ident(n):
    return tuple(range(1, n + 1))


def inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x - 1] = i + 1
    return tuple(out)


def porder(p):
    e, x, m = ident(len(p)), p, 1
    while x != e:
        x, m = comp(p, x), m + 1
    return m


def sym(n):
    return [tuple(q) for q in permutations(range(1, n + 1))]


S3 = sym(3)
S4 = sym(4)
e3 = ident(3)


# quaternions as integer 4-tuples (w, x, y, z) = w + x i + y j + z k
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q1 = (1, 0, 0, 0)
Q8 = [tuple(s * (1 if i == j else 0) for j in range(4)) for i in range(4) for s in (1, -1)]


def qorder(q):
    x, m = q, 1
    while x != Q1:
        x, m = qmul(x, q), m + 1
    return m


def mm(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)) for i in range(2))


I2 = ((1, 0), (0, 1))


def mpow(X, m):
    out = I2
    if m < 0:
        (a, b), (c, d) = X
        det = a * d - b * c
        assert det in (1, -1)
        X = ((d * det, -b * det), (-c * det, a * det))
        m = -m
    for _ in range(m):
        out = mm(out, X)
    return out


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


# V4 as pairs of bits under addition mod 2
V4 = [(a, b) for a in (0, 1) for b in (0, 1)]


def vadd(x, y):
    return ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)


# ---------------------------------------------------------------------------
# grp.foundations.pair-orders-of-powers-mod-12-and-mod-13

pw = [pow(2, k, 13) for k in range(12)]
assert pw == [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7]
assert pow(2, 12, 13) == 1 and (2 * 7) % 13 == 1
assert len(set(pw)) == 12 and set(pw) == set(range(1, 13))
assert mult_order(2, 13) == 12
row1 = [add_order(k, 12) for k in range(12)]
row3 = [mult_order(x, 13) for x in pw]
assert row1 == [1, 12, 6, 4, 3, 12, 2, 12, 3, 4, 6, 12] == row3
assert row1 == [12 // gcd(12, k) for k in range(12)]
assert [pow(3, j, 13) for j in (1, 2, 3)] == [3, 9, 1] and (12 * 12) % 13 == 1
assert [pow(8, j, 13) for j in (1, 2, 3, 4)] == [8, 12, 5, 1]
assert multiples(8, 12) == {0, 8, 4} == multiples(4, 12)
assert [pow(9, j, 13) for j in (1, 2, 3)] == [9, 3, 1]
assert mult_powers(9, 13) == mult_powers(3, 13) == {1, 3, 9}
assert [pow(5, j, 13) for j in (1, 2, 3, 4)] == [5, 12, 8, 1]
assert mult_powers(5, 13) == mult_powers(8, 13)
assert multiples(3, 12) == multiples(9, 12) == {0, 3, 6, 9}
assert [k for k in range(12) if multiples(k, 12) == multiples(1, 12)] == [1, 5, 7, 11]
assert all(mult_powers(pow(2, k, 13), 13) == mult_powers(pow(2, gcd(12, k), 13), 13) for k in range(12))
done("grp.foundations.pair-orders-of-powers-mod-12-and-mod-13")

# --- instances of the theorems (not marked script) ---------------------------
for n in range(1, 41):
    for k in range(-2 * n, 2 * n + 1):
        d = gcd(n, k)
        # powers-of-a-power, parts 1-3, in the residues mod n (g = 1, g^k = k)
        assert multiples(k, n) == multiples(d, n) and len(multiples(k, n)) == n // d
        assert (d == 1) == (add_order(k, n) == n) == ((1 % n) in multiples(k, n)) == (multiples(k, n) == multiples(1, n))
        for j in range(n):
            assert (multiples(j, n) == multiples(k, n)) == (gcd(n, j) == gcd(n, k)) == (add_order(j, n) == add_order(k, n))
    assert multiples(-1, n) == multiples(1, n)
    for m in range(-n, 2 * n + 1):
        d = gcd(m, n)
        sols = {j for j in range(n) if (j * m) % n == 0}
        assert sols == set(multiples(n // d, n)) and len(sols) == d
        assert sols == {j for j in range(n) if (j * d) % n == 0}
    # Exercise 9: |g^k| = d iff k = r n/d with gcd(r, d) = 1
    for dd in range(1, n + 1):
        ks = [k for k in range(n) if add_order(k, n) == dd]
        if n % dd:
            # Exercise 9 (b): the count is 0, while the r in 0..d-1 coprime to d number at least 1
            assert ks == [] and len([r for r in range(dd) if gcd(r, dd) == 1]) >= 1
        else:
            c = n // dd
            assert ks == [r * c for r in range(dd) if gcd(r, dd) == 1]
            assert len(ks) == phi(dd)
print("instances: powers-of-a-power, roots-of-identity-among-powers, Exercise 9 for n <= 40")

# ---------------------------------------------------------------------------
# grp.foundations.eg-powers-of-an-element-of-order-100
n = 100
assert gcd(100, 35) == 5 and add_order(35, 100) == 20
assert multiples(35, 100) == multiples(5, 100)
assert 5 == 3 * 35 - 100 and (3 * 35) % 100 == 5
assert [k for k in range(100) if add_order(k, 100) == 10] == [10, 30, 70, 90]
assert all(multiples(k, 100) == multiples(10, 100) for k in (10, 30, 70, 90)) and len(multiples(10, 100)) == 10
assert gcd(15, 100) == 5
assert sorted(j for j in range(100) if (15 * j) % 100 == 0) == [0, 20, 40, 60, 80]
gens = [k for k in range(100) if gcd(k, 100) == 1]
assert len(gens) == 40 and gens == [k for k in range(100) if k % 2 and k % 5]
assert len([k for k in range(100) if k % 2]) == 50 and len([k for k in range(100) if k % 2 and k % 5 == 0]) == 10
done("grp.foundations.eg-powers-of-an-element-of-order-100")

# grp.foundations.eg-translation-by-8-modulo-12
assert add_order(8, 12) == 3


def cycles_of(f, elements):
    seen, out = set(), []
    for x in elements:
        if x in seen:
            continue
        cyc, y = [x], f(x)
        while y != x:
            cyc.append(y)
            y = f(y)
        seen |= set(cyc)
        out.append(cyc)
    return out


cyc = cycles_of(lambda x: (x + 8) % 12, range(12))
assert cyc == [[0, 8, 4], [1, 9, 5], [2, 10, 6], [3, 11, 7]]
sigma = perm([list(range(1, 13))], 12)          # x -> x + 1, residues 0..11 written as points 1..12
s8 = ident(12)
for _ in range(8):
    s8 = comp(sigma, s8)
assert sorted(sorted(c) for c in cycles_of(lambda i: s8[i - 1], range(1, 13))) == \
    sorted(sorted(x + 1 for x in c) for c in cyc)
assert porder(sigma) == 12 and porder(s8) == 3
for n in range(1, 31):
    for k in range(1, n + 1):
        cs = cycles_of(lambda x: (x + k) % n, range(n))
        assert len(cs) == gcd(n, k) and all(len(c) == n // gcd(n, k) for c in cs)
done("grp.foundations.eg-translation-by-8-modulo-12")

# grp.foundations.eg-cycles-of-left-multiplication-in-s3
c = perm([[1, 2, 3]], 3)
a = perm([[1, 2]], 3)
c2 = comp(c, c)
assert porder(c) == 3 and porder(a) == 2
assert comp(c, a) == perm([[1, 3]], 3) and comp(c2, a) == perm([[2, 3]], 3)
assert set([e3, c, c2, a, comp(c, a), comp(c2, a)]) == set(S3)
cyc_c = cycles_of(lambda x: comp(c, x), S3)
assert sorted(map(frozenset, cyc_c), key=sorted) == sorted([frozenset([e3, c, c2]), frozenset([a, comp(c, a), comp(c2, a)])], key=sorted)
assert comp(a, c) == perm([[2, 3]], 3) and comp(a, c2) == perm([[1, 3]], 3)
cyc_a = cycles_of(lambda x: comp(a, x), S3)
assert {frozenset(x) for x in cyc_a} == {frozenset([e3, a]), frozenset([c, comp(a, c)]), frozenset([c2, comp(a, c2)])}
assert comp(c, a) != comp(a, c)
done("grp.foundations.eg-cycles-of-left-multiplication-in-s3")

# comparison of the proofs of order-divides-group-order: in S_3 the product of all six elements depends on the order
prods = {comp(*order) for order in permutations(S3)}
assert len(prods) > 1
# instances of grp.foundations.order-divides-group-order
assert all(24 % porder(p) == 0 for p in S4)
assert all(8 % qorder(q) == 0 for q in Q8) and len(set(Q8)) == 8
for n in range(2, 41):
    U = [x for x in range(1, n) if gcd(x, n) == 1]
    assert all(len(U) % mult_order(x, n) == 0 and pow(x, len(U), n) == 1 for x in U)
print("instances: order-divides-group-order in S_4, Q_8 and the units mod n for n <= 40")

# ---------------------------------------------------------------------------
# false statements

# grp.foundations.false-order-of-power-is-quotient
assert add_order(1, 4) == 4 and add_order(2, 4) == 2
for n in (2, 3):
    assert all(add_order(k, n) == n for k in range(1, n))


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))


for n in range(1, 61):
    holds = all(add_order(k, n) == n for k in range(1, n))
    assert holds == (n == 1 or is_prime(n))
    # "n | km and n does not divide k imply n | m" for all integers k, m (residues suffice)
    implication = all(m % n == 0 for k in range(n) for m in range(n) if (k * m) % n == 0 and k % n != 0)
    assert implication == (n == 1 or is_prime(n))
done("grp.foundations.false-order-of-power-is-quotient")

# grp.foundations.false-order-of-root
assert add_order(1, 3) == 3 and add_order(2, 3) == 3
for n in range(1, 41):
    for k in range(1, 41):
        m = add_order(k, n)
        assert n == m * gcd(n, k) and (n == k * m) == (n % k == 0)
done("grp.foundations.false-order-of-root")

# grp.foundations.false-same-order-same-power
assert add_order(1, 5) == add_order(2, 5) == 5 and 2 not in (1, (-1) % 5) and (-1) % 5 == 4
for n in range(1, 61):
    holds = all(j % n in (k % n, (-k) % n) for j in range(n) for k in range(n) if add_order(j, n) == add_order(k, n))
    assert holds == (n in (1, 2, 3, 4, 6))
    assert holds == all(phi(d) <= 2 for d in range(1, n + 1) if n % d == 0)
v_inv = [x for x in V4 if x != (0, 0)]
assert all(vadd(x, x) == (0, 0) for x in v_inv)
assert len({frozenset([(0, 0), x]) for x in v_inv}) == 3
done("grp.foundations.false-same-order-same-power")

# grp.foundations.false-order-of-product-divides-lcm
a, b = perm([[1, 2]], 3), perm([[2, 3]], 3)
ab = comp(a, b)
assert porder(a) == porder(b) == 2 and ab == perm([[1, 2, 3]], 3) and porder(ab) == 3
assert comp(ab, ab) == perm([[1, 3, 2]], 3) and comp(a, a, b, b) == e3
done("grp.foundations.false-order-of-product-divides-lcm")

# grp.foundations.false-product-of-finite-orders-finite
A = ((0, -1), (1, 0))
C = ((0, 1), (-1, -1))
assert [mpow(A, m) == I2 for m in range(1, 5)] == [False, False, False, True]
assert mpow(C, 2) == ((-1, -1), (1, 0)) and mpow(C, 3) == I2 and mpow(C, 1) != I2 and mpow(C, 2) != I2
AC = mm(A, C)
assert AC == ((1, 1), (0, 1))
for M in (A, C, AC):
    assert M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1
for m in range(-50, 51):
    assert mpow(AC, m) == ((1, m), (0, 1))
s = lambda x: -x
r = lambda x: 1 - x
for x in [Fraction(p, q) for p in range(-7, 8) for q in (1, 2, 3)]:
    assert s(s(x)) == x and r(r(x)) == x and s(r(x)) == x - 1
    y = x
    for k in range(1, 30):
        y = s(r(y))
        assert y == x - k
assert s(Fraction(1)) != 1 and r(Fraction(0)) != 0
done("grp.foundations.false-product-of-finite-orders-finite")

# grp.foundations.false-element-of-group-order
assert sorted(porder(p) for p in S3) == [1, 2, 2, 2, 3, 3]
assert sorted(1 if x == (0, 0) else 2 for x in V4) == [1, 2, 2, 2]
assert all(vadd(x, x) == (0, 0) for x in V4)
assert sorted(qorder(q) for q in Q8) == [1, 2, 4, 4, 4, 4, 4, 4]
for p in (2, 3):
    assert all(add_order(k, p) == p for k in range(1, p))
done("grp.foundations.false-element-of-group-order")

# grp.foundations.false-power-of-size-is-neutral-in-a-monoid
M = [0, 1]
assert all(x * y in M for x in M for y in M) and all(1 * x == x == x * 1 for x in M)
assert 0 ** 2 == 0 != 1 and all(0 ** k == 0 for k in range(1, 20))
assert 0 * 0 == 0 * 1
done("grp.foundations.false-power-of-size-is-neutral-in-a-monoid")

# grp.foundations.false-every-involution-is-central
assert comp(a, b) == perm([[1, 2, 3]], 3) and comp(b, a) == perm([[1, 3, 2]], 3)
assert comp(a, b, inv(a)) == perm([[1, 3]], 3)
done("grp.foundations.false-every-involution-is-central")

# grp.foundations.false-central-involution-is-unique
assert all(vadd(x, y) == vadd(y, x) for x in V4 for y in V4) and len(v_inv) == 3
r4, s4 = perm([[1, 2, 3, 4]], 4), perm([[2, 4]], 4)
D4 = {ident(4)}
frontier = [ident(4)]
while frontier:
    x = frontier.pop()
    for gen in (r4, s4):
        y = comp(gen, x)
        if y not in D4:
            D4.add(y)
            frontier.append(y)
assert len(D4) == 8
half = comp(r4, r4)
assert half == perm([[1, 3], [2, 4]], 4)
assert all(comp(half, x) == comp(x, half) for x in D4)
invols = [x for x in D4 if porder(x) == 2]
assert len(invols) == 5 and len([x for x in invols if x != half]) == 4
done("grp.foundations.false-central-involution-is-unique")

# grp.foundations.false-element-with-only-its-inverse-is-central
cc = perm([[1, 2, 3]], 3)
assert sorted(p for p in S3 if porder(p) == 3) == sorted([cc, inv(cc)]) and inv(cc) == perm([[1, 3, 2]], 3)
assert comp(cc, a) == perm([[1, 3]], 3) and comp(a, cc) == perm([[2, 3]], 3)
assert comp(a, cc, inv(a)) == inv(cc)
assert all(comp(x, cc, inv(x)) in (cc, inv(cc)) for x in S3)
done("grp.foundations.false-element-with-only-its-inverse-is-central")

# grp.foundations.false-solutions-of-x-to-the-m-count-gcd
assert len([x for x in V4 if vadd(x, x) == (0, 0)]) == 4 and gcd(2, 4) == 2
assert len([p for p in S3 if comp(p, p) == e3]) == 4 and gcd(2, 6) == 2
done("grp.foundations.false-solutions-of-x-to-the-m-count-gcd")

# ---------------------------------------------------------------------------
# exercises

# x.grp.foundations.order-of-power.01
assert [add_order(k, 60) for k in (14, -25, 45, 59, 0)] == [30, 12, 4, 60, 1]
assert [k for k in range(60) if multiples(k, 60) == multiples(25, 60)] == [5, 25, 35, 55]
assert (-25) % 60 == 35
done("x.grp.foundations.order-of-power.01")

# x.grp.foundations.order-of-power.02
lists = {n: [k for k in range(n) if (1 % n) in multiples(k, n)] for n in (12, 18, 30, 100)}
assert lists[12] == [1, 5, 7, 11] and lists[18] == [1, 5, 7, 11, 13, 17]
assert lists[30] == [1, 7, 11, 13, 17, 19, 23, 29]
assert [len(lists[n]) for n in (12, 18, 30, 100)] == [4, 6, 8, 40]
done("x.grp.foundations.order-of-power.02")

# x.grp.foundations.order-of-power.03
sol = lambda m: sorted(j for j in range(24) if (j * m) % 24 == 0)
assert sol(9) == [0, 8, 16] and sol(16) == [0, 3, 6, 9, 12, 15, 18, 21] and sol(-10) == [0, 12]
assert (8 * 9) % 24 == 0 and (4 * 9) % 24 == 12
done("x.grp.foundations.order-of-power.03")

# x.grp.foundations.order-of-power.04
assert all(n % add_order(k, n) == 0 for n in range(1, 41) for k in range(-n, n + 1))
assert [n for n in range(1, 31) if 30 % n == 0 and n // gcd(n, 6) == 5] == [5, 10, 15, 30]
assert all(add_order(6, n) == 5 for n in (5, 10, 15, 30))
assert all((add_order(2, n) == n) == (n % 2 == 1) for n in range(1, 61))
assert multiples(4, 12) == multiples(8, 12) and (2 * 8) % 12 == 4
assert add_order(2, 10) == add_order(4, 10) == 5 and 4 not in (2, (-2) % 10) and (-2) % 10 == 8
done("x.grp.foundations.order-of-power.04")

# x.grp.foundations.order-of-power.06
cands = [n for n in range(1, 61) if 60 % n == 0 and n // gcd(n, 4) == 15 and n // gcd(n, 6) == 10]
assert cands == [60]
assert [n for n in range(1, 61) if 60 % n == 0 and n // gcd(n, 4) == 15] == [15, 30, 60]
assert [n for n in range(1, 61) if 60 % n == 0 and n // gcd(n, 6) == 10] == [20, 60]
assert add_order(4, 60) == 15 and add_order(6, 60) == 10
assert add_order(4, 15) == 15 and add_order(6, 20) == 10
done("x.grp.foundations.order-of-power.06")

# x.grp.foundations.order-of-power.07
assert [pow(3, k, 17) for k in (2, 4, 8)] == [9, 13, 16] and mult_order(3, 17) == 16
p3 = [pow(3, k, 17) for k in range(16)]
assert p3 == [1, 3, 9, 10, 13, 5, 15, 11, 16, 14, 8, 7, 4, 12, 2, 6]
assert sorted(p3) == list(range(1, 17))
by_order = {}
for k in range(16):
    by_order.setdefault(mult_order(p3[k], 17), []).append(p3[k])
assert by_order == {1: [1], 16: [3, 10, 5, 11, 14, 7, 12, 6], 8: [9, 15, 8, 2], 4: [13, 4], 2: [16]}
assert sorted(x for x in range(1, 17) if pow(x, 12, 17) == 1) == sorted([1, 13, 16, 4])
assert sorted(mult_powers(13, 17)) == sorted([1, 13, 16, 4])
assert sorted(x for x in range(1, 17) if mult_powers(x, 17) == mult_powers(9, 17)) == [2, 8, 9, 15]
done("x.grp.foundations.order-of-power.07")

# x.grp.foundations.order-of-power.08 (z = e^(2 pi i k/n) represented by the residue k mod n)
def cplx_order(n, k, limit=200):
    z = cmath.exp(2j * cmath.pi * k / n)
    w = z
    for m in range(1, limit):
        if abs(w - 1) < 1e-9:
            return m
        w *= z
    return None


for n in range(1, 25):
    for k in range(-n, n + 1):
        assert cplx_order(n, k) == add_order(k, n) == n // gcd(n, k)
assert [k for k in range(12) if add_order(k, 12) == 12] == [1, 5, 7, 11]
assert add_order(14, 35) == 5 and add_order(-6, 8) == 4
assert cplx_order(35, 14) == 5 and cplx_order(8, -6) == 4
assert len([j for j in range(18) if (12 * j) % 18 == 0]) == 6 == gcd(12, 18)
assert {j for j in range(18) if (12 * j) % 18 == 0} == set(multiples(3, 18))
roots18 = [cmath.exp(2j * cmath.pi * j / 18) for j in range(18)]
assert len([z for z in roots18 if abs(z ** 12 - 1) < 1e-9]) == 6
done("x.grp.foundations.order-of-power.08")

# Exercise 9 (c), instance of the statement
assert [k for k in range(36) if add_order(k, 36) == 9] == [4, 8, 16, 20, 28, 32]
assert add_order(12, 36) == 3
print("instance: Exercise 9 (c)")

# Exercise 10 (instances only)
a4, b4 = perm([[1, 2, 3, 4]], 4), perm([[2, 4]], 4)
assert porder(a4) == 4 and comp(a4, a4) == perm([[1, 3], [2, 4]], 4)
assert comp(a4, a4, b4) == perm([[1, 3]], 4) == comp(b4, a4, a4)
assert comp(a4, b4) == perm([[1, 2], [3, 4]], 4) and comp(b4, a4) == perm([[1, 4], [2, 3]], 4)


def ppow(p, k):
    out = ident(len(p))
    q = p if k >= 0 else inv(p)
    for _ in range(abs(k)):
        out = comp(q, out)
    return out


for x in S4:
    n = porder(x)
    if n in (3, 4):
        for k in range(1, n):
            if gcd(k, n) == 1:
                xk = ppow(x, k)
                for y in S4:
                    if comp(xk, y) == comp(y, xk):
                        assert comp(x, y) == comp(y, x)
print("instances: Exercise 10 (witness of (c); (b) in S_4)")

# Exercise 11 (instances only)
assert pow(3, 6, 7) == 1 and pow(3, 100, 7) == 4 and 100 == 6 * 16 + 4
assert pow(7, 4, 100) == 1 and pow(7, 2026, 100) == 49 and 2026 == 4 * 506 + 2 and phi(100) == 40
assert mult_order(7, 100) == 4
for n in range(2, 61):
    for a_ in range(-30, 31):
        if gcd(a_, n) == 1:
            assert pow(a_ % n, phi(n), n) == 1
for p in (2, 3, 5, 7, 11, 13):
    assert all(pow(a_ % p, p, p) == a_ % p for a_ in range(-30, 31))
print("instances: Exercise 11")

# x.grp.foundations.order-of-power.14
a, b = perm([[1, 2]], 3), perm([[1, 2, 3]], 3)
assert porder(a) == 2 and porder(b) == 3 and comp(a, b) == perm([[2, 3]], 3) and porder(comp(a, b)) == 2
assert comp(a, b, a, b) == e3 and comp(a, a, b, b) == perm([[1, 3, 2]], 3) != e3
done("x.grp.foundations.order-of-power.14")

# x.grp.foundations.order-of-power.15
assert add_order(1 + 1, 2) == 1 and add_order(1, 2) == 2
assert add_order(1 + 2, 3) == 1 and add_order(1, 3) == 3 and add_order(2, 3) == 3
done("x.grp.foundations.order-of-power.15")

# x.grp.foundations.order-of-power.16
a, b = perm([[1, 2]], 3), perm([[2, 3]], 3)
cc = inv(comp(a, b))
assert cc == perm([[1, 3, 2]], 3) and comp(a, b, cc) == e3
assert comp(cc, b, a) == perm([[1, 2, 3]], 3) and porder(comp(cc, b, a)) == 3
# (d) remark: the other non-cyclic rearrangements acb and bac also have order 3 for these a, b, c
assert porder(comp(a, cc, b)) == 3 and porder(comp(b, a, cc)) == 3
assert all(porder(comp(x, y, z)) == porder(comp(z, x, y)) for x in S3 for y in S3 for z in S3)
assert porder(comp(a, b)) == 3
for x in S3:
    if porder(x) == 3:
        assert inv(x) != x and porder(inv(x)) == 3
# commuting pairs in S_4: |ab| <= |a||b|
assert all(porder(comp(x, y)) <= porder(x) * porder(y) for x in S4 for y in S4 if comp(x, y) == comp(y, x))
done("x.grp.foundations.order-of-power.16")

# x.grp.foundations.order-of-power.17
I, J, K, M1 = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, 0, 0, 0)
assert qmul(I, I) == qmul(J, J) == qmul(K, K) == M1 and qmul(I, J) == K and qmul(J, I) == (0, 0, 0, -1)
assert [q for q in Q8 if qorder(q) == 2] == [M1]
assert all(qmul(M1, q) == qmul(q, M1) for q in Q8)
assert len([x for x in V4 if x != (0, 0)]) == 3
for d in (3, 4):
    for x in S4:
        if porder(x) == d:
            assert inv(x) != x and porder(inv(x)) == d
trans = [p for p in S3 if porder(p) == 2]
assert sorted(trans) == sorted([perm([[1, 2]], 3), perm([[1, 3]], 3), perm([[2, 3]], 3)])
assert all(any(comp(t, x) != comp(x, t) for x in S3) for t in trans)
t12, t13, t23 = perm([[1, 2]], 3), perm([[1, 3]], 3), perm([[2, 3]], 3)
assert comp(t13, t12) == perm([[1, 2, 3]], 3) and comp(t12, t13) == perm([[1, 3, 2]], 3)
for n in range(1, 13):   # residues mod n: odd number of involutions when n is even, none when odd
    count = len([k for k in range(n) if add_order(k, n) == 2])
    assert count == (1 if n % 2 == 0 else 0)
assert len([p for p in S4 if porder(p) == 2]) % 2 == 1 and len([x for x in D4 if porder(x) == 2]) % 2 == 1
done("x.grp.foundations.order-of-power.17")

# Exercise 18 (instances only)
for m in range(1, 61):
    for n in range(1, 61):
        if m * n <= 60 and gcd(m, n) == 1:
            N = m * n
            xs = [(x, y) for x in range(N) for y in range(N)
                  if (x + y) % N == 1 % N and add_order(x, N) == m and add_order(y, N) == n]
            assert len(xs) == 1
assert (4 + 9) % 12 == 1 and add_order(4, 12) == 3 and add_order(9, 12) == 4
assert {(x + y) % 4 for x in (0, 2) for y in (0, 2)} == {0, 2}
print("instances: Exercise 18")

# Exercise 19 (instances only)
for n in range(3, 31):
    a_ = lambda x, n=n: (-x) % n
    b_ = lambda x, n=n: (1 - x) % n
    A_ = tuple(a_(x) for x in range(n))
    B_ = tuple(b_(x) for x in range(n))
    idn = tuple(range(n))
    assert A_ != idn and B_ != idn and A_ != B_
    assert tuple(A_[A_[x]] for x in range(n)) == idn and tuple(B_[B_[x]] for x in range(n)) == idn
    AB = tuple(A_[B_[x]] for x in range(n))
    assert AB == tuple((x - 1) % n for x in range(n))
    k, y = 1, AB
    while y != idn:
        y, k = tuple(AB[y[x]] for x in range(n)), k + 1
    assert k == n
    if n % 2:
        j = (n + 1) // 2
        Rj = tuple((x - j) % n for x in range(n))      # (ab)^j
        Rmj = tuple((x + j) % n for x in range(n))     # (ab)^(-j)
        conj = tuple(Rmj[A_[Rj[x]]] for x in range(n))
        assert conj == B_
print("instances: Exercise 19")

# Exercise 20 (instances only)
assert sorted((8 * j) % 12 for j in range(12)) == sorted([0, 8, 4] * 4)
assert [j for j in range(12) if (8 * j) % 12 == 4] == [2, 5, 8, 11]
for n in range(1, 31):
    for k in range(-n, n + 1):
        d = gcd(n, k)
        images = [(j * k) % n for j in range(n)]
        assert set(images) == set(multiples(d, n)) and len(set(images)) == n // d
        assert all(images.count(x) == d for x in set(images))
print("instances: Exercise 20")
