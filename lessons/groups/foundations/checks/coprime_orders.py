"""Checks of the concrete claims in 13-coprime-orders.md.

Run from anywhere: python3 lessons/groups/foundations/checks/coprime_orders.py
Needs sympy (pip install sympy) for the permutation groups.
General statements are tested on finite ranges only; those tests are instances and do not
earn the mark `script` in the lesson. They are reported with "(instances only)".
"""
from fractions import Fraction
from itertools import product
from math import gcd

from sympy import factorint
from sympy.combinatorics import Permutation
from sympy.combinatorics.named_groups import AlternatingGroup, SymmetricGroup


def done(unit):
    print("ok", unit)


def instance(unit):
    print("ok (instances only)", unit)


# ---------------------------------------------------------------------------
# Helpers

def lcm(*xs):
    out = 1
    for x in xs:
        out = out * x // gcd(out, x)
    return out


def add_order(k, n):
    """Order of the residue k in Z/n under addition, by search."""
    m = 1
    while (m * k) % n != 0:
        m += 1
    return m


def add_span(k, n):
    return frozenset((j * k) % n for j in range(n))


def mul_order(a, n):
    """Order of the unit a modulo n, by search."""
    assert gcd(a, n) == 1
    x, m = a % n, 1
    while x != 1 % n:
        x, m = (x * a) % n, m + 1
    return m


def mul_span(a, n):
    out, x = {1 % n}, a % n
    while x not in out:
        out.add(x)
        x = (x * a) % n
    return frozenset(out)


def units(n):
    return [a for a in range(n) if gcd(a, n) == 1] if n > 1 else [0]


def pair_order(x, y, m, n):
    """Order of (x, y) in Z/m x Z/n under componentwise addition, by search."""
    k = 1
    while (k * x) % m != 0 or (k * y) % n != 0:
        k += 1
    return k


def perm(*cycles, size=6):
    """Permutation of {1..size} from cycles written with 1-based points."""
    return Permutation([[c - 1 for c in cyc] for cyc in cycles], size=size)


def comp(s, t):
    """The lesson composes right to left: (s t)(i) = s(t(i)). sympy's p*q applies p first."""
    return t * s


def split_lcm(m, n):
    """The coprime split m', n' of lcm(m, n) used in the lesson."""
    fm, fn = factorint(m), factorint(n)
    m1 = n1 = 1
    for p in set(fm) | set(fn):
        al, be = fm.get(p, 0), fn.get(p, 0)
        if al >= be:
            m1 *= p ** al
        else:
            n1 *= p ** be
    return m1, n1


def crt_exponents(qs):
    """For pairwise coprime q_i with product N: the e_i in [0, N) with e_i = 1 mod q_i, 0 mod N/q_i."""
    N = 1
    for q in qs:
        N *= q
    out = []
    for q in qs:
        c = N // q
        e = next(e for e in range(0, N, c) if e % q == 1 % q)
        out.append(e)
    return N, out


# ---------------------------------------------------------------------------
# The pair

assert add_order(4, 12) == 3 and add_order(3, 12) == 4 and add_order(7, 12) == 12
assert add_order(2, 12) == 6 and add_order(10, 12) == 6 and (2 + 10) % 12 == 0 and add_order(0, 12) == 1
a, b = perm([1, 2], size=3), perm([1, 2, 3], size=3)
assert a.order() == 2 and b.order() == 3
assert comp(a, b) == perm([2, 3], size=3) and comp(a, b).order() == 2
assert comp(b, a) == perm([1, 3], size=3) and comp(a, b) != comp(b, a)
assert comp(b, b) == perm([1, 3, 2], size=3) and (a ** 2).order() == 1 and comp(b, b).order() == 3
done("grp.foundations.pair-sums-mod-12-and-a-product-in-s3")

# ---------------------------------------------------------------------------
# The theorems, on instances

# coprime orders in Z/n and unit groups; the recovered factors
for n in range(1, 61):
    for x in range(n):
        for y in range(n):
            m_, n_ = add_order(x, n), add_order(y, n)
            k = add_order((x + y) % n, n)
            L, d = lcm(m_, n_), gcd(m_, n_)
            c = len(add_span(x, n) & add_span(y, n))
            assert L % k == 0 and k % (L // d) == 0
            assert d % c == 0 and k % (L // c) == 0
            assert c == d  # in a cyclic group the shared subgroup has order gcd(m, n)
            if c == 1:
                assert k == L
            if d == 1:
                assert k == m_ * n_ and c == 1
                # Bezout: u m + v n = 1
                u = next(u for u in range(n_ + 1) if (u * m_) % n_ == 1 % n_)
                v = (1 - u * m_) // n_
                assert u * m_ + v * n_ == 1
                s = (x + y) % n
                assert (v * n_ * s) % n == x and (u * m_ * s) % n == y
for n in [15, 16, 20, 21, 24, 35, 63, 77]:
    U = units(n)
    for x in U:
        for y in U:
            m_, n_ = mul_order(x, n), mul_order(y, n)
            k = mul_order(x * y % n, n)
            L, d = lcm(m_, n_), gcd(m_, n_)
            c = len(mul_span(x, n) & mul_span(y, n))
            assert L % k == 0 and k % (L // d) == 0 and d % c == 0 and k % (L // c) == 0
            if c == 1:
                assert k == L
            m1, n1 = split_lcm(m_, n_)
            assert m_ % m1 == 0 and n_ % n1 == 0 and gcd(m1, n1) == 1 and m1 * n1 == L
            z = pow(x, m_ // m1, n) * pow(y, n_ // n1, n) % n
            assert mul_order(z, n) == L
instance("grp.foundations.commuting-coprime-orders")
instance("grp.foundations.order-of-commuting-product")
instance("grp.foundations.element-of-lcm-order")

# pairwise coprime orders, and the factorisation of an element, in Z/N
for qs in [(2, 3), (4, 3), (2, 3, 5), (8, 9, 5), (4, 9), (3, 4, 5, 7), (1, 6), (5, 1, 2)]:
    N, es = crt_exponents(qs)
    assert sum(es) % N == 1 % N
    for q, e in zip(qs, es):
        assert add_order(e % N, N) == q  # g = 1 in Z/N, so g^e is the residue e
    # uniqueness: search all tuples of residues with the right orders and sum 1
    if N <= 60:
        cands = [[x for x in range(N) if add_order(x, N) == q] for q in qs]
        sols = [t for t in product(*cands) if sum(t) % N == 1 % N]
        assert sols == [tuple(e % N for e in es)]
    # products of elements of pairwise coprime orders have order the product
    if N <= 60:
        for t in product(*cands):
            assert add_order(sum(t) % N, N) == N
# the remark under the corollary: 3, 2, 3 in Z/6 have orders 2, 3, 2 and sum 2, of order 3
assert [add_order(x, 6) for x in (3, 2, 3)] == [2, 3, 2] and (3 + 2 + 3) % 6 == 2 and add_order(2, 6) == 3
instance("grp.foundations.pairwise-coprime-orders-product")
instance("grp.foundations.coprime-factorisation")
instance("grp.foundations.primary-factorisation-of-element")

# the exponent of a finite group: lcm of the orders, divides the order
def exponent_and_orders(elements_orders):
    orders = sorted(set(elements_orders))
    return lcm(*orders), orders


def perm_group_data(G):
    els = list(G.generate())
    e, orders = exponent_and_orders([g.order() for g in els])
    assert len(els) % e == 0
    for k in range(1, e):
        assert any((g ** k).order() != 1 for g in els)  # no smaller common exponent
    assert all((g ** e).order() == 1 for g in els)
    return len(els), orders, e


S3, S4, A4, A5, S5 = SymmetricGroup(3), SymmetricGroup(4), AlternatingGroup(4), AlternatingGroup(5), SymmetricGroup(5)
for n in range(1, 40):
    e, orders = exponent_and_orders([add_order(x, n) for x in range(n)])
    assert e == n
    e, orders = exponent_and_orders([mul_order(x, n) for x in units(n)])
    assert len(units(n)) % e == 0
instance("grp.foundations.exponent-and-element-orders")

# ---------------------------------------------------------------------------
# Examples

# sums in Z/12 against the bounds: (a, b, m, n, lcm, lcm/gcd, c, lcm/c, |a+b|)
table = [
    (4, 3, 3, 4, 12, 12, 1, 12, 12),
    (6, 4, 2, 3, 6, 6, 1, 6, 6),
    (6, 3, 2, 4, 4, 2, 2, 2, 4),
    (2, 4, 6, 3, 6, 2, 3, 2, 2),
    (2, 8, 6, 3, 6, 2, 3, 2, 6),
    (1, 2, 12, 6, 12, 2, 6, 2, 4),
    (2, 2, 6, 6, 6, 1, 6, 1, 3),
    (2, 10, 6, 6, 6, 1, 6, 1, 1),
    (3, 3, 4, 4, 4, 1, 4, 1, 2),
    (1, 5, 12, 12, 12, 1, 12, 1, 2),
]
for (x, y, m_, n_, L, Ld, c, Lc, k) in table:
    assert add_order(x, 12) == m_ and add_order(y, 12) == n_
    assert lcm(m_, n_) == L and L // gcd(m_, n_) == Ld
    assert len(add_span(x, 12) & add_span(y, 12)) == c and L // c == Lc
    assert add_order((x + y) % 12, 12) == k
assert add_span(6, 12) & add_span(3, 12) == {0, 6}
assert add_span(2, 12) & add_span(4, 12) == {0, 4, 8}
done("grp.foundations.eg-sums-in-z12-against-the-bounds")

# orders 4 and 6 give 12; orders 6 and 10 in Z/30
assert split_lcm(4, 6) == (4, 3) and split_lcm(6, 10) == (6, 5) and split_lcm(12, 18) == (4, 9)
assert add_order(3, 12) == 4 and add_order(2, 12) == 6 and (3 + 2 * 2) % 12 == 7 and add_order(7, 12) == 12
assert add_order(5, 12) == 12
for n in range(1, 61):  # commuting elements of orders 4 and 6 always have product of order 12
    for x in range(n):
        for y in range(n):
            if add_order(x, n) == 4 and add_order(y, n) == 6:
                assert add_order((x + y) % n, n) == 12
for (m_, n_) in [(4, 6)]:
    for x in range(m_):
        for y in range(n_):
            for x2 in range(m_):
                for y2 in range(n_):
                    if pair_order(x, y, m_, n_) == 4 and pair_order(x2, y2, m_, n_) == 6:
                        assert pair_order(x + x2, y + y2, m_, n_) == 12
assert add_order(5, 30) == 6 and add_order(3, 30) == 10
assert add_order(8, 30) == 15 and (5 + 2 * 3) % 30 == 11 and add_order(11, 30) == 30
done("grp.foundations.eg-element-of-order-12-from-orders-4-and-6")

# an element of order 30 as a product of its powers
assert crt_exponents((2, 3, 5)) == (30, [15, 10, 6]) and 15 + 10 + 6 == 31
assert mul_order(3, 31) == 30
assert pow(3, 15, 31) == 30 and pow(3, 10, 31) == 25 and pow(3, 6, 31) == 16
assert mul_order(30, 31) == 2 and mul_order(25, 31) == 3 and mul_order(16, 31) == 5
assert 30 * 25 * 16 % 31 == 3
done("grp.foundations.eg-order-30-split-into-three-factors")

# exponents of small groups
assert perm_group_data(S3) == (6, [1, 2, 3], 6)
assert perm_group_data(S4) == (24, [1, 2, 3, 4], 12)
assert perm_group_data(A4) == (12, [1, 2, 3], 6)
assert perm_group_data(A5) == (60, [1, 2, 3, 5], 30)
assert perm_group_data(S5) == (120, [1, 2, 3, 4, 5, 6], 60)
# V_4 as Z/2 x Z/2
assert sorted({pair_order(x, y, 2, 2) for x in range(2) for y in range(2)}) == [1, 2]
# Q_8 as quaternions with entries in {0, 1, -1}
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8 = [tuple(s if i == j else 0 for j in range(4)) for i in range(4) for s in (1, -1)]
one = (1, 0, 0, 0)


def qorder(q):
    x, m = q, 1
    while x != one:
        x, m = qmul(x, q), m + 1
    return m


assert len(Q8) == 8 and all(qmul(p, q) in Q8 for p in Q8 for q in Q8)
assert sorted(qorder(q) for q in Q8) == [1, 2, 4, 4, 4, 4, 4, 4]
# D_4 as the maps x -> s x + c of Z/4, s = 1 or -1
def dihedral(n):
    return [(s, c) for s in (1, -1) for c in range(n)]


def dmul(f, g, n):
    """(f g)(x) = f(g(x)) for f = (s, c): x -> s x + c."""
    return (f[0] * g[0], (f[0] * g[1] + f[1]) % n)


def dorder(f, n):
    x, m = f, 1
    while x != (1, 0):
        x, m = dmul(x, f, n), m + 1
    return m


assert sorted(dorder(f, 4) for f in dihedral(4)) == [1, 2, 2, 2, 2, 2, 4, 4]
# Z/4 x Z/6
po = sorted({pair_order(x, y, 4, 6) for x in range(4) for y in range(6)})
assert po == [1, 2, 3, 4, 6, 12] and lcm(*po) == 12 and pair_order(1, 1, 4, 6) == 12
done("grp.foundations.eg-exponents-of-small-groups")

# torsion in the complex units and in the reals mod 1: orders of rationals mod 1
def frac_order(x):
    k = 1
    while (k * x).denominator != 1:
        k += 1
    return k


for b_ in range(1, 30):
    for a_ in range(b_):
        if gcd(a_, b_) == 1:
            assert frac_order(Fraction(a_, b_)) == b_
assert frac_order(Fraction(3, 8)) == 8
done("grp.foundations.eg-torsion-of-complex-units-and-reals-mod-1")

# the glide reflections: the group K of pairs (k, l), (k, l)(k', l') = (k + k', (-1)^k l' + l)
def kmul(f, g):
    return (f[0] + g[0], (-1) ** (f[0] % 2) * g[1] + f[1])


def kinv(f):
    return (-f[0], -((-1) ** (f[0] % 2)) * f[1])


def kapply(f, pt):
    x, y = pt
    return (x + f[0], (-1) ** (f[0] % 2) * y + f[1])


rng = range(-3, 4)
pts = [(Fraction(1, 3), Fraction(2, 7)), (Fraction(-5, 2), Fraction(4, 3))]
for f in product(rng, rng):
    assert kmul(f, kinv(f)) == (0, 0) == kmul(kinv(f), f)
    for g in product(rng, rng):
        for pt in pts:
            assert kapply(kmul(f, g), pt) == kapply(f, kapply(g, pt))
        for h in product(range(-1, 2), range(-1, 2)):
            assert kmul(kmul(f, g), h) == kmul(f, kmul(g, h))
al, be = (1, 0), (1, 1)
assert kapply(al, (5, 7)) == (6, -7) and kapply(be, (5, 7)) == (6, -6)
assert kmul(al, al) == (2, 0) == kmul(be, be) and al != be
assert kmul(al, be) == (2, -1) and kmul(be, al) == (2, 1)
assert kinv(be) == (-1, 1) and kmul(al, kinv(be)) == (0, -1)
# powers: (k, l)^n has first entry n k; (0, l)^n = (0, n l)
for f in product(rng, rng):
    x = (0, 0)
    for n in range(1, 8):
        x = kmul(x, f)
        assert x[0] == n * f[0]
        if f[0] == 0:
            assert x == (0, n * f[1])
        if f != (0, 0):
            assert x != (0, 0)
done("grp.foundations.eg-glide-reflections-with-equal-squares")

# ---------------------------------------------------------------------------
# False statements

done("grp.foundations.false-coprime-orders-without-commuting")  # asserted with the pair above

assert add_order(1, 2) == 2 and add_order((1 + 1) % 2, 2) == 1 and lcm(2, 2) == 2
done("grp.foundations.false-commuting-product-order-is-lcm")

assert add_order(1, 4) == 4 and add_order(2, 4) == 2 and add_order(3, 4) == 4
assert add_span(1, 4) & add_span(2, 4) == {0, 2}
done("grp.foundations.false-order-lcm-forces-trivial-intersection")

# no element of order mn is a product of commuting elements of orders m, n when gcd(m, n) > 1
for n in range(1, 49):
    for x in range(n):
        for y in range(n):
            m_, n_ = add_order(x, n), add_order(y, n)
            if gcd(m_, n_) > 1:
                assert add_order((x + y) % n, n) < m_ * n_
assert [x for x in range(4) if add_order(x, 4) == 2] == [2] and (2 + 2) % 4 == 0
# products x + y with x, y in <2> = {0, 2} of Z/4 are 0, 2, 2, 0: they fill {0, 2}, never 1
assert add_span(2, 4) == {0, 2} and [(x + y) % 4 for x in (0, 2) for y in (0, 2)] == [0, 2, 2, 0]
done("grp.foundations.false-factorisation-without-coprimality")

g = perm([1, 2], [4, 5, 6])
x, y = perm([1, 3]), perm([1, 2, 3], [4, 5, 6])
assert g.order() == 6 and x.order() == 2 and y.order() == 3
assert comp(x, y) == g and comp(y, x) != g and comp(x, y) != comp(y, x)
x0, y0 = perm([1, 2]), perm([4, 5, 6])
assert comp(x0, y0) == g == comp(y0, x0) and x0 == g ** 3 and y0 == g ** 4
done("grp.foundations.false-factorisation-unique-without-commuting")

# reflections of the line: s(x) = -x, r(x) = 1 - x; s r is x -> x - 1
s_ = lambda t: -t
r_ = lambda t: 1 - t
for t in [Fraction(0), Fraction(1, 2), Fraction(-7, 3), Fraction(5)]:
    assert s_(s_(t)) == t and r_(r_(t)) == t and s_(r_(t)) == t - 1 and r_(s_(t)) == t + 1
done("grp.foundations.false-torsion-elements-form-subgroup")

assert perm_group_data(S3) == (6, [1, 2, 3], 6) and 6 not in [1, 2, 3]
done("grp.foundations.false-element-of-order-exponent")

done("grp.foundations.false-torsion-group-finite-exponent")  # order of a/b mod 1 is b: asserted above

# ---------------------------------------------------------------------------
# Exercises

# 1
assert [add_order(x, 20) for x in (4, 5, 9)] == [5, 4, 20]
assert [add_order(x, 20) for x in (2, 6, 8)] == [10, 10, 5]
assert [add_order(x, 20) for x in (10, 5, 15)] == [2, 4, 4]
assert [mul_order(x, 13) for x in (5, 3, 2)] == [4, 3, 12] and 5 * 3 % 13 == 2
assert [mul_order(x, 13) for x in (12, 5, 8)] == [2, 4, 4] and 12 * 5 % 13 == 8
assert [mul_order(x, 13) for x in (4, 10, 1)] == [6, 6, 1] and 4 * 10 % 13 == 1
assert len(add_span(2, 20) & add_span(6, 20)) == 10 and len(add_span(10, 20) & add_span(5, 20)) == 2
assert len(mul_span(12, 13) & mul_span(5, 13)) == 2 and len(mul_span(4, 13) & mul_span(10, 13)) == 6
done("x.grp.foundations.coprime-orders.01")

# 2
assert crt_exponents((4, 3)) == (12, [9, 4]) and crt_exponents((8, 9, 5)) == (360, [225, 280, 216])
assert 225 + 280 + 216 == 721 == 2 * 360 + 1
assert [add_order(e, 360) for e in (225, 280, 216)] == [8, 9, 5]
assert mul_order(2, 13) == 12 and pow(2, 9, 13) == 5 and pow(2, 4, 13) == 3 and 5 * 3 % 13 == 2
assert mul_order(5, 13) == 4 and mul_order(3, 13) == 3
assert pow(2, 3, 13) == 8 and mul_order(8, 13) == 4 and 8 * 3 % 13 == 11 == pow(2, 7, 13)
done("x.grp.foundations.coprime-orders.02")

# 3: witnesses
assert add_order(1, 2) == 2 and add_order(0, 2) == 1  # (a): a = b of order 2
done("x.grp.foundations.coprime-orders.03")

# 5: g^n g^m = g only if m + n = 1 mod mn
for m_ in range(1, 30):
    for n_ in range(1, 30):
        if gcd(m_, n_) == 1:
            assert ((m_ + n_ - 1) % (m_ * n_) == 0) == (m_ == 1 or n_ == 1)
assert (3 + 4) % 12 == 7 and add_order(7, 12) == 12
done("x.grp.foundations.coprime-orders.05")

# 8
assert split_lcm(12, 18) == (4, 9)
assert add_order(3, 36) == 12 and add_order(2, 36) == 18
assert (3 * 3 + 2 * 2) % 36 == 13 and add_order(13, 36) == 36
assert add_order(9, 36) == 4 and add_order(4, 36) == 9
assert add_order(3, 36) == 12 and add_order(34, 36) == 18 and add_order((3 + 34) % 36, 36) == 36
assert [mul_order(x, 31) for x in (6, 29)] == [6, 10]
assert 6 * 29 % 31 == 19 and mul_order(19, 31) == 15
assert 6 * 29 * 29 % 31 == 24 and mul_order(24, 31) == 30 and pow(29, 2, 31) == 4 and mul_order(4, 31) == 5
assert add_order(9 * 3 % 36, 36) == 4 and add_order(14 * 2 % 36, 36) == 9  # a^9 b^14
assert add_order((9 * 3 + 14 * 2) % 36, 36) == 36 and add_order(5, 36) == 36
assert pow(6, 2, 31) == 5 and 5 * 29 % 31 == 21 and mul_order(21, 31) == 30 and mul_order(5, 31) == 3
assert pow(6, 3, 31) == 30 and pow(29, 5, 31) == 30 and pow(19, 15, 31) == 1
done("x.grp.foundations.coprime-orders.08")

# 9
def unit_exp(n):
    orders = sorted({mul_order(x, n) for x in units(n)})
    return orders, lcm(*orders)


assert unit_exp(24) == ([1, 2], 2) and len(units(24)) == 8
assert unit_exp(16) == ([1, 2, 4], 4) and len(units(16)) == 8 and mul_order(3, 16) == 4
assert [x * x % 24 for x in units(24)] == [1] * 8 and units(24) == [1, 5, 7, 11, 13, 17, 19, 23]
assert [x * x % 16 for x in units(16)] == [1, 9, 9, 1, 1, 9, 9, 1]
A4_orders = sorted(g.order() for g in A4.generate())
assert A4_orders == [1] + [2] * 3 + [3] * 8
assert perm_group_data(A4)[2] == 6 and perm_group_data(S5)[2] == 60
po = sorted({pair_order(x, y, 6, 10) for x in range(6) for y in range(10)})
assert lcm(*po) == 30 and 30 in po and po == [1, 2, 3, 5, 6, 10, 15, 30]
assert 60 not in perm_group_data(S5)[1] and 6 not in perm_group_data(A4)[1]
done("x.grp.foundations.coprime-orders.09")

# 10
assert add_order(5, 30) == 6 and add_order(3, 30) == 10 and add_order(8, 30) == 15
assert pair_order(1, 0, 6, 10) == 6 and pair_order(0, 1, 6, 10) == 10 and pair_order(1, 1, 6, 10) == 30
seen = set()
for x, y, x2, y2 in product(range(6), range(10), range(6), range(10)):
    if pair_order(x, y, 6, 10) == 6 and pair_order(x2, y2, 6, 10) == 10:
        seen.add(pair_order(x + x2, y + y2, 6, 10))
assert seen == {15, 30}
# in a cyclic group the order is always 15
for n in (30, 60, 90):
    for x in range(n):
        for y in range(n):
            if add_order(x, n) == 6 and add_order(y, n) == 10:
                assert add_order((x + y) % n, n) == 15
done("x.grp.foundations.coprime-orders.10")

# 13
assert [mul_order(x, 13) for x in (5, 3)] == [4, 3] and 5 * 3 % 13 == 2 and mul_order(2, 13) == 12
assert [mul_order(x, 31) for x in (30, 5, 2)] == [2, 3, 5] and 30 * 5 * 2 % 31 == 21 and mul_order(21, 31) == 30
assert [mul_order(x, 41) for x in (3, 10)] == [8, 5] and 3 * 10 % 41 == 30 and mul_order(30, 41) == 40
done("x.grp.foundations.coprime-orders.13")

# 14: orders of pairs, and cyclic iff coprime
for m_ in range(1, 13):
    for n_ in range(1, 13):
        best = 0
        for x in range(m_):
            for y in range(n_):
                k = pair_order(x, y, m_, n_)
                assert k == lcm(add_order(x, m_), add_order(y, n_))
                best = max(best, k)
        assert best == lcm(m_, n_)
        assert (best == m_ * n_) == (gcd(m_, n_) == 1)
instance("x.grp.foundations.coprime-orders.14")

# 15: disjoint cycles
for k in range(2, 6):
    for l in range(2, 6):
        s = Permutation([list(range(k))], size=k + l)
        t = Permutation([list(range(k, k + l))], size=k + l)
        assert s * t == t * s and (s * t).order() == lcm(k, l)
s, t = perm([1, 2, 3, 4], size=6), perm([5, 6], size=6)
assert comp(s, t).order() == 4
instance("x.grp.foundations.coprime-orders.15")

# 16: groups of order pq among Z/pq (cyclic) - the only abelian ones; instance: Z/p x Z/q has an element of order pq
for p, q in [(2, 3), (3, 5), (2, 7), (5, 7)]:
    assert pair_order(1, 1, p, q) == p * q
instance("x.grp.foundations.coprime-orders.16")

# 17: square roots of (2, 0) in K are exactly the (1, l)
R = range(-6, 7)
roots = [f for f in product(R, R) if kmul(f, f) == (2, 0)]
assert roots == [(1, l) for l in R]
assert [f for f in product(R, R) if kmul(f, f) == (0, 2)] == [(0, 1)]
assert kmul((0, -1), (0, -1)) == (0, -2) and kmul((1, 0), kinv((1, 1))) == (0, -1)
for f in product(R, R):
    assert kmul(f, f) == (2 * f[0], (-1) ** (f[0] % 2) * f[1] + f[1])
done("x.grp.foundations.coprime-orders.17")

# 18
assert add_order(3, 6) == 2 and add_order(1, 6) == 6 and add_order(4, 6) == 3
done("x.grp.foundations.coprime-orders.18")

# 19: in D_n (maps x -> s x + c of Z/n), do all pairs of coprime orders commute?
def coprime_pairs_commute_d(n):
    els = dihedral(n)
    return all(dmul(f, g, n) == dmul(g, f, n) for f in els for g in els
               if gcd(dorder(f, n), dorder(g, n)) == 1)


def coprime_pairs_commute(G):
    els = list(G.generate())
    return all(f * g == g * f for f in els for g in els if gcd(f.order(), g.order()) == 1)


for n in range(1, 25):
    is_pow2 = n & (n - 1) == 0
    assert coprime_pairs_commute_d(n) == is_pow2
    assert sorted(dorder(f, n) for f in dihedral(n) if f[0] == -1) == [2] * n
    assert all(dorder((1, c), n) == add_order(c, n) for c in range(n))
    if n >= 3:
        for c in range(n):
            sig = (-1, c)
            assert dmul(sig, sig, n) == (1, 0) and sig != (1, 0)
            for b_ in range(n):
                conj = dmul(dmul(sig, (1, b_), n), sig, n)
                assert conj == (1, (-b_) % n)
                assert (dmul(sig, (1, b_), n) == dmul((1, b_), sig, n)) == ((2 * b_) % n == 0)
t_, c_ = perm([1, 2], [3, 4], size=4), perm([1, 2, 3], size=4)
assert comp(c_, t_) != comp(t_, c_) and comp(c_, t_).array_form[0] == 2 and comp(t_, c_).array_form[0] == 0
assert [coprime_pairs_commute_d(n) for n in range(3, 9)] == [False, True, False, False, False, True]
assert not coprime_pairs_commute(S3) and not coprime_pairs_commute(A4) and not coprime_pairs_commute(S4)
assert all(qmul(p, q) == qmul(q, p) for p in Q8 for q in Q8 if gcd(qorder(p), qorder(q)) == 1)
done("x.grp.foundations.coprime-orders.19")

# 20: L / |ab| involves only primes with equal positive valuation in m and n
def val(p, n):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


for (m0, n0) in [(4, 6), (6, 10), (12, 18), (6, 6), (4, 4), (12, 12), (8, 12), (9, 6), (30, 12)]:
    seen = set()
    for x, y, x2, y2 in product(range(m0), range(n0), range(m0), range(n0)):
        if pair_order(x, y, m0, n0) == m0 and pair_order(x2, y2, m0, n0) == n0:
            k = pair_order(x + x2, y + y2, m0, n0)
            L = lcm(m0, n0)
            assert L % k == 0
            for p in factorint(L // k):
                assert val(p, m0) == val(p, n0) > 0
            seen.add(k)
    if all(val(p, m0) != val(p, n0) for p in factorint(gcd(m0, n0))):
        assert seen == {lcm(m0, n0)}
for n in range(1, 61):
    for x in range(n):
        for y in range(n):
            m_, n_ = add_order(x, n), add_order(y, n)
            k = add_order((x + y) % n, n)
            for p in factorint(lcm(m_, n_) // k):
                assert val(p, m_) == val(p, n_) > 0
# (d): m = n = 2
assert pair_order(1, 0, 2, 2) == 2 == pair_order(0, 1, 2, 2) and pair_order(1, 1, 2, 2) == 2
assert add_order(1, 2) == 2 and add_order(0, 2) == 1
instance("x.grp.foundations.coprime-orders.20")

print("all checks passed")
