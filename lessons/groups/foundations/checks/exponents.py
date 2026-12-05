"""Checks of the concrete claims in 05-exponents.md.

Run from anywhere: python3 lessons/groups/foundations/checks/exponents.py
Plain Python; no imports from the other scripts in this directory. Permutations are written in the
lesson in cycle notation on 1, 2, ..., n and compose right to left: (st)(i) = s(t(i)).
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Finite groups as (elements, multiplication, identity)

class Group:
    def __init__(self, name, elements, mul, e):
        self.name, self.elements, self.mul, self.e = name, list(elements), mul, e

    def inv(self, g):
        return next(h for h in self.elements if self.mul(g, h) == self.e)

    def pow(self, g, k):
        if k < 0:
            g, k = self.inv(g), -k
        out = self.e
        for _ in range(k):
            out = self.mul(out, g)
        return out

    def order(self, g):
        x, k = g, 1
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def commute(self, a, b):
        return self.mul(a, b) == self.mul(b, a)

    def abelian(self):
        return all(self.commute(a, b) for a in self.elements for b in self.elements)

    def law(self, a, b, n):
        """(ab)^n = a^n b^n for the pair a, b."""
        return self.pow(self.mul(a, b), n) == self.mul(self.pow(a, n), self.pow(b, n))

    def law_for_all(self, n):
        return all(self.law(a, b, n) for a in self.elements for b in self.elements)

    def centre(self):
        return [z for z in self.elements if all(self.commute(z, g) for g in self.elements)]


def compose(s, t):
    """s after t, on tuples of images of 0..n-1."""
    return tuple(s[t[i]] for i in range(len(t)))


def cyc(text, n):
    """A permutation of 0..n-1 from cycle notation on 1..n, e.g. '(1 2)(3 4)'; '' is the identity."""
    img = list(range(n))
    for part in text.replace(")", "").split("("):
        pts = [int(x) - 1 for x in part.split()]
        for i, p in enumerate(pts):
            img[p] = pts[(i + 1) % len(pts)]
    return tuple(img)


def sym(n):
    return Group(f"S_{n}", permutations(range(n)), compose, tuple(range(n)))


def is_even(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0


def generated(name, gens):
    e = tuple(range(len(gens[0])))
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = compose(x, g)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return Group(name, sorted(seen), compose, e)


def units(n):
    return Group(f"U({n})", [a for a in range(1, n) if gcd(a, n) == 1], lambda a, b: a * b % n, 1)


QTAB = {('1', '1'): (1, '1'), ('1', 'i'): (1, 'i'), ('1', 'j'): (1, 'j'), ('1', 'k'): (1, 'k'),
        ('i', '1'): (1, 'i'), ('i', 'i'): (-1, '1'), ('i', 'j'): (1, 'k'), ('i', 'k'): (-1, 'j'),
        ('j', '1'): (1, 'j'), ('j', 'i'): (-1, 'k'), ('j', 'j'): (-1, '1'), ('j', 'k'): (1, 'i'),
        ('k', '1'): (1, 'k'), ('k', 'i'): (1, 'j'), ('k', 'j'): (-1, 'i'), ('k', 'k'): (-1, '1')}


def qmul(x, y):
    s, u = QTAB[(x[1], y[1])]
    return (x[0] * y[0] * s, u)


Q8 = Group("Q_8", [(s, u) for s in (1, -1) for u in "1ijk"], qmul, (1, '1'))


def direct(G, H):
    return Group(f"{G.name} x {H.name}", list(product(G.elements, H.elements)),
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e))


def cyclic(n):
    return Group(f"C_{n}", range(n), lambda a, b: (a + b) % n, 0)


def affine(m, mult):
    """The maps x -> u x + t of Z/m with u a power of mult; an element is the pair (u, t)."""
    us, u = [], 1
    while u not in us:
        us.append(u)
        u = u * mult % m
    # (u, t) after (v, s): x -> u (v x + s) + t
    return Group(f"affine maps mod {m}", [(u, t) for u in us for t in range(m)],
                 lambda f, g: (f[0] * g[0] % m, (f[0] * g[1] + f[1]) % m), (1, 0))


def matmul_mod(X, Y, p):
    n = len(X)
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))


def heisenberg(p):
    els = [((1, x, z), (0, 1, y), (0, 0, 1)) for x in range(p) for y in range(p) for z in range(p)]
    return Group(f"H(F_{p})", els, lambda X, Y: matmul_mod(X, Y, p), ((1, 0, 0), (0, 1, 0), (0, 0, 1)))


S3, S4 = sym(3), sym(4)
e3, e4 = S3.e, S4.e
A4 = Group("A_4", [p for p in S4.elements if is_even(p)], compose, e4)
D4 = generated("D_4", [cyc("(1 2 3 4)", 4), cyc("(2 4)", 4)])
D5 = generated("D_5", [cyc("(1 2 3 4 5)", 5), cyc("(2 5)(3 4)", 5)])
H3 = heisenberg(3)
assert len(D4.elements) == 8 and len(D5.elements) == 10 and len(A4.elements) == 12 and len(H3.elements) == 27


# ---------------------------------------------------------------------------
# Two cases first

a, b = cyc("(1 2)", 3), cyc("(1 3)", 3)
assert compose(a, b) == cyc("(1 3 2)", 3)
assert S3.pow(compose(a, b), 2) == cyc("(1 2 3)", 3) == compose(b, a)
assert S3.pow(a, 2) == S3.pow(b, 2) == e3
assert compose(a, b) != compose(b, a)
U8 = units(8)
assert U8.elements == [1, 3, 5, 7]
assert 3 * 5 % 8 == 7 and 7 * 7 % 8 == 1 and 3 * 3 % 8 == 1 and 5 * 5 % 8 == 1
assert all(x * x % 8 == 1 for x in U8.elements) and U8.abelian()
done("grp.foundations.pair-transpositions-and-units-mod-8")


# ---------------------------------------------------------------------------
# Examples

# multiples of 5 in Z/12
assert [k * 5 % 12 for k in range(12)] == [0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7]
assert (-1 * 5) % 12 == 7 and (-3 * 5) % 12 == 9 and 3 * 7 % 12 == 9 and (7 * 5) % 12 == 11
assert (4 * 5 + (-4) * 5) % 12 == 0 and (12 * 5) % 12 == 0
assert all((3 * (x + y)) % 12 == (3 * x + 3 * y) % 12 for x in range(12) for y in range(12))
done("grp.foundations.eg-multiples-in-z12")

# the relation a b a^-1 = b^2 with a^5 = e, in the affine maps of Z/31 with multipliers powers of 2
G31 = affine(31, 2)
assert len(G31.elements) == 5 * 31
a31, b31 = (2, 0), (1, 1)
assert G31.mul(G31.mul(a31, b31), G31.inv(a31)) == G31.pow(b31, 2)
assert G31.pow(a31, 5) == G31.e and G31.order(a31) == 5
assert G31.order(b31) == 31 and 2 ** 5 == 32
for j in range(6):  # a^j b a^-j = b^(2^j)
    assert G31.mul(G31.mul(G31.pow(a31, j), b31), G31.pow(a31, -j)) == G31.pow(b31, 2 ** j)
done("grp.foundations.eg-relation-forces-b-to-the-31")

# which exponent laws hold in S_3
law_S3 = [n for n in range(-18, 19) if S3.law_for_all(n)]
assert law_S3 == [n for n in range(-18, 19) if n % 6 in (0, 1)]
assert all(S3.order(x) in (1, 2, 3) for x in S3.elements)
t, u = cyc("(1 2)", 3), cyc("(1 3)", 3)
c = cyc("(1 2 3)", 3)
assert not S3.law(t, u, 2) and not S3.law(t, u, 3) and not S3.law(t, u, 4) and not S3.law(t, u, 5)
assert S3.pow(compose(t, u), 3) == e3 and compose(S3.pow(t, 3), S3.pow(u, 3)) == compose(t, u)
assert S3.pow(compose(t, u), 4) == compose(t, u) and compose(S3.pow(t, 4), S3.pow(u, 4)) == e3
for n in range(-18, 19):  # x^n depends only on n mod 6
    assert all(S3.pow(x, n) == S3.pow(x, n % 6) for x in S3.elements)
assert S3.law(t, u, 6) and S3.law(t, u, 7) and not S3.commute(t, u)
tu = compose(t, u)
assert tu == cyc("(1 3 2)", 3)
assert S3.pow(tu, 2) == cyc("(1 2 3)", 3) and S3.pow(tu, 5) == cyc("(1 2 3)", 3) and S3.pow(tu, 4) == tu
assert compose(S3.pow(t, 5), S3.pow(u, 5)) == tu and compose(S3.pow(t, 2), S3.pow(u, 2)) == e3
done("grp.foundations.eg-power-laws-in-s3")


# ---------------------------------------------------------------------------
# False statements

# commuting is not transitive
a, b, c = cyc("(1 2)", 3), e3, cyc("(1 3)", 3)
assert S3.commute(a, b) and S3.commute(b, c) and not S3.commute(a, c)
a, b, c = cyc("(1 2)", 4), cyc("(1 2)(3 4)", 4), cyc("(1 3)(2 4)", 4)
assert S4.commute(a, b) and S4.commute(b, c) and not S4.commute(a, c)
assert compose(b, c) == compose(c, b) == cyc("(1 4)(2 3)", 4)
assert compose(a, c) == cyc("(1 3 2 4)", 4) and compose(c, a) == cyc("(1 4 2 3)", 4)
assert compose(compose(c, a), S4.inv(c)) == cyc("(3 4)", 4)
assert S4.centre() == [e4] and b not in S4.centre()
done("grp.foundations.false-commuting-is-transitive")

# a power commuting with b does not make a commute with b
# the cheapest witness: m = 0 in S_3 with a = (1 2), b = (1 3)
a0, b0 = cyc("(1 2)", 3), cyc("(1 3)", 3)
assert S3.pow(a0, 0) == e3 and S3.commute(S3.pow(a0, 0), b0) and not S3.commute(a0, b0)
# the witness with m = 2: D_4 with r = (1 2 3 4), s = (2 4)
r, s = cyc("(1 2 3 4)", 4), cyc("(2 4)", 4)
assert S4.pow(r, 2) == cyc("(1 3)(2 4)", 4)
assert D4.commute(S4.pow(r, 2), s) and not D4.commute(r, s)
assert compose(r, s) == cyc("(1 2)(3 4)", 4) and compose(s, r) == cyc("(1 4)(2 3)", 4)
assert sorted(D4.centre()) == sorted([e4, S4.pow(r, 2)])
done("grp.foundations.false-commuting-powers-give-commuting")

# two involutions need not commute
t, u = cyc("(1 2)", 3), cyc("(1 3)", 3)
assert S3.order(t) == S3.order(u) == 2 and not S3.commute(t, u) and S3.order(compose(t, u)) == 3
done("grp.foundations.false-involutions-commute")

# one exponent law for all pairs does not force commutativity
assert S3.law_for_all(6) and not S3.abelian()
assert D4.law_for_all(4) and not D4.abelian()
done("grp.foundations.false-one-exponent-law-forces-abelian")

# two consecutive exponents do not suffice
assert S3.law_for_all(0) and S3.law_for_all(1)
assert S3.law_for_all(6) and S3.law_for_all(7)
assert H3.law_for_all(3) and H3.law_for_all(4) and not H3.abelian()
done("grp.foundations.false-two-consecutive-powers")

# the cube law does not force commutativity: the Heisenberg group over F_3
I3 = H3.e
assert all(H3.pow(X, 3) == I3 for X in H3.elements)
assert H3.law_for_all(3) and not H3.abelian()
X = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
Y = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
assert H3.mul(X, Y) == ((1, 1, 1), (0, 1, 1), (0, 0, 1)) and H3.mul(Y, X) == ((1, 1, 0), (0, 1, 1), (0, 0, 1))
assert len(H3.centre()) == 3
assert all(H3.mul(P_, Q_) in H3.elements for P_ in H3.elements for Q_ in H3.elements)
assert all(H3.mul(P_, H3.pow(P_, 2)) == I3 for P_ in H3.elements)
assert all(H3.order(Z) == 3 for Z in H3.elements if Z != I3)
done("grp.foundations.false-cube-law-abelian")

# the cube law for one pair does not make the pair commute: A_4
a, b = cyc("(2 3 4)", 4), cyc("(1 2 4)", 4)
assert compose(a, b) == cyc("(1 3 4)", 4) and compose(b, a) == cyc("(1 2 3)", 4)
assert not A4.commute(a, b) and A4.law(a, b, 3)
assert A4.pow(compose(a, b), 3) == e4 and A4.pow(a, 3) == A4.pow(b, 3) == e4
assert not A4.law_for_all(3)
# the witness with no element of order 3: the maps x -> u x + t of Z/5, a group of order 20
F20 = affine(5, 2)
assert len(F20.elements) == 20
assert sorted({F20.order(g) for g in F20.elements}) == [1, 2, 4, 5]
a, b = (1, 1), (3, 0)  # a(x) = x + 1, b(x) = 3x
assert F20.mul(a, b) == (3, 1) and F20.mul(b, a) == (3, 3) and not F20.commute(a, b)
assert F20.pow(F20.mul(a, b), 3) == (2, 3) == F20.mul(F20.pow(a, 3), F20.pow(b, 3))
assert F20.law(a, b, 3) and not F20.law_for_all(3)
# where the argument fails: (ba)^3 = 2x + 4, b^3 a^3 = 2x + 1, so the law fails for the pair b, a,
# and a^3 b^3 = 2x + 3, so a^3 and b^3 do not commute; cubing is still a bijection
assert F20.pow(F20.mul(b, a), 3) == (2, 4) and F20.mul(F20.pow(b, 3), F20.pow(a, 3)) == (2, 1)
assert not F20.law(b, a, 3) and not F20.commute(F20.pow(a, 3), F20.pow(b, 3))
assert len({F20.pow(g, 3) for g in F20.elements}) == 20
# the weaker statement, without the condition on order 3, is already refuted by X, Y in H3
assert H3.law(X, Y, 3) and not H3.commute(X, Y)
done("grp.foundations.false-cube-law-for-one-pair")


# ---------------------------------------------------------------------------
# Exercises

# 01
c = cyc("(1 2 3 4 5)", 5)
S5id = tuple(range(5))
def p5(g, k):
    if k < 0:
        g = tuple(sorted(range(5), key=lambda i: g[i]))
        k = -k
    out = S5id
    for _ in range(k):
        out = compose(out, g)
    return out
assert p5(c, -1) == cyc("(1 5 4 3 2)", 5) and p5(c, -2) == cyc("(1 4 2 5 3)", 5)
assert p5(c, 23) == p5(c, 3) == cyc("(1 4 2 5 3)", 5)
assert p5(c, -2) == p5(c, 3)
U7 = units(7)
assert U7.inv(3) == 5 and U7.pow(3, -2) == 4 and U7.pow(3, -4) == 2 and U7.pow(3, 6) == 1
assert U7.pow(3, 100) == U7.pow(3, 4) == 4
assert (-7 * 5) % 12 == 1 and (-7 * 5) % 12 == (5 * 5) % 12
# rotation by 60 degrees: R^k is rotation by 60k degrees; R^-2 = R^4 and R^20 = R^2
assert (-2) % 6 == 4 and 20 % 6 == 2 and (-7) % 6 == 5
done("x.grp.foundations.exponents.01")

# 02: in additive notation, b + a - b = 2a forces a = 0
Z12 = cyclic(12)
assert [x for x in Z12.elements if (x + x) % 12 == x] == [0]
done("x.grp.foundations.exponents.02")

# 04
C2 = cyclic(2)
assert C2.pow(0, 2) == C2.pow(1, 2) == 0
t, u = cyc("(1 2)", 3), cyc("(1 3)", 3)
assert compose(S3.pow(t, 2), S3.pow(u, 2)) == compose(S3.pow(u, 2), S3.pow(t, 2)) and not S3.commute(t, u)
for G in (S3, D4, Q8, A4):
    for x, y in product(G.elements, repeat=2):
        if G.pow(x, 2) == G.pow(y, 2) and G.pow(x, 3) == G.pow(y, 3):
            assert x == y
done("x.grp.foundations.exponents.04")

# 06: B = P D P^-1 and its powers
def mm(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def minv(X):
    (p, q), (r_, s_) = X
    d = Fraction(p * s_ - q * r_)
    return ((s_ / d, -q / d), (-r_ / d, p / d))
def mpow(X, k):
    if k < 0:
        X, k = minv(X), -k
    out = ((1, 0), (0, 1))
    for _ in range(k):
        out = mm(out, X)
    return out
P = ((1, 1), (1, 2))
Bm = ((0, 1), (-2, 3))
assert minv(P) == ((2, -1), (-1, 1))
for n in range(-6, 12):
    Dn = ((1, 0), (0, Fraction(2) ** n))
    assert mpow(Bm, n) == mm(mm(P, Dn), minv(P))
    assert mpow(Bm, n) == ((2 - Fraction(2) ** n, Fraction(2) ** n - 1), (2 - Fraction(2) ** (n + 1), Fraction(2) ** (n + 1) - 1))
assert mpow(Bm, 10) == ((-1022, 1023), (-2046, 2047))
assert mpow(Bm, -1) == ((Fraction(3, 2), Fraction(-1, 2)), (1, 0))
done("x.grp.foundations.exponents.06")

# 07: a b a^-1 = b^3 and a^4 = e give b^80 = e; affine maps of Z/80 with multipliers powers of 3
G80 = affine(80, 3)
a80, b80 = (3, 0), (1, 1)
assert len(G80.elements) == 4 * 80 and 3 ** 4 == 81
assert G80.mul(G80.mul(a80, b80), G80.inv(a80)) == G80.pow(b80, 3)
assert G80.order(a80) == 4 and G80.order(b80) == 80
done("x.grp.foundations.exponents.07")

# 08: the flawed proof fails in S_3 at n = 1: (ab)^2 != a^2 b^2 while the case n = 1 holds
t, u = cyc("(1 2)", 3), cyc("(1 3)", 3)
assert S3.law(t, u, 1) and not S3.law(t, u, 2)
assert compose(u, t) != compose(t, u)  # b^1 a != a b^1
done("x.grp.foundations.exponents.08")

# 10
assert all(G.commute(x, y) for G in (S3, S4, D4) for x in G.elements for y in G.elements
           if G.pow(x, 2) == G.pow(y, 2) == G.pow(G.mul(x, y), 2) == G.e)
gens_S3 = [cyc("(1 2)", 3), cyc("(1 3)", 3)]
assert len(generated("S_3", gens_S3).elements) == 6
assert compose(cyc("(1 3)", 3), cyc("(1 2)", 3)) == cyc("(1 2 3)", 3)
assert compose(cyc("(1 2)", 3), cyc("(1 3)", 3)) == cyc("(1 3 2)", 3)
assert not S3.abelian()
done("x.grp.foundations.exponents.10")

# 14: the group of maps x -> 2^i x + t of Z/7; a(x) = x + 1, b(x) = 2x
G21 = affine(7, 2)
a7, b7 = (1, 1), (2, 0)
assert len(G21.elements) == 21
assert G21.mul(G21.mul(b7, a7), G21.inv(b7)) == G21.pow(a7, 2)
assert G21.order(a7) == 7 and G21.order(b7) == 3
ab = G21.mul(a7, b7)
assert G21.pow(ab, 2) == G21.mul(G21.pow(a7, 3), G21.pow(b7, 2))
assert G21.pow(ab, 3) == G21.e and G21.order(ab) == 3
for n in range(0, 10):  # (ab)^n = a^(1 + 2 + ... + 2^(n-1)) b^n
    assert G21.pow(ab, n) == G21.mul(G21.pow(a7, 2 ** n - 1), G21.pow(b7, n))
assert G21.pow(G21.mul(a7, G21.pow(b7, 2)), 3) == G21.e  # (a b^2)^3: exponents 1 + 4 + 16 = 21
done("x.grp.foundations.exponents.14")

# 15: 4-cycles in S_4 whose squares commute but which do not
a, b = cyc("(1 2 3 4)", 4), cyc("(1 2 4 3)", 4)
assert S4.pow(a, 2) == cyc("(1 3)(2 4)", 4) and S4.pow(b, 2) == cyc("(1 4)(2 3)", 4)
assert S4.commute(S4.pow(a, 2), S4.pow(b, 2)) and not S4.commute(a, b)
assert compose(S4.pow(a, 2), S4.pow(b, 2)) == compose(S4.pow(b, 2), S4.pow(a, 2)) == cyc("(1 2)(3 4)", 4)
fourcycles = [p for p in S4.elements if S4.order(p) == 4]
V = [e4, cyc("(1 2)(3 4)", 4), cyc("(1 3)(2 4)", 4), cyc("(1 4)(2 3)", 4)]
assert len(fourcycles) == 6 and all(S4.pow(p, 2) in V for p in fourcycles)
assert all(S4.commute(x, y) for x in V for y in V)
assert compose(a, b) == cyc("(1 3 2)", 4) and compose(b, a) == cyc("(1 4 2)", 4)
done("x.grp.foundations.exponents.15")

# 16: the exponent laws of small groups
law = lambda G, lo=-12, hi=13: [n for n in range(lo, hi) if G.law_for_all(n)]
assert law(S3) == [n for n in range(-12, 13) if n % 6 in (0, 1)]
assert law(D4) == [n for n in range(-12, 13) if n % 4 in (0, 1)]
assert law(Q8) == [n for n in range(-12, 13) if n % 4 in (0, 1)]
Q8C3 = direct(Q8, cyclic(3))
assert Q8C3.law_for_all(4) and Q8C3.law_for_all(9) and not Q8C3.abelian()
assert law(Q8C3) == [n for n in range(-12, 13) if n % 4 in (0, 1)]
H3C2 = direct(H3, cyclic(2))
assert H3C2.law_for_all(3) and not H3C2.abelian()
assert all(H3C2.pow(x, 6) == H3C2.e for x in H3C2.elements) and any(H3C2.order(x) == 6 for x in H3C2.elements)
assert not any(all(H3C2.pow(x, k) == H3C2.e for x in H3C2.elements) for k in range(1, 6))
assert all(Q8C3.pow(x, 12) == Q8C3.e for x in Q8C3.elements) and any(Q8C3.order(x) == 12 for x in Q8C3.elements)
for G in (S3, D4, Q8):
    ns = set(law(G, -30, 31))
    assert all((1 - n) in ns for n in ns if -30 <= 1 - n <= 30)
    assert all(m * n in ns for m in ns for n in ns if -30 <= m * n <= 30)
    assert not any({n, n + 1, n + 2} <= ns for n in range(-30, 29))
done("x.grp.foundations.exponents.16")

# 18: non-commuting pairs with (ab)^3 = a^3 b^3: none in S_3, D_4, Q_8, D_5; one in A_4
for G in (S3, D4, Q8, D5):
    assert not any(G.law(x, y, 3) for x in G.elements for y in G.elements if not G.commute(x, y))
a, b = cyc("(2 3 4)", 4), cyc("(1 2 4)", 4)
assert A4.law(a, b, 3) and not A4.commute(a, b)
done("x.grp.foundations.exponents.18")

# 19: g a = c g with g singular; g a^n = c^n g (instances)
g19, a19, c19 = ((1, 0), (0, 0)), ((2, 0), (5, 3)), ((2, 0), (0, 7))
assert mm(g19, a19) == mm(c19, g19) == ((2, 0), (0, 0))
for n in range(0, 10):
    assert mm(g19, mpow(a19, n)) == mm(mpow(c19, n), g19) == ((2 ** n, 0), (0, 0))
    assert mpow(a19, n)[0] == (2 ** n, 0)
done("x.grp.foundations.exponents.19")

# 20: if (ab)^n = a^n b^n for all pairs then a^(n-1) commutes with b^n: instances
for G, n in ((S3, 6), (S3, 7), (D4, 4), (D4, 5), (H3, 3), (Q8C3, 4)):
    assert G.law_for_all(n)
    assert all(G.commute(G.pow(x, n - 1), G.pow(y, n)) for x in G.elements for y in G.elements)
assert any(not H3.commute(H3.pow(x, 2), y) for x in H3.elements for y in H3.elements)
X2 = H3.pow(X, 2)
assert X2 == ((1, 2, 0), (0, 1, 0), (0, 0, 1))
assert H3.mul(X2, Y) == ((1, 2, 2), (0, 1, 1), (0, 0, 1)) and H3.mul(Y, X2) == ((1, 2, 0), (0, 1, 1), (0, 0, 1))
done("x.grp.foundations.exponents.20")

print("all checks passed")
