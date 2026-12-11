"""Checks of the concrete claims in 15-mixed-sheet.md.

Run from anywhere: python3 lessons/groups/foundations/checks/mixed_sheet.py
Plain Python; sympy is used only for isprime, primerange, totient and primitive_root.
General statements are tested on finite ranges or on a list of small groups only; those
tests are instances and do not earn the mark `script` in the lesson. They are reported
with "(instances only)".

Conventions: permutations are tuples p with p[i] the image of i, composed right to left;
a finite group is a Group(elements, mul, e).
"""
from itertools import permutations, product
from math import gcd, factorial

from sympy import isprime, primerange, primitive_root, totient


def done(unit):
    print("ok", unit)


def instance(unit):
    print("ok (instances only)", unit)


def phi(n):
    return int(totient(n))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def lcm(a, b):
    return a * b // gcd(a, b)


class Group:
    def __init__(self, name, elements, mul, e, check=True):
        self.name, self.elements, self.mul, self.e = name, list(elements), mul, e
        self.n = len(self.elements)
        s = set(self.elements)
        assert len(s) == self.n and e in s
        if check:
            for a in self.elements:
                assert mul(a, e) == a == mul(e, a)
                assert any(mul(a, b) == e == mul(b, a) for b in self.elements)
                for b in self.elements:
                    assert mul(a, b) in s
            if self.n <= 30:
                for a in self.elements:
                    for b in self.elements:
                        for c in self.elements:
                            assert mul(mul(a, b), c) == mul(a, mul(b, c))

    def power(self, a, k):
        r = self.e
        for _ in range(k):
            r = self.mul(r, a)
        return r

    def inv(self, a):
        return next(b for b in self.elements if self.mul(a, b) == self.e)

    def order(self, a):
        k, x = 1, a
        while x != self.e:
            x, k = self.mul(x, a), k + 1
        return k

    def orders(self):
        out = {}
        for a in self.elements:
            out[self.order(a)] = out.get(self.order(a), 0) + 1
        return dict(sorted(out.items()))

    def abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elements for b in self.elements)

    def cyclic(self):
        return self.n in self.orders()

    def exponent(self):
        m = 1
        for d in self.orders():
            m = lcm(m, d)
        return m

    def generated(self, gens):
        s = {self.e}
        frontier = [self.e]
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

    def subgroups(self):
        subs = {self.generated([a]) for a in self.elements}
        changed = True
        while changed:
            changed = False
            for h in list(subs):
                for a in self.elements:
                    if a not in h:
                        k = self.generated(list(h) + [a])
                        if k not in subs:
                            subs.add(k)
                            changed = True
        return subs

    def cyclic_subgroups(self):
        return {self.generated([a]) for a in self.elements}

    def product_all(self, order=None):
        r = self.e
        for a in (order or self.elements):
            r = self.mul(r, a)
        return r


def Z(n):
    return Group("Z/%d" % n, range(n), lambda a, b: (a + b) % n, 0)


def U(n):
    return Group("U(%d)" % n, [a for a in range(1, n + 1) if gcd(a, n) == 1] if n > 1 else [0],
                 (lambda a, b: (a * b) % n), 1 % n)


def Prod(G, H):
    return Group(G.name + "x" + H.name, [(a, b) for a in G.elements for b in H.elements],
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e), check=False)


def Sym(n):
    return Group("S%d" % n, list(permutations(range(n))),
                 lambda p, q: tuple(p[q[i]] for i in range(n)), tuple(range(n)), check=(n <= 4))


def Dih(n):
    # maps x -> s*x + c of Z/n, s = 1 or -1, composed right to left; order 2n
    return Group("D%d" % n, [(s, c) for s in (1, -1) for c in range(n)],
                 lambda f, g: (f[0] * g[0], (f[0] * g[1] + f[1]) % n), (1, 0))


def Aff(q, mults):
    # maps x -> a*x + c of Z/q with a in the set mults (a subgroup of the units)
    return Group("Aff", [(a, c) for a in mults for c in range(q)],
                 lambda f, g: ((f[0] * g[0]) % q, (f[0] * g[1] + f[1]) % q), (1, 0))


def Q8():
    # quaternions +-1, +-i, +-j, +-k as (sign, index), index 0..3 for 1, i, j, k
    table = {(0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
             (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
             (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
             (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0)}

    def mul(x, y):
        s, k = table[(x[1], y[1])]
        return (x[0] * y[0] * s, k)
    return Group("Q8", [(s, k) for s in (1, -1) for k in range(4)], mul, (1, 0))


def Heis(p):
    # upper unitriangular 3x3 matrices over F_p as (x, y, z): entries (1,2), (2,3), (1,3)
    return Group("Heis%d" % p, list(product(range(p), repeat=3)),
                 lambda a, b: ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2] + a[0] * b[1]) % p),
                 (0, 0, 0), check=True)


S3, S4, D4, Q = Sym(3), Sym(4), Dih(4), Q8()
H3 = Heis(3)


def unique_involution_or_none(G):
    inv = [a for a in G.elements if G.order(a) == 2]
    return inv


# ---------------------------------------------------------------------------
# Theorems (instances only)

abelian_groups = [Z(n) for n in range(1, 41)] + [U(n) for n in range(1, 201)] \
    + [Prod(Z(a), Z(b)) for a in range(2, 9) for b in range(2, 9)] \
    + [Prod(Prod(Z(2), Z(2)), Z(c)) for c in (2, 3, 4, 6)]
for G in abelian_groups:
    invs = unique_involution_or_none(G)
    P = G.product_all()
    assert P == (invs[0] if len(invs) == 1 else G.e), G.name
    # Proof A: T, the pairing by translation
    T = [a for a in G.elements if G.mul(a, a) == G.e]
    assert G.generated(T) == frozenset(T)
    if len(T) > 2:
        assert len(T) % 4 == 0
        for a in T:
            if a != G.e:
                assert all(G.mul(a, x) != x and G.mul(a, G.mul(a, x)) == x for x in T)
instance("grp.foundations.product-of-all-elements")
instance("grp.foundations.product-of-all-elements.proof-pair-with-inverse-then-pair-by-translation")


def doubling_basis(G):
    """the construction of the proof of exponent-two-order: returns the generators chosen"""
    H, basis = [G.e], []
    while len(H) < G.n:
        a = next(x for x in G.elements if x not in H)
        new = [G.mul(a, h) for h in H]
        assert not set(new) & set(H)
        H = H + new
        assert G.generated(H) == frozenset(H)
        basis.append(a)
    return basis


def subset_products(G, basis):
    out = []
    for bits in product((0, 1), repeat=len(basis)):
        r = G.e
        for b, a in zip(bits, basis):
            if b:
                r = G.mul(r, a)
        out.append(r)
    return out


exp2 = [U(8), U(12), U(24), Z(2), Z(1), Prod(Z(2), Z(2)), Prod(Prod(Z(2), Z(2)), Prod(Z(2), Z(2))),
        Prod(U(24), U(8))]
for G in exp2:
    assert all(G.mul(a, a) == G.e for a in G.elements)
    basis = doubling_basis(G)
    sp = subset_products(G, basis)
    assert len(sp) == 2 ** len(basis) == G.n and len(set(sp)) == G.n
    # Proof B of the product theorem: each generator occurs in 2^(k-1) subsets
    k = len(basis)
    P = G.product_all()
    if k >= 2:
        assert P == G.e
    elif k == 1:
        assert P == basis[0]
instance("grp.foundations.exponent-two-order")
instance("grp.foundations.exponent-two-order.proof-each-new-generator-doubles")
instance("grp.foundations.product-of-all-elements.proof-count-the-subsets-containing-a-generator")

for p in primerange(2, 500):
    assert factorial(p - 1) % p == p - 1
    assert [x for x in range(1, p) if (x * x) % p == 1] == sorted({1, p - 1})
    if p > 2:
        g = primitive_root(p)
        assert pow(g, (p - 1) // 2, p) == p - 1
        assert sum(range(p - 1)) == (p - 1) * (p - 2) // 2 and (p - 2) % 2 == 1
        assert pow(g, sum(range(p - 1)), p) == p - 1
instance("grp.foundations.wilson-theorem")
instance("grp.foundations.wilson-theorem.proof-pair-residues-with-inverses")
instance("grp.foundations.wilson-theorem.proof-powers-of-a-generator")

# ---------------------------------------------------------------------------
# Examples

assert sum(range(6)) == 15 and 15 % 6 == 3 and [a for a in range(6) if Z(6).order(a) == 2] == [3]
V = Prod(Z(2), Z(2))
assert V.product_all() == V.e and V.orders() == {1: 1, 2: 3}
assert 1 * 3 * 5 * 7 == 105 and 105 % 8 == 1 and U(8).orders() == {1: 1, 2: 3}
assert factorial(6) == 720 and 720 % 7 == 6 and [a for a in U(7).elements if U(7).order(a) == 2] == [6]
assert (1 * 6) % 7 == 6 and (2 * 4) % 7 == 1 and (3 * 5) % 7 == 1
done("grp.foundations.eg-products-of-all-elements")

G = U(24)
assert G.elements == [1, 5, 7, 11, 13, 17, 19, 23] and all((a * a) % 24 == 1 for a in G.elements)
assert sorted(G.generated([5])) == [1, 5] and sorted(G.generated([5, 7])) == [1, 5, 7, 11]
assert (5 * 7) % 24 == 11 and 7 not in G.generated([5]) and 13 not in G.generated([5, 7])
assert [(13 * h) % 24 for h in (1, 5, 7, 11)] == [13, 17, 19, 23]
assert sorted(subset_products(G, [5, 7, 13])) == G.elements
assert (5 * 7 * 13) % 24 == 23 and G.product_all() == 1
assert pow(5 * 7 * 13, 4, 24) == 1
done("grp.foundations.eg-exponent-two-group-of-order-eight")

t12, t13, t23, c, c2, e3 = (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1), (0, 1, 2)
m = S3.mul
assert S3.order(t12) == S3.order(t13) == S3.order(t23) == 2 and S3.order(c) == 3 and m(c, c) == c2
# (1 2)(1 3) = (1 3 2), composing right to left
assert m(t12, t13) == c2 and m(t13, t12) == c
assert S3.product_all([e3, c, c2, t12, t13, t23]) == m(t12, m(t13, t23))
assert S3.product_all([e3, c, c2, t12, t13, t23]) == t13
assert S3.product_all([e3, c, c2, t13, t12, t23]) == m(t13, m(t12, t23)) == t12
counts = {}
for order in permutations(S3.elements):
    r = S3.product_all(order)
    counts[r] = counts.get(r, 0) + 1
assert counts == {t12: 240, t13: 240, t23: 240}
done("grp.foundations.eg-product-in-s3-depends-on-the-order")

# ---------------------------------------------------------------------------
# False statements

assert factorial(3) % 4 == 2
assert factorial(5) % 6 == 0 and factorial(7) % 8 == 0 and factorial(8) % 9 == 0
for n in range(2, 400):
    f = factorial(n - 1) % n
    if isprime(n):
        assert f == n - 1
    elif n == 4:
        assert f == 2
    else:
        assert f == 0
done("grp.foundations.false-wilson-for-composite")

assert H3.n == 27 and not H3.abelian() and H3.orders() == {1: 1, 3: 26}
X, Y = (1, 0, 0), (0, 1, 0)
assert H3.mul(X, Y) == (1, 1, 1) and H3.mul(Y, X) == (1, 1, 0)
done("grp.foundations.false-exponent-three-abelian")

assert D4.n == Q.n == 8 and not D4.abelian() and not Q.abelian()
assert D4.orders() == {1: 1, 2: 5, 4: 2} and Q.orders() == {1: 1, 2: 1, 4: 6}
assert D4.exponent() == Q.exponent() == 4
assert S3.exponent() == 6 and gcd(4, 6) == 2
assert all(isprime(n) for n in (2, 3, 5, 7)) and [gcd(4, n) for n in (5, 6, 7)] == [1, 2, 1]
done("grp.foundations.false-exponent-four-abelian")

# ---------------------------------------------------------------------------
# Exercise 1: the table

LABEL = {7: "p", 4: "q", 1: "r", 13: "s", 11: "t", 2: "u", 14: "v", 8: "w"}
BACK = {v: k for k, v in LABEL.items()}
NAMES = "pqrstuvw"
U15 = U(15)
# the table as printed in the lesson: row x, column y holds x y
PRINTED = {
    "p": "q s p r u v w t",
    "q": "s r q p v w t u",
    "r": "p q r s t u v w",
    "s": "r p s q w t u v",
    "t": "u v t w r p q s",
    "u": "v w u t p q s r",
    "v": "w t v u q s r p",
    "w": "t u w v s r p q",
}
LESSON_TABLE = {x: " ".join(LABEL[(BACK[x] * BACK[y]) % 15] for y in NAMES) for x in NAMES}
assert PRINTED == LESSON_TABLE, LESSON_TABLE
T1 = Group("table", NAMES, lambda x, y: PRINTED[x].split()[NAMES.index(y)], "r")
assert T1.abelian() and not T1.cyclic()
assert {x: T1.order(x) for x in NAMES} == {"r": 1, "q": 2, "t": 2, "v": 2, "p": 4, "s": 4, "u": 4, "w": 4}
assert {x: T1.inv(x) for x in NAMES} == {"r": "r", "q": "q", "t": "t", "v": "v", "p": "s", "s": "p", "u": "w", "w": "u"}
assert U(15).orders() == {1: 1, 2: 3, 4: 4} == T1.orders()
assert U(24).orders() == {1: 1, 2: 7} and Z(8).orders() == {1: 1, 2: 1, 4: 2, 8: 4}
assert all(LABEL[(a * b) % 15] == T1.mul(LABEL[a], LABEL[b]) for a in U15.elements for b in U15.elements)
assert [T1.mul(x, x) for x in NAMES] == ["q", "r", "r", "q", "r", "q", "r", "q"]
done("x.grp.foundations.mixed-sheet.01")

# ---------------------------------------------------------------------------
# Exercise 2: true or false, first set

assert 20 // gcd(20, 8) == 5                                    # (b)
assert (4 + 6) % 4 != 0 and (4 + 6) % 6 != 0                    # (c)
for G in (Z(8), Z(12), U(16), U(20), D4, Q, S4, Prod(Z(4), Z(4))):   # (e)
    assert G.orders().get(4, 0) % 2 == 0
assert U(7).cyclic() and U(9).cyclic() and U(7).n == U(9).n == 6   # (f)
assert U(9).order(2) == 6 and U(7).order(3) == 6
assert not S3.abelian() and all(len(h) in (1, 2, 3) for h in S3.subgroups() if len(h) < 6)   # (g)
for n in range(2, 300):                                         # (h)
    assert (phi(n) == n - 1) == isprime(n)
assert divisors(20) == [1, 2, 4, 5, 10, 20] and divisors(45) == [1, 3, 5, 9, 15, 45]   # (j)
f = {1: 1, 2: 3, 4: 9, 5: 5, 10: 15, 20: 45}
assert all((a % b == 0) == (f[a] % f[b] == 0) for a in f for b in f)
done("x.grp.foundations.mixed-sheet.02")

# ---------------------------------------------------------------------------
# Exercise 3: a cyclic group of order 1000

C = Z(1000)
sol = lambda k: [x for x in range(1000) if (k * x) % 1000 == 0]
assert len(sol(50)) == 50 and len(sol(20)) == 20 and len(sol(10)) == 10
assert len([x for x in sol(50) if x not in sol(20)]) == 40
assert set(sol(50)) & set(sol(20)) == set(sol(10))
assert phi(40) == 16 and len([x for x in range(1000) if 1000 // gcd(1000, x) == 40]) == 16
assert len(divisors(1000)) == 16
assert gcd(48, 1000) == 8 and 1000 // 8 == 125
assert [d for d in divisors(1000) if d % 125 == 0] == [125, 250, 500, 1000]
done("x.grp.foundations.mixed-sheet.03")

# ---------------------------------------------------------------------------
# Exercise 4: ab = ca does not give b = c

a, b = t12, c
cc = S3.mul(S3.mul(a, b), S3.inv(a))
assert S3.mul(a, b) == S3.mul(cc, a) and b != cc and cc == c2
assert S3.mul(S3.inv(a), S3.mul(cc, a)) == b
done("x.grp.foundations.mixed-sheet.04")

# ---------------------------------------------------------------------------
# Exercise 5: four-element subgroups of a group in which every square is e

E4 = Prod(Prod(Z(2), Z(2)), Prod(Z(2), Z(2)))
four = [h for h in E4.subgroups() if len(h) == 4]
assert len(four) == 35 == (15 * 14 // 2) // 3
for h in four:
    non = [x for x in h if x != E4.e]
    assert len(non) == 3 and all(E4.order(x) == 2 for x in non)
    assert E4.mul(non[0], non[1]) == non[2]
assert len([h for h in U(24).subgroups() if len(h) == 4]) == 7 == (7 * 6 // 2) // 3
done("x.grp.foundations.mixed-sheet.05")

# ---------------------------------------------------------------------------
# Exercise 6: uses of Wilson's theorem and of the product theorem

assert factorial(26) % 29 == 14 and (2 * 14) % 29 == 28 and (28 * 27) % 29 == 2
assert factorial(27) % 29 == 1
assert U(18).elements == [1, 5, 7, 11, 13, 17] and U(18).product_all() == 17 and U(18).cyclic()
assert [x for x in U(18).elements if U(18).order(x) == 2] == [17]
assert U(21).product_all() == 1 and sorted(x for x in U(21).elements if U(21).order(x) == 2) == [8, 13, 20]
assert sum(range(10)) % 10 == 5 and sum(range(15)) % 15 == 0
sq = sorted({(x * x) % 13 for x in range(1, 13)})
assert sq == [1, 3, 4, 9, 10, 12]
pr = 1
for x in sq:
    pr = (pr * x) % 13
assert pr == 12 and [x for x in sq if x != 1 and (x * x) % 13 == 1] == [12]
done("x.grp.foundations.mixed-sheet.06")

# ---------------------------------------------------------------------------
# Exercise 7: subgroups of Z/90

G = Z(90)
J = G.generated([12, 50])
assert J == G.generated([2]) and len(J) == 45 and gcd(gcd(12, 50), 90) == 2
A, B = G.generated([12]), G.generated([50])
assert A == G.generated([6]) and len(A) == 15 and B == G.generated([10]) and len(B) == 9
assert A & B == G.generated([30]) and len(A & B) == 3 and lcm(6, 10) == 30
subs = G.subgroups()
assert len(subs) == 12 == len(divisors(90))
assert len([h for h in subs if G.generated([30]) <= h]) == 8
maxi = [h for h in subs if len(h) < 90 and not any(h < k and len(k) < 90 for k in subs)]
assert sorted(len(h) for h in maxi) == [18, 30, 45]
done("x.grp.foundations.mixed-sheet.07")

# ---------------------------------------------------------------------------
# Exercise 8: x * y = x + (-1)^x y on the integers


def star(x, y):
    return x + (y if x % 2 == 0 else -y)


R = range(-12, 13)
for x in R:
    assert star(x, 0) == x == star(0, x)
    inv = -x if x % 2 == 0 else x
    assert star(x, inv) == 0 == star(inv, x)
    for y in R:
        assert (star(x, y) - x - y) % 2 == 0
        for z in R:
            assert star(star(x, y), z) == star(x, star(y, z))
assert star(1, 2) == -1 and star(2, 1) == 3
for k in range(1, 8):
    pw = 0
    for _ in range(k):
        pw = star(pw, 2)
    assert pw == 2 * k
assert star(1, 3) == -2 and star(3, 1) == 2
# every integer is a *-product of 1's and 3's: n even = (3*1)^(n/2) or (1*3)^(-n/2); n odd = (even)*1
def spow(x, k):
    r = 0
    for _ in range(k):
        r = star(r, x)
    return r
for n in range(-20, 21):
    if n % 2 == 0:
        base = spow(star(3, 1), n // 2) if n >= 0 else spow(star(1, 3), (-n) // 2)
        assert base == n
    else:
        even = n - 1
        base = spow(star(3, 1), even // 2) if even >= 0 else spow(star(1, 3), (-even) // 2)
        assert star(base, 1) == n
instance("x.grp.foundations.mixed-sheet.08")

# ---------------------------------------------------------------------------
# Exercise 9: N_d = phi(d) * (number of cyclic subgroups of order d)

for G in (S3, D4, Q, S4, Z(12), U(24), H3):
    cyc = G.cyclic_subgroups()
    for d, nd in G.orders().items():
        assert nd == phi(d) * len([h for h in cyc if len(h) == d])
    assert sum(phi(d) for d in divisors(G.n)) == G.n
instance("x.grp.foundations.mixed-sheet.09")

# ---------------------------------------------------------------------------
# Exercise 10: pairs with product of given order

G = Z(12)
assert len([(x, y) for x in range(12) for y in range(12) if G.order((x + y) % 12) == 4]) == 24 == 12 * phi(4)
for n in range(1, 25):
    Gn = Z(n)
    for d in divisors(n):
        assert len([1 for x in range(n) for y in range(n) if n // gcd(n, x + y) == d]) == n * phi(d)


def gen_pairs(n):
    return len([1 for x in range(n) for y in range(n)
                if gcd(x, n) == 1 and gcd(y, n) == 1 and gcd(x + y, n) == 1])


assert gen_pairs(7) == 30 and gen_pairs(12) == 0 and gen_pairs(15) == 24
assert all(gen_pairs(n) == 0 for n in range(2, 41, 2))
assert all(gen_pairs(p) == (p - 1) * (p - 2) for p in primerange(2, 40))
assert len([(u, v) for u in (1, 2) for v in (1, 2) if (u + v) % 3]) == 2
assert len([(u, v) for u in range(1, 5) for v in range(1, 5) if (u + v) % 5]) == 12
done("x.grp.foundations.mixed-sheet.10")

# ---------------------------------------------------------------------------
# Exercise 11: commuting elements of orders 4 and 6

G = Z(12)
assert G.order(3) == 4 and G.order(2) == 6 and (2 * 3) % 12 == 6 == (3 * 2) % 12 and G.order(5) == 12
assert G.generated([3]) & G.generated([2]) == frozenset({0, 6})
for G in (Z(12), Prod(Z(4), Z(6)), Prod(Z(12), Z(12)), U(35), U(13 * 7), Prod(Z(12), Prod(Z(2), Z(2)))):
    for x in G.elements:
        if G.order(x) == 4:
            for y in G.elements:
                if G.order(y) == 6:
                    assert G.order(G.mul(x, y)) == 12
                    assert len(G.generated([x, y])) in (12, 24)
assert [d for d in divisors(12) if d != 12 and 4 % d and 6 % d] == []
done("x.grp.foundations.mixed-sheet.11")

# ---------------------------------------------------------------------------
# Exercise 12: example hunt

assert D4.exponent() == 4 and not D4.abelian()
C33 = Prod(Z(3), Z(3))
assert not C33.cyclic() and C33.n % 2 == 1
subs33 = C33.subgroups()
assert sorted(len(h) for h in subs33) == [1, 3, 3, 3, 3, 9]
assert len(S3.subgroups()) == 6 == len(subs33) and len(Q.subgroups()) == 6
assert C33.abelian() and not S3.abelian()
HZ = Prod(H3, Z(2))
assert HZ.n == 54 and not HZ.abelian()
cube = lambda x: HZ.mul(x, HZ.mul(x, x))
assert all(cube(HZ.mul(x, y)) == HZ.mul(cube(x), cube(y)) for x in HZ.elements for y in HZ.elements)
assert cube(((0, 0, 0), 1)) == ((0, 0, 0), 1) != HZ.e
done("x.grp.foundations.mixed-sheet.12")

# ---------------------------------------------------------------------------
# Exercise 13: composite n > 4 divides (n-1)!

for n in range(5, 600):
    if not isprime(n):
        assert factorial(n - 1) % n == 0
        a = next(d for d in range(2, n) if n % d == 0)
        b = n // a
        assert 1 < a <= b < n
        if a == b:
            assert a > 2 and 2 * a < n
instance("x.grp.foundations.mixed-sheet.13")

# ---------------------------------------------------------------------------
# Exercise 14: equations x^k = a modulo 31

p = 31
assert U(31).order(3) == 30
sols = lambda k, a: [x for x in range(1, p) if pow(x, k, p) == a]
assert sols(6, 1) == [1, 5, 6, 25, 26, 30]
assert pow(2, 5, p) == 1 and len(sols(6, 2)) == 6 and sols(6, 2) == [2, 10, 12, 19, 21, 29]
assert pow(25, 3, p) == 1 and len(sols(10, 25)) == 10
assert gcd(7, 30) == 1 and (7 * 13) % 30 == 1 and sols(7, 5) == [5] and pow(5, 3, p) == 1 and pow(5, 13, p) == 5
assert pow(3, 5, p) == 26 and sols(6, 3) == []
assert U(31).order(2) == 5 and U(31).order(5) == 3 and U(31).order(25) == 3
assert pow(2, 6, p) == 2
for k in range(1, 31):
    d = gcd(k, 30)
    for a in range(1, p):
        s = sols(k, a)
        assert len(s) == (d if pow(a, 30 // d, p) == 1 else 0)
done("x.grp.foundations.mixed-sheet.14")

# ---------------------------------------------------------------------------
# Exercise 15: which maps respect products


def respects(G, f):
    return all(f(G.mul(x, y)) == G.mul(f(x), f(y)) for x in G.elements for y in G.elements)


small = [S3, D4, Q, Z(6), U(8), Z(5), H3, Prod(Z(2), Z(4))]
for G in small:
    for g in G.elements:                                       # (a), (b), (c)
        assert all(G.power(g, (j + k) % G.order(g)) == G.mul(G.power(g, j), G.power(g, k))
                   for j in range(6) for k in range(6))
        if G.n <= 12:
            gi = G.inv(g)
            assert respects(G, lambda x: G.mul(G.mul(g, x), gi))
        assert respects(G, lambda x: G.mul(g, x)) == (g == G.e)
    assert respects(G, G.inv) == G.abelian()                     # (d)
    assert respects(G, lambda x: G.mul(x, x)) == G.abelian()     # (e)
assert respects(H3, lambda x: H3.power(x, 3)) and not H3.abelian()   # (f)
done("x.grp.foundations.mixed-sheet.15")

# ---------------------------------------------------------------------------
# Exercise 16: the rotations of a cube, as signed permutation matrices of determinant 1


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


mats = []
for perm in permutations(range(3)):
    for signs in product((1, -1), repeat=3):
        mm = tuple(tuple(signs[i] if perm[i] == j else 0 for j in range(3)) for i in range(3))
        if det3(mm) == 1:
            mats.append(mm)
matmul = lambda a, b: tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)) for i in range(3))
I3 = tuple(tuple(1 if i == j else 0 for j in range(3)) for i in range(3))
Cube = Group("cube", mats, matmul, I3)
assert Cube.n == 24 and Cube.orders() == {1: 1, 2: 9, 3: 8, 4: 6}


def axis(mm):
    # a vector fixed by the rotation, among face, edge and vertex directions
    for v in product((-1, 0, 1), repeat=3):
        if v != (0, 0, 0) and tuple(sum(mm[i][j] * v[j] for j in range(3)) for i in range(3)) == v:
            return sum(abs(t) for t in v)
    return None


kinds = {}
for mm in mats:
    if mm != I3:
        key = (axis(mm), Cube.order(mm))
        kinds[key] = kinds.get(key, 0) + 1
# axis through face centres (one non-zero coordinate), edge midpoints (two), vertices (three)
assert kinds == {(1, 4): 6, (1, 2): 3, (2, 2): 6, (3, 3): 8}
cyc = Cube.cyclic_subgroups()
assert {d: len([h for h in cyc if len(h) == d]) for d in (1, 2, 3, 4)} == {1: 1, 2: 9, 3: 4, 4: 3}
assert [len([x for x in mats if Cube.power(x, d) == I3]) for d in (1, 2, 3, 4, 6, 8, 12, 24)] == [1, 10, 9, 16, 18, 16, 24, 24]
assert Cube.exponent() == 12 and not Cube.cyclic() and not Cube.abelian()
assert [phi(d) for d in (1, 2, 3, 4, 6, 8, 12, 24)] == [1, 1, 2, 2, 2, 4, 4, 8]
done("x.grp.foundations.mixed-sheet.16")

# ---------------------------------------------------------------------------
# Exercise 17: subgroups of Z x Z (a finite window)

W = range(-6, 7)
D = {(x, y) for x in W for y in W if (x - y) % 2 == 0}
span = {(s, s + 2 * t) for s in range(-20, 21) for t in range(-20, 21)}
assert D <= span and all((x - y) % 2 == 0 for (x, y) in span)
assert (1, 1) in D and (1, 0) not in D and (0, 1) not in D
for (a, b) in [(4, 6), (3, -9), (0, 5), (-2, 0), (6, 10)]:
    g = gcd(a, b)
    prim = (a // g, b // g)
    mult = {(k * prim[0], k * prim[1]) for k in range(-30, 31)}
    assert (a, b) in mult
    # every element of the window with a non-zero multiple in <(a, b)> is a multiple of prim
    for x in W:
        for y in W:
            if (x, y) != (0, 0) and x * b == y * a:
                assert (x, y) in mult
instance("x.grp.foundations.mixed-sheet.17")

# ---------------------------------------------------------------------------
# Exercise 18: K = {x : x^2 in H}

K = [x for x in S3.elements if S3.mul(x, x) == S3.e]
assert sorted(K) == sorted([e3, t12, t13, t23])
assert S3.mul(t12, t13) not in K and S3.mul(S3.mul(t12, t13), S3.mul(t12, t13)) != S3.e
for G in (Z(12), U(16), Prod(Z(4), Z(6))):
    for H in G.subgroups():
        Kh = frozenset(x for x in G.elements if G.mul(x, x) in H)
        assert G.generated(list(Kh)) == Kh
done("x.grp.foundations.mixed-sheet.18")

# ---------------------------------------------------------------------------
# Exercise 19: the square of ((p-1)/2)!

for p in primerange(3, 400):
    h = factorial((p - 1) // 2) % p
    assert (h * h) % p == (p - 1 if p % 4 == 1 else 1)
    assert (h * h) % p == pow(-1, (p + 1) // 2) % p
assert factorial(6) % 13 == 5 and 25 % 13 == 12 and factorial(5) % 11 == 10 and factorial(3) % 7 == 6
assert factorial(2) % 5 == 2 and 4 % 5 == 4
instance("x.grp.foundations.mixed-sheet.19")

# ---------------------------------------------------------------------------
# Exercise 20: true or false, second set

for G in (Z(9), Z(15), H3, Prod(Z(3), Z(5)), Z(7)):      # (a) odd order: squares, fourth powers
    assert G.n % 2 == 1
    assert len({G.mul(x, x) for x in G.elements}) == G.n
    assert len({G.power(x, 4) for x in G.elements}) == G.n
assert S3.orders() == {1: 1, 2: 3, 3: 2}                       # (c)
for n in range(1, 60):                                          # (e)
    for d in divisors(n):
        assert (len([x for x in range(n) if (d * x) % n == 0]) == phi(d)) == (d == 1)
for G in (S4, Z(12), D4, Prod(Z(4), Z(6))):                     # (f)
    subs = list(G.subgroups())
    for h in subs:
        for k in subs:
            if gcd(len(h), len(k)) == 1:
                assert len(h & k) == 1
for n in range(3, 300):                                         # (h)
    P = U(n).product_all()
    assert P in (1, n - 1)
for G in (Z(8), Z(9), Z(27), Z(16), Z(5)):                      # (i)
    subs = list(G.subgroups())
    assert all(h <= k or k <= h for h in subs for k in subs)
for G in (Z(6), Z(12), U(8), S3, Q, Prod(Z(3), Z(3))):
    subs = list(G.subgroups())
    assert not all(h <= k or k <= h for h in subs for k in subs)
done("x.grp.foundations.mixed-sheet.20")

# ---------------------------------------------------------------------------
# Exercise 21: abelian groups generated by an element of order 4 and one of order 6

G = Prod(Z(4), Z(6))
assert G.orders() == {1: 1, 2: 3, 3: 2, 4: 4, 6: 6, 12: 8} and G.n == 24
assert Z(12).orders() == {1: 1, 2: 1, 3: 2, 4: 2, 6: 2, 12: 4}
big = Prod(Z(12), Z(12))
seen = set()
for x in big.elements:
    if big.order(x) == 4:
        for y in big.elements:
            if big.order(y) == 6:
                Hh = big.generated([x, y])
                inter = big.generated([x]) & big.generated([y])
                assert len(Hh) * len(inter) == 24 and len(inter) in (1, 2)
                od = {}
                for h in Hh:
                    od[big.order(h)] = od.get(big.order(h), 0) + 1
                od = dict(sorted(od.items()))
                assert od == (G.orders() if len(Hh) == 24 else Z(12).orders())
                seen.add(len(Hh))
assert seen == {12, 24}
done("x.grp.foundations.mixed-sheet.21")

# ---------------------------------------------------------------------------
# Exercise 22: groups of order 6 (the two known ones fit the dichotomy)

assert Z(6).cyclic() and S3.n == 6 and not S3.abelian()
for a in S3.elements:
    for b in S3.elements:
        if S3.order(a) == 3 and b not in S3.generated([a]):
            assert S3.order(b) == 2 and S3.mul(b, a) == S3.mul(S3.mul(a, a), b)
            assert len({S3.mul(S3.power(a, i), S3.power(b, j)) for i in range(3) for j in range(2)}) == 6
assert D4.orders().get(3, 0) == 0 and 6 not in (1, 2, 4, 8)
instance("x.grp.foundations.mixed-sheet.22")

# ---------------------------------------------------------------------------
# Exercise 23: products of all the elements of S_3, D_4 and Q_8 in every order


def all_products(G):
    idx = {a: i for i, a in enumerate(G.elements)}
    tab = [[idx[G.mul(a, b)] for b in G.elements] for a in G.elements]
    out = {}
    for order in permutations(range(G.n)):
        r = order[0]
        for j in order[1:]:
            r = tab[r][j]
        out[r] = out.get(r, 0) + 1
    return {G.elements[i]: v for i, v in out.items()}


ap = all_products(S3)
assert set(ap) == {t12, t13, t23}
ap = all_products(D4)
assert ap == {(1, 0): 18816, (1, 2): 21504}
ap = all_products(Q)
assert ap == {(1, 0): 18816, (-1, 0): 21504}
r, s = (1, 1), (-1, 0)
assert D4.mul(s, r) == D4.mul(D4.inv(r), s) and D4.order(r) == 4 and D4.order(s) == 2
assert len([x for x in D4.elements if x[0] == -1]) == 4
assert len([x for x in D4.elements if x[1] % 2 == 1]) == 4
done("x.grp.foundations.mixed-sheet.23")

# ---------------------------------------------------------------------------
# Exercise 24: for which n is every group of order n cyclic

good = [n for n in range(1, 31) if gcd(n, phi(n)) == 1]
assert good == [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29]
assert [n for n in range(1, 16) if gcd(n, phi(n)) == 1] == [1, 2, 3, 5, 7, 11, 13, 15]


def squarefree(n):
    return all(n % (q * q) for q in range(2, n + 1))


def witness(n):
    """a group of order n that is not cyclic, or None, by the two constructions of the solution"""
    for q in primerange(2, n + 1):
        if n % (q * q) == 0:
            return Prod(Z(q), Z(n // q))
    for q in primerange(2, n + 1):
        for pp in primerange(2, q):
            if n % q == 0 and n % pp == 0 and (q - 1) % pp == 0:
                g = primitive_root(q)
                h = pow(g, (q - 1) // pp, q)
                mults = sorted({pow(h, i, q) for i in range(pp)})
                assert len(mults) == pp
                A = Aff(q, mults)
                assert A.n == pp * q and not A.abelian()
                return A if n == pp * q else Prod(A, Z(n // (pp * q)))
    return None


for n in range(1, 43):
    w = witness(n)
    if gcd(n, phi(n)) == 1:
        assert w is None
        assert squarefree(n)
    else:
        assert w is not None and w.n == n and not w.cyclic()
witnesses = {4: Prod(Z(2), Z(2)), 6: S3, 8: U(24), 9: Prod(Z(3), Z(3)), 10: Dih(5), 12: Prod(Z(2), Z(6)), 14: Dih(7)}
for n, w in witnesses.items():
    assert w.n == n and not w.cyclic()
assert gcd(15, phi(15)) == 1 and phi(15) == 8 and gcd(21, phi(21)) == 3
A21 = Aff(7, [1, 2, 4])
assert A21.n == 21 and not A21.abelian()
done("x.grp.foundations.mixed-sheet.24")

# ---------------------------------------------------------------------------
# Exercise 25: the product of all the units modulo n


def minus_one_form(n):
    if n in (1, 2, 4):
        return True
    m = n // 2 if n % 2 == 0 else n
    if m % 2 == 0:
        return False
    ps = [q for q in primerange(2, m + 1) if m % q == 0]
    return len(ps) == 1


assert [n for n in range(1, 31) if minus_one_form(n)] == [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 22, 23, 25, 26, 27, 29]
for n in range(1, 500):
    units = [a for a in range(1, n + 1) if gcd(a, n) == 1]
    P = 1
    for a in units:
        P = (P * a) % n
    roots = [a for a in units if (a * a) % n == 1 % n]
    if minus_one_form(n):
        assert P == (n - 1) % n and len(roots) <= 2
    else:
        assert P == 1 and len(roots) > 2
for k in range(3, 12):
    n = 2 ** k
    x = 2 ** (k - 1) + 1
    assert (x * x) % n == 1 and x not in (1, n - 1)
# the construction for n = ab with a, b coprime and both at least 3
for a in range(3, 40):
    for b in range(3, 40):
        if gcd(a, b) == 1:
            u = next(u for u in range(b) if (u * a) % b == 1 % b)
            v = (1 - u * a) // b
            assert u * a + v * b == 1
            x = (v * b - u * a) % (a * b)
            assert x % a == 1 and x % b == b - 1 and (x * x) % (a * b) == 1 and x not in (1, a * b - 1)
assert (5 * 7 * 11 * 13 * 17 * 19 * 23) % 24 == 1 and (1 * 3 * 7 * 9) % 10 == 9
done("x.grp.foundations.mixed-sheet.25")

# ---------------------------------------------------------------------------
# Further concrete claims of units marked `script`

# eg-products-of-all-elements, eg-exponent-two-group-of-order-eight
assert 105 == 13 * 8 + 1 and 720 == 102 * 7 + 6
assert 25 % 24 == 1 and 49 == 2 * 24 + 1 and 169 == 7 * 24 + 1 and 35 % 24 == 11
assert [65 % 24, 91 % 24, 143 % 24, 455 % 24] == [17, 19, 19 + 4, 23] and pow(23, 4, 24) == 1
G = U(24)
assert sorted(G.generated([23])) == [1, 23] and 13 not in G.generated([23])
assert 7 not in G.generated([23, 13]) and len(G.generated([23, 13])) == 4
assert sorted(subset_products(G, [23, 13, 7])) == G.elements
done("grp.foundations.eg-exponent-two-group-of-order-eight (alternative choice)")

# false-exponent-four-abelian: the squares
assert {D4.mul(x, x) for x in D4.elements} == {(1, 0), (1, 2)} and D4.order((1, 2)) == 2
assert {Q.mul(x, x) for x in Q.elements} == {(1, 0), (-1, 0)} and Q.order((-1, 0)) == 2
done("grp.foundations.false-exponent-four-abelian (squares)")

# Exercise 1: the normal forms
assert [pow(7, k, 15) for k in (1, 2, 3, 4)] == [7, 4, 13, 1]
assert [(7 * 11) % 15, (4 * 11) % 15, (13 * 11) % 15] == [2, 14, 8] and U(15).order(11) == 2
assert [T1.power("p", k) for k in (1, 2, 3, 4)] == ["p", "q", "s", "r"]
assert [T1.mul(x, "t") for x in "pqs"] == ["u", "v", "w"]
# Exercise 2 (f), (i)
assert [pow(3, k, 7) for k in range(1, 7)] == [3, 2, 6, 4, 5, 1]
assert [pow(2, k, 9) for k in range(1, 7)] == [2, 4, 8, 7, 5, 1]
fa, fb = (lambda x: -x), (lambda x: 1 - x)
assert all(fa(fa(x)) == x and fb(fb(x)) == x and fa(fb(x)) == x - 1 for x in range(-20, 21))
# Exercise 3
assert phi(25) + phi(50) == 40 and phi(8) * phi(5) == 16
# Exercise 6
assert [(x * x) % 18 for x in (1, 5, 7, 11, 13, 17)] == [1, 7, 13, 13, 7, 1]
assert 64 == 3 * 21 + 1 and 169 == 8 * 21 + 1 and 45 % 10 == 5 and 105 == 7 * 15
assert (3 * 9) % 13 == 1 and (4 * 10) % 13 == 1 and 25 - 13 == 12
# Exercise 7
assert [d for d in divisors(90) if d % 3 == 0] == [3, 6, 9, 15, 18, 30, 45, 90]
assert lcm(15, 9) == 45 and gcd(15, 9) == 3
# Exercise 12
assert C33.orders() == {1: 1, 3: 8}
# Exercise 14
assert [pow(26, k, 31) for k in range(1, 7)] == [26, 25, 30, 5, 6, 1] and 243 % 31 == 26
assert 625 == 20 * 31 + 5 and 125 == 4 * 31 + 1 and 91 % 30 == 1
assert [(2 * z) % 31 for z in (1, 5, 6, 25, 26, 30)] == [2, 10, 12, 19, 21, 29]
# Exercise 15 (c)
assert (1 + (0 + 0)) % 2 == 1 and ((1 + 0) + (1 + 0)) % 2 == 0
# Exercise 18
assert S3.mul(c2, c2) == c and S3.mul(t12, t13) == c2
# Exercise 23: the orders written out in the solution
assert S3.mul(t12, t23) == c and S3.mul(c, t13) == t23
assert S3.product_all([e3, c, c2, t12, t23, t13]) == t23
assert S3.mul(t12, c) == S3.mul(S3.inv(c), t12)
rr = lambda i: (1, i % 4)
rs = lambda i: (-1, i % 4)          # r^i s, with r = (1, 1) and s = (-1, 0)
assert all(D4.mul(D4.power((1, 1), i), (-1, 0)) == rs(i) for i in range(4))
assert D4.mul(rs(0), rs(1)) == rr(-1) and D4.mul(rs(2), rs(3)) == rr(-1) and D4.mul(rs(3), rs(2)) == rr(1)
assert D4.product_all([rr(0), rr(1), rr(2), rr(3), rs(0), rs(1), rs(2), rs(3)]) == (1, 0)
assert D4.product_all([rr(0), rr(1), rr(2), rr(3), rs(0), rs(1), rs(3), rs(2)]) == (1, 2)
for i in range(4):
    for j in range(2):
        for k in range(4):
            for l in range(2):
                x = rs(i) if j else rr(i)
                y = rs(k) if l else rr(k)
                z = D4.mul(x, y)
                assert z == ((-1 if (j + l) % 2 else 1), (i + (-1) ** j * k) % 4)
V4 = Prod(Z(2), Z(2))
q_to_v = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1)}
fq = lambda x: q_to_v[x[1]]
assert all(fq(Q.mul(x, y)) == V4.mul(fq(x), fq(y)) for x in Q.elements for y in Q.elements)
assert all(len([x for x in Q.elements if fq(x) == v]) == 2 for v in V4.elements)
# Exercise 24
assert [gcd(n, phi(n)) for n in (4, 6, 8, 9, 10, 12, 14)] == [2, 2, 4, 3, 2, 4, 2]
assert [(n, phi(n)) for n in (4, 6, 8, 9, 10, 12, 14)] == [(4, 2), (6, 2), (8, 4), (9, 6), (10, 4), (12, 4), (14, 6)]
assert sorted(U(7).generated([2])) == [1, 2, 4]
for q in (5, 7):
    Dq = Dih(q)
    assert Dq.mul((1, 1), (-1, 0)) == (-1, 1) and Dq.mul((-1, 0), (1, 1)) == (-1, q - 1)
done("further concrete claims of Exercises 1, 2, 3, 6, 7, 12, 14, 15, 18, 23, 24")

print("all checks passed")
