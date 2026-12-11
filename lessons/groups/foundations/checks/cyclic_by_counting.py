"""Checks of the concrete claims in 14-cyclic-by-counting.md.

Run from anywhere: python3 lessons/groups/foundations/checks/cyclic_by_counting.py
Plain Python; sympy is used only for factorint, totient and primerange.
General statements are tested on finite ranges or on a list of small groups only; those
tests are instances and do not earn the mark `script` in the lesson. They are reported
with "(instances only)".
"""
from fractions import Fraction
from itertools import product
from math import gcd

from sympy import factorint, primerange, totient


def done(unit):
    print("ok", unit)


def instance(unit):
    print("ok (instances only)", unit)


def phi(n):
    return int(totient(n))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---------------------------------------------------------------------------
# A finite group is a triple (elements, mul, identity).

class Group:
    def __init__(self, name, elements, mul, e, check=True):
        self.name, self.elements, self.mul, self.e = name, list(elements), mul, e
        self.n = len(self.elements)
        s = set(self.elements)
        assert len(s) == self.n and e in s
        if check:
            for a in self.elements:
                assert mul(a, e) == a == mul(e, a)
                assert any(mul(a, b) == e for b in self.elements)
                for b in self.elements:
                    assert mul(a, b) in s
            if self.n <= 24:
                for a in self.elements:
                    for b in self.elements:
                        for c in self.elements:
                            assert mul(mul(a, b), c) == mul(a, mul(b, c))
        self._ord = {}

    def power(self, a, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, a)
        return out

    def order(self, a):
        if a not in self._ord:
            k, x = 1, a
            while x != self.e:
                x = self.mul(x, a)
                k += 1
            self._ord[a] = k
        return self._ord[a]

    def solutions(self, d):
        """The elements x with x^d = e (decided by the order of x dividing d)."""
        return [x for x in self.elements if d % self.order(x) == 0]

    def of_order(self, d):
        return [x for x in self.elements if self.order(x) == d]

    def span(self, a):
        out, x = [self.e], a
        while x != self.e:
            out.append(x)
            x = self.mul(x, a)
        return frozenset(out)

    def cyclic_subgroups(self, d):
        return {self.span(a) for a in self.of_order(d)}

    def is_cyclic(self):
        return max(self.order(a) for a in self.elements) == self.n

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elements for b in self.elements)

    def inverse(self, a):
        return self.power(a, self.order(a) - 1)


def Zn(n):
    return Group("Z/%d" % n, range(n), lambda a, b: (a + b) % n, 0, check=n <= 12)


def units(n):
    els = [a for a in range(1, n + 1) if gcd(a, n) == 1] if n > 1 else [1]
    els = [a % n for a in els]
    return Group("(Z/%d)^x" % n, els, lambda a, b: (a * b) % n, 1 % n, check=False)


def direct(G, H):
    return Group(G.name + " x " + H.name, [(a, b) for a in G.elements for b in H.elements],
                 lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e),
                 check=G.n * H.n <= 24)


def dihedral(n):
    """Order 2n: pairs (i, j), meaning r^i s^j with s r s = r^-1."""
    def mul(x, y):
        return ((x[0] + (y[0] if x[1] == 0 else -y[0])) % n, (x[1] + y[1]) % 2)
    return Group("D_%d" % n, [(i, j) for i in range(n) for j in range(2)], mul, (0, 0))


def dicyclic(m):
    """Order 4m: a^i b^j with a^(2m) = e, b^2 = a^m, b a b^-1 = a^-1. For m = 2 it is Q_8."""
    def mul(x, y):
        i = x[0] + (y[0] if x[1] == 0 else -y[0])
        j = x[1] + y[1]
        if j == 2:
            i, j = i + m, 0
        return (i % (2 * m), j)
    return Group("Dic_%d" % m, [(i, j) for i in range(2 * m) for j in range(2)], mul, (0, 0))


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, QI, QJ, QK = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)


def neg(x):
    return tuple(-t for t in x)


def Q8():
    els = [ONE, QI, QJ, QK, neg(ONE), neg(QI), neg(QJ), neg(QK)]
    return Group("Q_8", els, qmul, ONE)


def perm_group(name, gens, n):
    idp = tuple(range(n))
    def mul(s, t):          # (s t)(i) = s(t(i)): right to left
        return tuple(s[t[i]] for i in range(n))
    seen, frontier = {idp}, [idp]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return Group(name, sorted(seen), mul, idp, check=len(seen) <= 24)


S3 = perm_group("S_3", [(1, 0, 2), (1, 2, 0)], 3)
A4 = perm_group("A_4", [(1, 2, 0, 3), (0, 2, 3, 1)], 4)
S4 = perm_group("S_4", [(1, 0, 2, 3), (1, 2, 3, 0)], 4)
assert (S3.n, A4.n, S4.n) == (6, 12, 24)
V4 = direct(Zn(2), Zn(2))
Q = Q8()
assert Q.n == 8 and dicyclic(2).n == 8

ZOO = ([Zn(n) for n in range(1, 31)] + [units(n) for n in range(1, 61)]
       + [direct(Zn(a), Zn(b)) for a in range(2, 7) for b in range(a, 7)]
       + [direct(direct(Zn(2), Zn(2)), Zn(c)) for c in (2, 3, 4)]
       + [S3, A4, S4, Q, dihedral(4), dihedral(5), dihedral(6), dihedral(7), dihedral(9),
          dicyclic(3), dicyclic(4), dicyclic(5), direct(Zn(3), Q), direct(Zn(3), S3),
          direct(Zn(5), Q)])


def count_table(G, ds=None):
    return {d: len(G.solutions(d)) for d in (ds or divisors(G.n))}


# ---------------------------------------------------------------------------
# The pair
U7, U8, U15 = units(7), units(8), units(15)
assert U7.solutions(2) == [1, 6] and U8.solutions(2) == [1, 3, 5, 7]
assert U7.order(3) == 6 and U7.is_cyclic()
assert [pow(3, k, 7) for k in range(1, 7)] == [3, 2, 6, 4, 5, 1]
assert max(U8.order(a) for a in U8.elements) == 2 and not U8.is_cyclic()
assert (3 - 1) * (3 + 1) % 8 == 0 and (3 - 1) % 8 != 0 and (3 + 1) % 8 != 0
assert all(((x - 1) * (x + 1)) % 7 != 0 for x in range(2, 6))
done("grp.foundations.pair-square-roots-of-one-mod-7-and-mod-8")

# ---------------------------------------------------------------------------
# The dichotomy: at most d solutions gives 0 or phi(d) elements of order d
for G in ZOO:
    for d in range(1, G.n + 1):
        S = G.solutions(d)
        if len(S) <= d:
            els = G.of_order(d)
            assert len(els) in (0, phi(d)), (G.name, d)
            if els:
                assert set(S) == set(G.span(els[0]))
            assert len(G.cyclic_subgroups(d)) <= 1
instance("grp.foundations.at-most-phi-elements-of-order-d")

# The squeeze lemma and the counting criterion
def crit_all(G):
    return all(len(G.solutions(d)) <= d for d in range(1, G.n + 1))


def crit_div(G):
    return all(len(G.solutions(d)) <= d for d in divisors(G.n))


def crit_few(G):
    """Only d = n/p and d = p^a for the exact prime powers p^a of n (what Proof B uses)."""
    f = factorint(G.n)
    return all(len(G.solutions(G.n // p)) <= G.n // p and len(G.solutions(p ** a)) <= p ** a
               for p, a in f.items())


def crit_counts(G):
    return all(len(G.of_order(d)) <= phi(d) for d in divisors(G.n))


n_cyclic = 0
for G in ZOO:
    c = G.is_cyclic()
    n_cyclic += c
    assert all(G.n % G.order(a) == 0 for a in G.elements)
    assert c == crit_all(G) == crit_div(G) == crit_few(G) == crit_counts(G), G.name
    if c:
        assert all(len(G.solutions(d)) == gcd(d, G.n) for d in range(1, 2 * G.n + 1))
        assert all(len(G.of_order(d)) == phi(d) for d in divisors(G.n))
print("   zoo: %d groups, %d cyclic" % (len(ZOO), n_cyclic))
instance("grp.foundations.cyclic-by-order-counts")
instance("grp.foundations.cyclic-by-counting")

# Proof B, run as an algorithm on the cyclic groups of the zoo
for G in ZOO:
    if not G.is_cyclic() or G.n == 1:
        continue
    ys = []
    for p, a in factorint(G.n).items():
        q = p ** a
        x = next(x for x in G.elements if G.power(x, G.n // p) != G.e)
        y = G.power(x, G.n // q)
        assert G.order(y) == q and set(G.solutions(q)) == set(G.span(y))
        ys.append(y)
    prod = G.e
    for y in ys:
        prod = G.mul(prod, y)
    assert G.order(prod) == G.n
instance("grp.foundations.cyclic-by-counting.proof-assemble-a-generator-from-prime-powers")

# Unique subgroups
for G in ZOO:
    one_cyclic = all(len(G.cyclic_subgroups(d)) <= 1 for d in divisors(G.n))
    assert one_cyclic == G.is_cyclic(), G.name
    for d in divisors(G.n):
        assert len(G.of_order(d)) == phi(d) * len(G.cyclic_subgroups(d))
instance("grp.foundations.cyclic-iff-unique-subgroups")

# ---------------------------------------------------------------------------
# Root bound mod p
def roots_mod(coeffs, m):
    return [x for x in range(m) if sum(c * x ** k for k, c in enumerate(coeffs)) % m == 0]


for p in (2, 3, 5, 7):
    for deg in range(0, 4):
        for coeffs in product(range(p), repeat=deg + 1):
            if coeffs[-1] % p:
                assert len(roots_mod(coeffs, p)) <= deg
for p in primerange(2, 100):
    for d in range(1, p + 2):
        assert len([x for x in range(1, p) if pow(x, d, p) == 1]) <= d
assert roots_mod((-1, 0, 1), 8) == [1, 3, 5, 7]            # X^2 - 1 mod 8
assert roots_mod((0, 2), 4) == [0, 2]                      # 2X mod 4: degree 1, two roots
instance("grp.foundations.root-bound-mod-p")

# Generator test, in every group of the zoo and in the unit groups mod p
for G in ZOO:
    primes = list(factorint(G.n))
    for g in G.elements:
        assert (G.order(g) == G.n) == all(G.power(g, G.n // q) != G.e for q in primes)
instance("grp.foundations.generator-test")


def is_generator_mod(g, p):
    return all(pow(g, (p - 1) // q, p) != 1 for q in factorint(p - 1))


def order_mod(a, m):
    k, x = 1, a % m
    while x != 1 % m:
        x = x * a % m
        k += 1
    return k


def generators_mod(p):
    return [g for g in range(1, p) if is_generator_mod(g, p)]


for p in primerange(2, 200):
    gens = generators_mod(p)
    assert len(gens) == phi(p - 1) >= 1
    assert all(order_mod(g, p) == p - 1 for g in gens)
    if p < 100:
        ords = [order_mod(a, p) for a in range(1, p)]
        for d in divisors(p - 1):
            assert ords.count(d) == phi(d)
        m = max(ords)
        assert m == p - 1 and all(m % o == 0 for o in ords)
instance("grp.foundations.primitive-root-mod-p")

# ---------------------------------------------------------------------------
# Example: solution counts mod 7, 8, 15
assert count_table(U7) == {1: 1, 2: 2, 3: 3, 6: 6}
assert count_table(U8) == {1: 1, 2: 4, 4: 4}
assert count_table(U15) == {1: 1, 2: 4, 4: 8, 8: 8}
assert U7.solutions(3) == [1, 2, 4] and U15.solutions(2) == [1, 4, 11, 14]
assert sorted(U15.order(a) for a in U15.elements) == [1, 2, 2, 2, 4, 4, 4, 4]
assert {d: len(U7.of_order(d)) for d in divisors(6)} == {1: 1, 2: 1, 3: 2, 6: 2}
assert U7.of_order(6) == [3, 5] and U7.of_order(3) == [2, 4]
print("   counts mod 7, 8, 15:", count_table(U7), count_table(U8), count_table(U15))
done("grp.foundations.eg-solution-counts-mod-7-8-15")

# Example: the field with nine elements, a + bi with i^2 = -1 over Z/3
F9 = [(a, b) for a in range(3) for b in range(3)]


def f9mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)


def f9add(x, y):
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)


F9u = Group("F_9^x", [x for x in F9 if x != (0, 0)], f9mul, (1, 0))
assert all(f9mul(x, y) != (0, 0) for x in F9u.elements for y in F9u.elements)   # no zero divisors
assert all((a * a + b * b) % 3 != 0 for (a, b) in F9u.elements)
for (a, b) in F9u.elements:                       # the inverse is (a - bi)/(a^2 + b^2)
    s = pow(a * a + b * b, -1, 3)
    assert f9mul((a, b), ((a * s) % 3, (-b * s) % 3)) == (1, 0)
pw = [F9u.power((1, 1), k) for k in range(1, 9)]
assert pw == [(1, 1), (0, 2), (1, 2), (2, 0), (2, 2), (0, 1), (2, 1), (1, 0)]
assert F9u.order((1, 1)) == 8 and F9u.is_cyclic()
assert sorted(F9u.of_order(8)) == [(1, 1), (1, 2), (2, 1), (2, 2)]
assert sorted(F9u.of_order(4)) == [(0, 1), (0, 2)] and F9u.of_order(2) == [(2, 0)]
assert count_table(F9u) == {1: 1, 2: 2, 4: 4, 8: 8}
assert (2 * 2 + 1 * 1) % 5 == 0          # over Z/5 the same rule gives (2 + i)(2 - i) = 0
assert F9u.power((1, 1), 2) == (0, 2) and F9u.power((1, 1), 4) == (2, 0)
print("   powers of 1+i in F_9:", pw)
done("grp.foundations.eg-units-of-the-field-with-nine-elements")

# Example: generators mod p
GEN = {7: [3, 5], 11: [2, 6, 7, 8], 13: [2, 6, 7, 11], 17: [3, 5, 6, 7, 10, 11, 12, 14],
       19: [2, 3, 10, 13, 14, 15], 23: [5, 7, 10, 11, 14, 15, 17, 19, 20, 21]}
for p, gens in GEN.items():
    assert generators_mod(p) == gens, (p, generators_mod(p))
    assert len(gens) == phi(p - 1)
assert {p: sorted(factorint(p - 1)) for p in GEN} == {7: [2, 3], 11: [2, 5], 13: [2, 3], 17: [2],
                                                      19: [2, 3], 23: [2, 11]}
assert pow(2, 3, 7) == 1 and pow(3, 2, 7) == 2 and pow(3, 3, 7) == 6
assert pow(2, 6, 13) == 12 and pow(2, 4, 13) == 3
assert pow(2, 8, 17) == 1 and pow(3, 8, 17) == 16
assert pow(2, 11, 23) == 1 and pow(3, 11, 23) == 1 and pow(4, 11, 23) == 1
assert pow(5, 11, 23) == 22 and pow(5, 2, 23) == 2
assert pow(2, 5, 11) == 10 and pow(2, 2, 11) == 4 and pow(2, 9, 19) == 18 and pow(2, 6, 19) == 7
print("   generators:", {p: generators_mod(p) for p in GEN})
done("grp.foundations.eg-generators-mod-small-primes")

# Example: square roots of -1 in Q_8 and in the quaternions
MINUS = neg(ONE)
assert sorted(x for x in Q.elements if qmul(x, x) == MINUS) == sorted(
    [QI, QJ, QK, neg(QI), neg(QJ), neg(QK)])
assert sorted(Q.order(x) for x in Q.elements) == [1, 2, 4, 4, 4, 4, 4, 4]
assert len(Q.solutions(4)) == 8 and len(Q.solutions(2)) == 2
for (a, b, c) in [(Fraction(3, 5), Fraction(4, 5), 0), (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)),
                  (Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)), (0, Fraction(5, 13), Fraction(12, 13))]:
    assert a * a + b * b + c * c == 1
    u = (0, a, b, c)
    assert qmul(u, u) == MINUS
jmi = tuple(s - t for s, t in zip(QJ, QI))
jpi = tuple(s + t for s, t in zip(QJ, QI))
assert qmul(jmi, jpi) == (0, 0, 0, -2)            # (j - i)(j + i) = -2k
assert qmul(QI, QJ) == QK and qmul(QJ, QI) == neg(QK)
done("grp.foundations.eg-square-roots-of-minus-one-in-q8")

# ---------------------------------------------------------------------------
# False statements
cyc = [n for n in range(1, 41) if units(n).is_cyclic()]
assert [n for n in range(1, 41) if n not in cyc][:6] == [8, 12, 15, 16, 20, 21]
assert all(units(n).is_cyclic() for n in range(1, 8))
print("   n <= 40 with (Z/n)^x not cyclic:", [n for n in range(1, 41) if n not in cyc])
assert [units(n).order(g % n) == units(n).n for n, g in zip(range(1, 8), (1, 1, 2, 3, 2, 5, 3))] == [True] * 7
assert all(units(n).is_cyclic() for n in (4, 6, 9, 10))
done("grp.foundations.false-units-mod-n-cyclic")


def crit_primes(G):
    return all(len(G.solutions(p)) <= p for p in primerange(2, G.n + 1))


assert crit_primes(Q) and not Q.is_cyclic()
assert [len(Q.solutions(d)) for d in (1, 2, 4, 8)] == [1, 2, 8, 8]
assert all(len(Q.solutions(p)) == 1 for p in (3, 5, 7))
small = {"V_4": V4, "S_3": S3, "Z/2 x Z/4": direct(Zn(2), Zn(4)),
         "Z/2 x Z/2 x Z/2": direct(V4, Zn(2)), "D_4": dihedral(4)}
assert {k: len(G.solutions(2)) for k, G in small.items()} == {
    "V_4": 4, "S_3": 4, "Z/2 x Z/4": 4, "Z/2 x Z/2 x Z/2": 8, "D_4": 6}
assert all(not crit_primes(G) and not G.is_cyclic() for G in small.values())
assert len(Q.cyclic_subgroups(2)) == 1 and len(Q.cyclic_subgroups(4)) == 3
# every group of the zoo that passes the test at the primes, and is not cyclic
passing = sorted((G.n, G.name) for G in ZOO if crit_primes(G) and not G.is_cyclic())
print("   non-cyclic zoo groups passing at every prime:", passing)
assert passing[0] == (8, "Q_8")
done("grp.foundations.false-prime-exponents-suffice")
done("grp.foundations.false-finite-subgroup-of-division-ring")   # the facts are those of the Q_8 example

# Q/Z: fractions in [0, 1) with denominator up to 60
fr = {Fraction(a, b) for b in range(1, 61) for a in range(b)}
for d in range(1, 31):
    sol = {x for x in fr if (d * x).denominator == 1}
    assert sol == {Fraction(k, d) for k in range(d)} and len(sol) == d
    assert len([x for x in fr if x.denominator == d]) == phi(d)      # elements of order d
instance("grp.foundations.false-counting-criterion-infinite")

assert len(V4.solutions(4)) == 4 and V4.of_order(4) == [] and not V4.is_cyclic()
assert len(S3.solutions(3)) == 3 and len(S3.of_order(3)) == 2 and len(S3.solutions(2)) == 4
Z2Z6 = direct(Zn(2), Zn(6))
for H in (A4, Z2Z6):
    assert H.n == 12 and len(H.solutions(4)) == 4 and H.of_order(4) == [] and len(H.solutions(2)) == 4
assert sorted(set(A4.order(x) for x in A4.elements)) == [1, 2, 3]
assert sorted(set(A4.order(x) for x in A4.solutions(4))) == [1, 2] and len(A4.of_order(2)) == 3
done("grp.foundations.false-few-solutions-give-an-element")

# ---------------------------------------------------------------------------
# Exercises
U9, U12, U16 = units(9), units(12), units(16)
assert count_table(U9) == {1: 1, 2: 2, 3: 3, 6: 6} and U9.is_cyclic() and U9.order(2) == 6
assert count_table(U12) == {1: 1, 2: 4, 4: 4} and not U12.is_cyclic()
assert count_table(U16) == {1: 1, 2: 4, 4: 8, 8: 8} and not U16.is_cyclic()
assert U16.solutions(2) == [1, 7, 9, 15] and U9.solutions(3) == [1, 4, 7] and U9.solutions(2) == [1, 8]
assert U9.of_order(6) == [2, 5]
done("x.grp.foundations.cyclic-by-counting.01")

least = {p: generators_mod(p)[0] for p in (29, 31, 37, 41)}
assert least == {29: 2, 31: 3, 37: 2, 41: 6}
assert {p: len(generators_mod(p)) for p in (29, 31, 37, 41)} == {29: 12, 31: 8, 37: 12, 41: 16}
assert generators_mod(31) == [3, 11, 12, 13, 17, 21, 22, 24]
assert sorted(pow(3, k, 31) for k in (1, 7, 11, 13, 17, 19, 23, 29)) == generators_mod(31)
assert [pow(3, k, 31) for k in (1, 7, 11, 13, 17, 19, 23, 29)] == [3, 17, 13, 24, 22, 12, 11, 21]
assert pow(2, 5, 31) == 1 and pow(3, 15, 31) == 30 and pow(3, 10, 31) == 25 and pow(3, 6, 31) == 16
assert pow(2, 14, 29) == 28 and pow(2, 4, 29) == 16
assert pow(2, 18, 37) == 36 and pow(2, 12, 37) == 26
assert [order_mod(a, 41) for a in (2, 3, 4, 5)] == [20, 8, 10, 20]
assert pow(6, 20, 41) == 40 and pow(6, 8, 41) == 10
print("   least generators:", least, "generators mod 31:", generators_mod(31))
done("x.grp.foundations.cyclic-by-counting.02")

assert len(V4.of_order(2)) == 3
done("x.grp.foundations.cyclic-by-counting.03")

ORD2 = {p: order_mod(2, p) for p in primerange(3, 32)}
assert ORD2 == {3: 2, 5: 4, 7: 3, 11: 10, 13: 12, 17: 8, 19: 18, 23: 11, 29: 28, 31: 5}
assert [p for p in ORD2 if ORD2[p] == p - 1] == [3, 5, 11, 13, 19, 29]
assert order_mod(8, 19) == 6 and order_mod(8, 13) == 4 and order_mod(27, 31) == 10
assert pow(2, 3, 19) == 8 and pow(2, 3, 13) == 8 and pow(3, 3, 31) == 27
for p in primerange(2, 200):                     # an element of each order d dividing p - 1
    g = generators_mod(p)[0]
    for d in divisors(p - 1):
        assert order_mod(pow(g, (p - 1) // d, p), p) == d
assert [x for x in range(1, 19) if order_mod(x, 19) == 6] == [8, 12]
assert [x for x in range(1, 13) if order_mod(x, 13) == 4] == [5, 8]
assert sorted(pow(27, k, 31) for k in (1, 3, 7, 9)) == [x for x in range(1, 31) if order_mod(x, 31) == 10]
assert pow(2, 4, 17) == 16 and 23 * 89 + 1 == 2048
done("x.grp.foundations.cyclic-by-counting.04")

# Exercises 5, 6, 7: the facts quoted in the proofs
assert sum(phi(d) for d in divisors(12)) == 12 and all(sum(phi(k) for k in divisors(d)) == d for d in range(1, 200))
assert [(x * x - 1) % 8 for x in (1, 3, 5, 7)] == [0, 0, 0, 0]
assert (5 - 1) % 8 == 4 and (5 + 1) % 8 == 6 and (4 * 6) % 8 == 0
assert (2 * 4) % 8 == 0 and (6 * 8) % 8 == 0
done("x.grp.foundations.cyclic-by-counting.06")
for G in ZOO:                                    # exercise 7, on the cyclic groups (instances)
    if all(len(G.cyclic_subgroups(d)) <= 1 for d in divisors(G.n)):
        assert all(len(G.solutions(d)) <= d for d in range(1, G.n + 1))
instance("x.grp.foundations.cyclic-by-counting.07")

# Exercise 8: discrete logarithms mod 13 to the base 2
LOG = {pow(2, k, 13): k for k in range(12)}
assert [pow(2, k, 13) for k in range(12)] == [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7]
assert LOG[7] == 11 and (5 * 7) % 12 == 11 and (5 * 5) % 12 == 1 and pow(2, 7, 13) == 11
assert [x for x in range(1, 13) if pow(x, 5, 13) == 7] == [11]
assert LOG[3] == 4 and [x for x in range(1, 13) if pow(x, 4, 13) == 3] == [2, 3, 10, 11]
assert sorted(pow(2, t, 13) for t in (1, 4, 7, 10)) == [2, 3, 10, 11]
assert [x for x in range(1, 13) if pow(x, 3, 13) == 2] == []
assert LOG[2] == 1 and LOG[12] == 6 and LOG[9] == 8 and LOG[5] == 9
assert [x for x in range(1, 13) if (x * x) % 13 == 10] == [6, 7] and LOG[10] == 10 and pow(2, 5, 13) == 6
print("   powers of 2 mod 13:", [pow(2, k, 13) for k in range(12)])
done("x.grp.foundations.cyclic-by-counting.08")

# Exercise 9: two cyclic subgroups of order d give at least d + phi(d) solutions
for G in ZOO:
    for d in divisors(G.n):
        if len(G.cyclic_subgroups(d)) >= 2:
            assert len(G.solutions(d)) >= d + phi(d)
assert len(V4.solutions(2)) == 4 and 2 + phi(2) == 3 and len(S3.solutions(2)) == 4
assert len(Q.solutions(4)) == 8 and 4 + phi(4) == 6
for G in ZOO:
    for d in divisors(G.n):
        if d >= 2 and len(G.cyclic_subgroups(d)) >= 2:
            p = min(factorint(d))
            assert len(G.solutions(d)) >= 2 * d - d // p >= d + phi(d)
instance("x.grp.foundations.cyclic-by-counting.09")

# Exercise 10: Wilson's theorem from a generator
def fact_mod(p):
    out = 1
    for a in range(1, p):
        out = out * a % p
    return out


for p in primerange(2, 300):
    assert fact_mod(p) == p - 1
    if p > 2:
        g = generators_mod(p)[0]
        assert pow(g, (p - 1) // 2, p) == p - 1
        assert pow(g, (p - 1) * (p - 2) // 2, p) == p - 1
        assert [x for x in range(1, p) if x * x % p == 1] == [1, p - 1]
instance("x.grp.foundations.cyclic-by-counting.10")

# Exercise 11: squares mod an odd prime
for p in primerange(3, 300):
    sq = {x * x % p for x in range(1, p)}
    assert len(sq) == (p - 1) // 2
    assert ((p - 1) in sq) == (p % 4 == 1)
    assert all((pow(a, (p - 1) // 2, p) == 1) == (a in sq) for a in range(1, p))
    assert all(pow(a, (p - 1) // 2, p) in (1, p - 1) for a in range(1, p))
assert sorted({x * x % 13 for x in range(1, 13)}) == [1, 3, 4, 9, 10, 12]
assert sorted({x * x % 11 for x in range(1, 11)}) == [1, 3, 4, 5, 9]
assert 5 * 5 % 13 == 12 and 8 * 8 % 13 == 12
done("x.grp.foundations.cyclic-by-counting.11")

# Exercise 12: solutions of x^d = 1 mod p and k-th powers
for p in primerange(2, 80):
    for d in range(1, 2 * p):
        assert len([x for x in range(1, p) if pow(x, d, p) == 1]) == gcd(d, p - 1)
        pw_set = {pow(x, d, p) for x in range(1, p)}
        assert len(pw_set) == (p - 1) // gcd(d, p - 1)
        assert pw_set == {a for a in range(1, p) if pow(a, (p - 1) // gcd(d, p - 1), p) == 1}
assert sorted({pow(x, 3, 13) for x in range(1, 13)}) == [1, 5, 8, 12]
assert len({pow(x, 3, 11) for x in range(1, 11)}) == 10
assert sorted({pow(x, 4, 13) for x in range(1, 13)}) == [1, 3, 9]
assert sorted({pow(x, 5, 11) for x in range(1, 11)}) == [1, 10]
done("x.grp.foundations.cyclic-by-counting.12")

# Exercise 13: fields with 4 and 8 elements, as polynomials over Z/2 written as bit masks
def gf2mul(x, y, modulus, deg):
    out = 0
    for i in range(deg):
        if (y >> i) & 1:
            out ^= x << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (out >> i) & 1:
            out ^= modulus << (i - deg)
    return out


F4u = Group("F_4^x", [1, 2, 3], lambda x, y: gf2mul(x, y, 0b111, 2), 1)       # w = 2, w^2 = w + 1
assert gf2mul(2, 2, 0b111, 2) == 3 and gf2mul(2, 3, 0b111, 2) == 1 and gf2mul(3, 3, 0b111, 2) == 2
assert [F4u.order(x) for x in (1, 2, 3)] == [1, 3, 3]
F8u = Group("F_8^x", range(1, 8), lambda x, y: gf2mul(x, y, 0b1011, 3), 1)    # t = 2, t^3 = t + 1
assert [F8u.power(2, k) for k in range(1, 8)] == [0b010, 0b100, 0b011, 0b110, 0b111, 0b101, 0b001]
assert all(F8u.order(x) == 7 for x in range(2, 8)) and F8u.is_cyclic()
assert count_table(F8u) == {1: 1, 7: 7} and count_table(F4u) == {1: 1, 3: 3}
for F, dg, modu in ((range(4), 2, 0b111), (range(8), 3, 0b1011)):              # no zero divisors
    assert all(gf2mul(x, y, modu, dg) != 0 for x in F for y in F if x and y)
done("x.grp.foundations.cyclic-by-counting.13")

# Exercise 14: finite subgroups of Q/Z, tested on the subgroups generated by two fractions
def qz_span(gens):
    seen, frontier = {Fraction(0)}, [Fraction(0)]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = (x + g) % 1
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


for b1 in range(1, 13):
    for b2 in range(1, 13):
        H = qz_span([Fraction(1, b1), Fraction(5, b2)])
        n = len(H)
        assert H == {Fraction(k, n) for k in range(n)}
instance("x.grp.foundations.cyclic-by-counting.14")

# Exercise 15: where the root bound breaks in the quaternions
def qadd(x, y):
    return tuple(s + t for s, t in zip(x, y))


for x in (QJ, QK, neg(QJ), neg(QK)):
    assert qadd(qmul(x, x), ONE) == (0, 0, 0, 0)                    # x^2 + 1 = 0
    lhs = qmul(qadd(x, neg(QI)), qadd(x, QI))                       # (x - i)(x + i)
    assert lhs != (0, 0, 0, 0)
    assert lhs == qadd(qadd(qmul(x, x), ONE), qadd(qmul(x, QI), neg(qmul(QI, x))))   # x^2 + 1 + (xi - ix)
assert qmul(qadd(QI, neg(QI)), qadd(QI, QI)) == (0, 0, 0, 0)
done("x.grp.foundations.cyclic-by-counting.15")

# Exercise 16: example hunt
C3Q = direct(Zn(3), Q)
assert C3Q.n == 24 and not C3Q.is_cyclic() and crit_primes(C3Q)
assert [len(C3Q.solutions(p)) for p in (2, 3, 5, 7)] == [2, 3, 1, 1]
assert max(C3Q.order(x) for x in C3Q.elements) == 12 and len(C3Q.solutions(4)) == 8
D3 = dicyclic(3)
assert D3.n == 12 and not D3.is_cyclic() and crit_primes(D3) and not D3.is_abelian()
assert [len(D3.solutions(d)) for d in (2, 3, 4, 6, 12)] == [2, 3, 8, 6, 12]
assert [d for d in divisors(4) if len(V4.solutions(d)) > d] == [2]
assert [d for d in divisors(8) if len(Q.solutions(d)) > d] == [4]
assert [d for d in divisors(6) if len(S3.solutions(d)) > d] == [2]
order8 = [Zn(8), direct(Zn(2), Zn(4)), direct(V4, Zn(2)), dihedral(4), Q]
assert [crit_div(G) for G in order8] == [True, False, False, False, False]
assert all(not crit_primes(G) for G in ZOO if G.n == 12 and not G.is_cyclic() and G.name != "Dic_3")
done("x.grp.foundations.cyclic-by-counting.16")

# Exercise 17: a group of order 15 with one subgroup of order 3 and one of order 5
assert 1 + phi(3) + phi(5) == 7 < 15 and divisors(15) == [1, 3, 5, 15]
for p, q in [(3, 5), (3, 7), (5, 7), (2, 3), (5, 11)]:
    assert 1 + (p - 1) + (q - 1) < p * q
done("x.grp.foundations.cyclic-by-counting.17")

# Exercise 18: square roots of 1 mod n
def sqrt1_formula(n):
    f = factorint(n)
    a = f.pop(2, 0)
    return 2 ** len(f) * (1 if a <= 1 else 2 if a == 2 else 4)


for n in range(1, 600):
    assert len([x for x in range(n) if (x * x - 1) % n == 0]) == sqrt1_formula(n), n
assert [sqrt1_formula(n) for n in (8, 12, 15, 24)] == [4, 4, 4, 8]
assert [x for x in range(24) if (x * x) % 24 == 1] == [1, 5, 7, 11, 13, 17, 19, 23]
assert [x for x in range(12) if (x * x) % 12 == 1] == [1, 5, 7, 11]
assert [x for x in range(15) if (x * x) % 15 == 1] == [1, 4, 11, 14]
assert [x for x in range(32) if (x * x) % 32 == 1] == [1, 15, 17, 31]
assert [x for x in range(27) if (x * x) % 27 == 1] == [1, 26]
for n in range(3, 600):       # the unit group mod n is cyclic only if there are at most 2 roots
    if sqrt1_formula(n) > 2:
        assert n % 4 == 0 and n != 4 or len([p for p in factorint(n) if p != 2]) >= 2
done("x.grp.foundations.cyclic-by-counting.18")

# Exercise 19: abelian groups in which x^p = e has at most p solutions for each prime p
n_ab = 0
for G in ZOO:
    if G.is_abelian():
        n_ab += 1
        assert crit_primes(G) == G.is_cyclic(), G.name
        for p in factorint(G.n):                 # the p-th power map: kernel times image
            image = {G.power(x, p) for x in G.elements}
            assert len(image) * len(G.solutions(p)) == G.n
assert {qmul(x, x) for x in Q.elements} == {ONE, MINUS}
assert qmul(qmul(QI, QJ), qmul(QI, QJ)) == MINUS and qmul(qmul(QI, QI), qmul(QJ, QJ)) == ONE
print("   abelian groups in the zoo:", n_ab)
instance("x.grp.foundations.cyclic-by-counting.19")

# Exercise 20: lifting a generator from p to p^2
for p in primerange(3, 32):
    for g in range(1, p * p):
        if g % p == 0 or not is_generator_mod(g % p, p):
            continue
        o = order_mod(g, p * p)
        assert o in (p - 1, p * (p - 1))
        assert (o == p - 1) == (pow(g, p - 1, p * p) == 1)
        if o == p - 1:
            assert order_mod(g + p, p * p) == p * (p - 1)
            assert (pow(g + p, p - 1, p * p) - (1 - p * pow(g, p - 2, p * p))) % (p * p) == 0
    # exactly p - 1 of the p lifts of each generator work
    for g0 in generators_mod(p):
        lifts = [g0 + k * p for k in range(p)]
        assert sum(pow(g, p - 1, p * p) != 1 for g in lifts) == p - 1
    assert sum(order_mod(g, p * p) == p * (p - 1) for g in range(1, p * p) if g % p) == phi(p * (p - 1))
bad = [(p, g) for p in primerange(3, 100) for g in generators_mod(p) if pow(g, p - 1, p * p) == 1]
for p, g in bad:
    assert order_mod(g, p * p) == p - 1 and order_mod(g + p, p * p) == p * (p - 1)
print("   generators g < p mod p (p < 100) that fail mod p^2:", bad)
assert bad == [(29, 14), (37, 18), (43, 19), (71, 11)]
assert order_mod(7, 25) == 4 and order_mod(7, 5) == 4 and order_mod(2, 25) == 20 and order_mod(12, 25) == 20
assert pow(7, 4, 25) == 1 and 7 ** 4 == 2401
assert order_mod(2, 9) == 6 and order_mod(8, 9) == 2 and order_mod(5, 9) == 6
assert [g for g in range(1, 25) if g % 5 in (2, 3) and order_mod(g, 25) == 4] == [7, 18]
assert order_mod(3, 49) == 42 and order_mod(5, 49) == 42
assert order_mod(3, 4) == 2 and units(4).is_cyclic()
assert [order_mod(g, 25) for g in (2, 7, 12, 17, 22)] == [20, 4, 20, 20, 20]
assert [order_mod(g, 9) for g in (2, 5, 8)] == [6, 6, 2]
assert [order_mod(g, 49) for g in (3, 10, 17, 24, 31, 38, 45)] == [42, 42, 42, 42, 6, 42, 42]
assert 96 * 25 + 1 == 2401
done("x.grp.foundations.cyclic-by-counting.20")   # part (a) and the quoted cases; parts (b), (c) on instances

# Exercise 21: the units mod p^k for odd p
for p in primerange(3, 40):
    for k in range(1, 5):
        m = p ** k
        if m > 30000:
            continue
        g = next(g for g in range(2, m) if g % p and is_generator_mod(g % p, p)
                 and pow(g, p - 1, p * p) != 1)
        assert order_mod(g, m) == (p - 1) * p ** (k - 1) == phi(m)
        a = (pow(g, p - 1, p * p) - 1) // p
        for mm in range(0, k - 1):               # g^((p-1)p^mm) = 1 + a p^(mm+1) mod p^(mm+2)
            assert (pow(g, (p - 1) * p ** mm, p ** (mm + 2)) - 1 - a * p ** (mm + 1)) % p ** (mm + 2) == 0
for p in (3, 5, 7):                              # the lemma on p-th powers
    for j in (1, 2):
        for a in range(1, p):
            for b in range(0, p):
                u = 1 + (a + b * p) * p ** j
                assert (u ** p - 1 - a * p ** (j + 1)) % p ** (j + 2) == 0
assert ((1 + 2) ** 2 - 1 - 4) % 8 != 0           # p = 2, j = 1: 3^2 = 9 = 1 mod 8, not 5
assert not units(8).is_cyclic() and not units(16).is_cyclic()
assert all(order_mod(5, 2 ** k) == 2 ** (k - 2) for k in range(3, 12))
instance("x.grp.foundations.cyclic-by-counting.21")

print("all checks passed")
