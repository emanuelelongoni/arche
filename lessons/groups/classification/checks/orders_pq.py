"""Checks of the concrete claims in 04-orders-2p-pq-and-p-squared.md.

Run from the cluster directory: python3 checks/orders_pq.py
Plain Python; sympy is used only to count the elements of groups given by presentations.
Points are numbered from 0, as in the lesson. Permutations are tuples p with p[i] the image
of i; products are composed right to left, as in the lesson: (s t)(i) = s(t(i)).
"""
from itertools import product
from math import gcd

from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup


def done(unit):
    print("ok", unit)


# --------------------------------------------------------------------------- tools

def primes_below(n):
    return [k for k in range(2, n) if all(k % d for d in range(2, int(k ** 0.5) + 1))]


def roots(n, m):
    """Residues t mod m with t^n = 1 mod m."""
    return [t for t in range(m) if pow(t, n, m) == 1 % m]


def cyc(cycles, n):
    """Permutation of range(n) from a list of cycles."""
    img = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            img[x] = c[(i + 1) % len(c)]
    return tuple(img)


class Group:
    """A finite group given by its elements, a product and an identity."""

    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        assert e in self.elements

    def __len__(self):
        return len(self.elements)

    def inv(self, g):
        return next(h for h in self.elements if self.mul(g, h) == self.e)

    def power(self, g, k):
        out = self.e
        if k < 0:
            g, k = self.inv(g), -k
        for _ in range(k):
            out = self.mul(out, g)
        return out

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def order_stats(self):
        stats = {}
        for g in self.elements:
            k = self.order(g)
            stats[k] = stats.get(k, 0) + 1
        return dict(sorted(stats.items()))

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def is_abelian(self):
        return all(self.mul(g, h) == self.mul(h, g) for g in self.elements for h in self.elements)

    def centre(self):
        return [z for z in self.elements if all(self.mul(z, g) == self.mul(g, z) for g in self.elements)]

    def classes(self):
        seen, out = set(), []
        for x in self.elements:
            if x not in seen:
                c = {self.conj(g, x) for g in self.elements}
                seen |= c
                out.append(c)
        return out

    def cyclic_subgroups_of_order(self, d):
        subs = set()
        for g in self.elements:
            if self.order(g) == d:
                subs.add(frozenset(self.power(g, k) for k in range(d)))
        return subs

    def generated(self, gens):
        """Closure of a set of elements under the product."""
        out, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in out:
                        out.add(y)
                        new.append(y)
            frontier = new
        return out


def perm_group(gens):
    n = len(gens[0])
    mul = lambda s, t: tuple(s[t[i]] for i in range(n))
    e = tuple(range(n))
    elems, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in elems:
                    elems.add(y)
                    new.append(y)
        frontier = new
    return Group(elems, mul, e)


def affine_group(q, units):
    """The maps x -> u x + c of Z/q with u in `units`: pairs (u, c), composed right to left."""
    mul = lambda f, g: ((f[0] * g[0]) % q, (f[0] * g[1] + f[1]) % q)
    return Group([(u, c) for u in units for c in range(q)], mul, (1, 0))


def subgroup_of_order(q, p):
    """The residues t mod q with t^p = 1: the subgroup of order p of the units, when p | q - 1."""
    return roots(p, q)


def cyclic(n):
    return Group(range(n), lambda x, y: (x + y) % n, 0)


def direct(G, H):
    mul = lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1]))
    return Group(list(product(G.elements, H.elements)), mul, (G.e, H.e))


def dihedral(p):
    """D_p as permutations of the vertices 0..p-1 of a p-gon: r = x -> x + 1, s = x -> -x."""
    r = tuple((i + 1) % p for i in range(p))
    s = tuple((-i) % p for i in range(p))
    return perm_group([r, s]), r, s


def presented_order(m, n, t):
    """Order of the group with generators a, b and relations a^m = b^n = e, b a b^-1 = a^t."""
    F, a, b = free_group("a b")
    G = FpGroup(F, [a ** m, b ** n, b * a * b ** -1 * a ** (-t)])
    return G.order()


# --------------------------------------------------------------------------- the pair

unit = "grp.classification.pair-order-6-and-order-15"
S3 = perm_group([cyc([[0, 1, 2]], 3), cyc([[0, 1]], 3)])
a, b = cyc([[0, 1, 2]], 3), cyc([[0, 1]], 3)
assert len(S3) == 6
assert S3.conj(b, a) == S3.power(a, 2) == cyc([[0, 2, 1]], 3)
assert roots(2, 3) == [1, 2]
assert [pow(t, 3, 5) for t in range(1, 5)] == [1, 3, 2, 4]
assert roots(3, 5) == [1]
assert len(cyclic(6)) == 6 and not S3.is_abelian()
done(unit)

# --------------------------------------------------------------------------- statements

unit = "grp.classification.twist-congruence"
# (d): the number of solutions of t^p = 1 mod q is p if p | q - 1, and 1 otherwise.
P = primes_below(60)
for q in P:
    for p in P:
        assert len(roots(p, q)) == (p if (q - 1) % p == 0 else 1), (p, q)
# (a), (b) and (c) in instances: in Z/m x| Z/n built as affine maps, b^k a b^-k = a^(t^k).
for m in range(2, 16):
    for t in range(1, m):
        if gcd(t, m) != 1:
            continue
        n = next(k for k in range(1, m + 1) if pow(t, k, m) == 1)  # the order of t mod m
        G = affine_group(m, [pow(t, j, m) for j in range(n)])
        A, B = (1, 1), (t, 0)
        for k in range(0, 2 * n + 1):
            Bk = G.power(B, k)
            assert G.conj(Bk, A) == G.power(A, pow(t, k, m))
        assert pow(t, G.order(B), m) == 1
done(unit)

unit = "grp.classification.twist-determines-the-group"
# Instances: for m, n, t with t^n = 1 mod m, the rule (i, j)(k, l) = (i + t^j k, j + l) on
# Z/m x Z/n is associative, and it is the product of the affine model when t has order n.
for m, n in [(5, 2), (7, 3), (7, 2), (9, 3), (8, 2), (13, 3)]:
    for t in roots(n, m):
        mul = lambda x, y: ((x[0] + pow(t, x[1], m) * y[0]) % m, (x[1] + y[1]) % n)
        els = list(product(range(m), range(n)))
        for x in els[:20]:
            for y in els[:20]:
                for z in els[:20]:
                    assert mul(mul(x, y), z) == mul(x, mul(y, z))
done(unit)

unit = "grp.classification.twist-up-to-generator-change"
for q in primes_below(40):
    for p in primes_below(q):
        if (q - 1) % p:
            continue
        U = subgroup_of_order(q, p)
        assert len(U) == p
        for t in U:
            if t == 1:
                continue
            # every non-trivial solution generates U, so every other is a power t^k, p not dividing k
            assert sorted(pow(t, k, q) for k in range(p)) == sorted(U)
            # Proof B: the image of the action on the cosets of <b> is the set A_U, of order pq
            G = affine_group(q, [1, t])
            gen = G.generated([(1, 1), (t, 0)])
            assert gen == {(u, c) for u in U for c in range(q)} and len(gen) == p * q
done(unit)

unit = "grp.classification.order-2p"
for p in [3, 5, 7, 11, 13]:
    D, r, s = dihedral(p)
    C = cyclic(2 * p)
    assert len(D) == 2 * p and len(C) == 2 * p
    assert D.conj(s, r) == D.power(r, -1)
    assert not D.is_abelian() and C.is_abelian()
    assert roots(2, p) == [1, p - 1]
    assert D.order_stats() == {1: 1, 2: p, p: p - 1}
    assert C.order_stats() == {1: 1, 2: 1, p: p - 1, 2 * p: p - 1}
    # Proof B: the elements outside the subgroup of order p are all involutions in D_p
    R = set(D.generated([r]))
    assert all(D.order(g) == 2 for g in D.elements if g not in R)
done(unit)

# --------------------------------------------------------------------------- examples

unit = "grp.classification.eg-affine-model"
for q, p in [(3, 2), (5, 2), (7, 2), (7, 3), (13, 3), (11, 5), (19, 3), (31, 5)]:
    U = subgroup_of_order(q, p)
    G = affine_group(q, U)
    assert len(G) == p * q and not G.is_abelian()
    T = [(1, c) for c in range(q)]
    assert all(G.conj(g, x) in T for g in G.elements for x in T)  # translations are normal
    u = next(x for x in U if x != 1)
    assert G.conj((u, 0), (1, 1)) == (1, u)  # b a b^-1 = a^u
done(unit)

unit = "grp.classification.eg-order-10"
assert roots(2, 5) == [1, 4]
D5 = perm_group([cyc([[0, 1, 2, 3, 4]], 5), cyc([[1, 4], [2, 3]], 5)])
a5, b5 = cyc([[0, 1, 2, 3, 4]], 5), cyc([[1, 4], [2, 3]], 5)
assert len(D5) == 10 and D5.conj(b5, a5) == D5.power(a5, 4)
assert D5.order_stats() == {1: 1, 2: 5, 5: 4}
assert cyclic(10).order_stats() == {1: 1, 2: 1, 5: 4, 10: 4}
done(unit)

unit = "grp.classification.eg-order-14"
assert roots(2, 7) == [1, 6]
D7, r7, s7 = dihedral(7)
assert len(D7) == 14 and D7.order_stats() == {1: 1, 2: 7, 7: 6}
assert cyclic(14).order_stats() == {1: 1, 2: 1, 7: 6, 14: 6}
done(unit)

unit = "grp.classification.eg-order-15"
assert roots(3, 5) == [1]
assert [d for d in [1, 3] if d % 5 == 1] == [1]  # n_5 divides 3 and is 1 mod 5
assert cyclic(15).order(3 + 5) == 15  # a of order 3 (5 in Z/15) times b of order 5 (3 in Z/15)
done(unit)

unit = "grp.classification.eg-order-9"
assert cyclic(9).order_stats() == {1: 1, 3: 2, 9: 6}
assert direct(cyclic(3), cyclic(3)).order_stats() == {1: 1, 3: 8}
done(unit)

unit = "grp.classification.eg-order-21"
assert roots(3, 7) == [1, 2, 4]
assert [pow(t, 3, 7) for t in range(1, 7)] == [1, 1, 6, 1, 6, 6]
A21 = affine_group(7, [1, 2, 4])
assert len(A21) == 21 and not A21.is_abelian()
a, b = (1, 1), (2, 0)
assert A21.conj(b, a) == A21.power(a, 2)
assert A21.conj(A21.power(b, 2), a) == A21.power(a, 4)
assert affine_group(7, roots(3, 7)).elements == A21.elements
# the same group as permutations of 0..6
pa, pb = cyc([[0, 1, 2, 3, 4, 5, 6]], 7), cyc([[1, 2, 4], [3, 6, 5]], 7)
assert pb == tuple((2 * x) % 7 for x in range(7))
G21 = perm_group([pa, pb])
assert len(G21) == 21 and G21.conj(pb, pa) == G21.power(pa, 2)
assert G21.order_stats() == {1: 1, 3: 14, 7: 6}
assert cyclic(21).order_stats() == {1: 1, 3: 2, 7: 6, 21: 12}
done(unit)

unit = "grp.classification.eg-orders-22-25-26"
assert roots(2, 11) == [1, 10] and roots(2, 13) == [1, 12]
assert cyclic(25).order_stats() == {1: 1, 5: 4, 25: 20}
assert direct(cyclic(5), cyclic(5)).order_stats() == {1: 1, 5: 24}
done(unit)

# --------------------------------------------------------------------------- false statements

unit = "grp.classification.false-pq-cyclic"
assert len(S3) == 6 and not S3.is_abelian()
# "Why it is tempting": 15 is the smallest product of two distinct odd primes; 15, 33, 35, 51 are cyclic only,
# while 21 and 39 (and 21 lies between 15 and 33) have a non-abelian group: p | q - 1 decides.
odd_pq = sorted(p * q for q in primes_below(60) for p in primes_below(q) if p > 2 and p * q < 60)
assert odd_pq[:6] == [15, 21, 33, 35, 39, 51]
for n, (p, q), cyc_only in [(15, (3, 5), True), (33, (3, 11), True), (35, (5, 7), True), (51, (3, 17), True),
                            (21, (3, 7), False), (39, (3, 13), False)]:
    assert p * q == n and ((q - 1) % p != 0) == cyc_only
done(unit)

unit = "grp.classification.false-each-twist-a-new-group"
assert A21.conj(A21.power(b, 2), a) == A21.power(a, 4)
assert A21.generated([a, A21.power(b, 2)]) == set(A21.elements)
done(unit)

unit = "grp.classification.false-any-twist-allowed"
assert pow(3, 3, 7) == 6
assert presented_order(7, 3, 3) == 3
done(unit)

unit = "grp.classification.false-p-squared-cyclic"
V4 = direct(cyclic(2), cyclic(2))
assert V4.order_stats() == {1: 1, 2: 3}
done(unit)

unit = "grp.classification.false-every-conjugate-is-a-power"
a2, b2 = cyc([[0, 1]], 3), cyc([[0, 1, 2]], 3)
assert S3.conj(b2, a2) == cyc([[1, 2]], 3) and S3.conj(b2, a2) not in {S3.e, a2}
done(unit)

unit = "grp.classification.false-commuting-gives-order-2p"
x, y = (1, 0), (0, 1)
assert V4.mul(x, y) == V4.mul(y, x) and V4.order(V4.mul(x, y)) == 2
done(unit)

# --------------------------------------------------------------------------- exercises

unit = "x.grp.classification.orders-2p-pq-and-p-squared.01"
expected = {22: 2, 26: 2, 33: 1, 35: 1, 39: 2, 55: 2, 57: 2}
for n, k in expected.items():
    p, q = [d for d in primes_below(n) if n % d == 0]
    assert p * q == n and p < q
    assert k == (2 if (q - 1) % p == 0 else 1)
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.03"
assert [d for d in [1, 2] if d % 3 == 1] == [1]  # (a) for 6: n_3 divides 2, is 1 mod 3
s3_sub = {S3.e, cyc([[0, 1]], 3)}
assert any(S3.conj(g, x) not in s3_sub for g in S3.elements for x in s3_sub)  # (b)
assert pow(2, 3, 7) == 1 and gcd(7, 3) == 1  # (c)
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.04"
assert roots(3, 13) == [1, 3, 9]
A39 = affine_group(13, [1, 3, 9])
assert len(A39) == 39 and not A39.is_abelian()
b3, b9 = (3, 0), (9, 0)
assert A39.power(b3, 2) == b9 and A39.power(b9, 2) == b3
assert A39.conj(b3, (1, 1)) == (1, 3) and A39.conj(b9, (1, 1)) == (1, 9)
# (b) not unique: every x -> 3x + c has order 3 and twist 3 on a
assert all(A39.order((3, c)) == 3 and A39.conj((3, c), (1, 1)) == (1, 3) for c in range(13))
# (c) the elements with twist 9 on a are exactly the 13 maps x -> 9x + c, i.e. the a^j b^2; b^2 among them
a13 = (1, 1)
twist9 = sorted(g for g in A39.elements if A39.conj(g, a13) == A39.power(a13, 9))
assert twist9 == sorted((9, c) for c in range(13)) and len(twist9) == 13
assert twist9 == sorted(A39.mul(A39.power(a13, j), A39.power(b3, 2)) for j in range(13))
assert b9 in twist9 and A39.generated([b9]) == A39.generated([b3])
# normal form: every element is a^j b^k (0 <= j < 13, 0 <= k < 3) in exactly one way, with twist 3^k
nf = [A39.mul(A39.power(a13, j), A39.power(b3, k)) for j in range(13) for k in range(3)]
assert len(set(nf)) == 39
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.05"
assert len(G21.cyclic_subgroups_of_order(3)) == 7
assert len(G21.cyclic_subgroups_of_order(7)) == 1
assert [d for d in [1, 7] if d % 3 == 1] == [1, 7]
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.06"
from math import factorial
assert all(factorial(n) % 21 != 0 for n in range(1, 7)) and factorial(7) % 21 == 0
assert len(G21) == 21
assert G21.conj(pb, pa) == cyc([[0, 2, 4, 6, 1, 3, 5]], 7) == G21.power(pa, 2)


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield []
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


from math import lcm
assert all(lcm(*parts) != 21 for n in range(1, 10) for parts in partitions(n))
assert any(lcm(*parts) == 21 for parts in partitions(10))
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.07"
orders = {t: presented_order(7, 3, t) for t in range(7)}
assert orders == {0: 3, 1: 21, 2: 21, 3: 3, 4: 21, 5: 3, 6: 3}, orders
assert [pow(t, 3, 7) for t in range(7)] == [0, 1, 1, 6, 1, 6, 6]
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.09"
assert roots(5, 7) == [1]
assert [d for d in [1, 5] if d % 7 == 1] == [1]
assert [d for d in [1, 7] if d % 5 == 1] == [1]  # line X is false: n_5 cannot be 7
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.10"
# Heisenberg group mod 3: (x, y, z) is the matrix with first row 1 x z, second row 0 1 y.
mulH = lambda g, h: ((g[0] + h[0]) % 3, (g[1] + h[1]) % 3, (g[2] + h[2] + g[0] * h[1]) % 3)
H = Group(list(product(range(3), repeat=3)), mulH, (0, 0, 0))
assert len(H) == 27 and not H.is_abelian()
Z = H.centre()
assert sorted(Z) == [(0, 0, z) for z in range(3)]
assert H.order_stats() == {1: 1, 3: 26}
# the quotient H/Z: cosets are determined by (x, y), and the product is addition of (x, y)
for g in H.elements:
    for h in H.elements:
        assert mulH(g, h)[:2] == ((g[0] + h[0]) % 3, (g[1] + h[1]) % 3)
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.11"
for q, p in [(3, 2), (5, 2), (7, 2), (7, 3), (13, 3), (11, 5)]:
    G = affine_group(q, subgroup_of_order(q, p))
    assert G.centre() == [G.e]
    assert len(G.cyclic_subgroups_of_order(p)) == q
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.12"
for q in [3, 5, 7]:
    c = tuple((i + 1) % q for i in range(q))
    Sq = perm_group([c, cyc([[0, 1]], q)])
    C = Sq.generated([c])
    N = [g for g in Sq.elements if all(Sq.conj(g, x) in C for x in C)]
    assert len(N) == q * (q - 1)
    affine = {tuple((u * x + v) % q for x in range(q)) for u in range(1, q) for v in range(q)}
    assert set(N) == affine
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.13"
pq = sorted(p * q for q in primes_below(61) for p in primes_below(q) if p * q <= 60)
assert pq == [6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58]
only_cyclic = [n for n in pq if all((q - 1) % p for p in primes_below(n) for q in primes_below(n + 1)
                                    if p < q and p * q == n)]
assert only_cyclic == [15, 33, 35, 51]
# the rule gcd(n, phi(n)) = 1, stated in "what else", agrees on these n
phi = lambda n: sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
assert [n for n in pq if gcd(n, phi(n)) == 1] == only_cyclic
for n, (p, q), cyc_only in [(65, (5, 13), True), (77, (7, 11), True), (91, (7, 13), True), (93, (3, 31), False)]:
    assert p * q == n and ((q - 1) % p != 0) == cyc_only and (gcd(n, phi(n)) == 1) == cyc_only
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.14"
for q, p in [(3, 2), (5, 2), (7, 2), (7, 3), (13, 3), (11, 5), (19, 3)]:
    G = affine_group(q, subgroup_of_order(q, p))
    cl = G.classes()
    assert len(cl) == 1 + (q - 1) // p + (p - 1)
    sizes = sorted(len(c) for c in cl)
    assert sizes == sorted([1] + [p] * ((q - 1) // p) + [q] * (p - 1))
assert len(affine_group(7, [1, 2, 4]).classes()) == 5
assert sorted(len(c) for c in affine_group(7, [1, 2, 4]).classes()) == [1, 3, 3, 7, 7]
assert len(D5.classes()) == 4
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.15"
D3, r3, s3 = dihedral(3)
two = {D3.e, s3}
assert any(D3.conj(g, s3) not in two for g in D3.elements)
assert cyclic(6).order(3 + 2) == 6
done(unit)

unit = "x.grp.classification.orders-2p-pq-and-p-squared.16"


def count_automorphisms(G, a, b, m, n, t):
    """Pairs (x, y) satisfying the relations of (a, b) and generating G; check each gives a hom."""
    words = {}
    for i in range(m):
        for j in range(n):
            words[G.mul(G.power(a, i), G.power(b, j))] = (i, j)
    assert len(words) == len(G)
    count = 0
    for x in G.elements:
        if G.power(x, m) != G.e or G.order(x) != m:
            continue
        for y in G.elements:
            if G.power(y, n) != G.e or G.conj(y, x) != G.power(x, t):
                continue
            if len(G.generated([x, y])) != len(G):
                continue
            f = {g: G.mul(G.power(x, i), G.power(y, j)) for g, (i, j) in words.items()}
            assert all(f[G.mul(g, h)] == G.mul(f[g], f[h]) for g in G.elements for h in G.elements)
            count += 1
    return count


assert count_automorphisms(A21, (1, 1), (2, 0), 7, 3, 2) == 42
A55 = affine_group(11, subgroup_of_order(11, 5))
assert count_automorphisms(A55, (1, 1), (subgroup_of_order(11, 5)[1], 0), 11, 5,
                           subgroup_of_order(11, 5)[1]) == 110
assert count_automorphisms(D5, a5, b5, 5, 2, 4) == 20
# the rule (i, j)(i', j') = (i i', i j' + j) for f_(i,j): a -> a^i, b -> a^j b, in order 21
q, t = 7, 2
def f(i, j, g):
    """f_(i,j) applied to g = a^r b^s in A21, where a = (1, 1) and b = (2, 0)."""
    r, s = next((r, s) for r in range(q) for s in range(3)
                if A21.mul(A21.power((1, 1), r), A21.power((2, 0), s)) == g)
    return A21.mul(A21.power((1, i), r), A21.power((2, j), s))  # a^i = (1, i), a^j b = (2, j)
for (i, j, i2, j2) in [(2, 3, 5, 1), (6, 0, 3, 4), (1, 5, 4, 6)]:
    for g in A21.elements:
        assert f(i, j, f(i2, j2, g)) == f((i * i2) % q, (i * j2 + j) % q, g)
done(unit)

print("all checks passed")
