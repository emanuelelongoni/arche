"""Checks for lessons/techniques/compute-with-central-commutators.md.

Plain Python with assert. Every finite group is built concretely (permutations,
quaternions, triples with the Heisenberg product, pairs with a twisted product,
unitriangular matrices) and every identity is tested by running through elements.
Convention, as in the lesson: [x, y] = x y x^-1 y^-1.
Prints one line per unit (or opening problem / comparison) checked.
"""

from itertools import product
from math import gcd

# ---------------------------------------------------------------------------
# A small toolkit for finite groups given by a list of hashable elements.


class Group:
    def __init__(self, name, elements, mul, e, inv=None):
        self.name = name
        self.el = list(elements)
        self.mul = mul
        self.e = e
        if inv is None:
            table = {}
            for x in self.el:
                for y in self.el:
                    if mul(x, y) == e:
                        table[x] = y
                        break
            inv = table.__getitem__
        self.inv = inv
        assert len(set(self.el)) == len(self.el)

    def __len__(self):
        return len(self.el)

    def pw(self, x, n):
        if n < 0:
            x, n = self.inv(x), -n
        r, b = self.e, x
        while n:
            if n & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            n >>= 1
        return r

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y = self.mul(y, x)
            k += 1
        return k

    def comm(self, x, y):  # [x, y] = x y x^-1 y^-1
        m = self.mul
        return m(m(x, y), m(self.inv(x), self.inv(y)))

    def comm_other(self, x, y):  # x^-1 y^-1 x y, the other convention
        m = self.mul
        return m(m(self.inv(x), self.inv(y)), m(x, y))

    def centre(self):
        return [z for z in self.el if all(self.mul(z, g) == self.mul(g, z) for g in self.el)]

    def generated(self, gens):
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
        return S

    def commutators(self):
        return {self.comm(x, y) for x in self.el for y in self.el}

    def derived(self):
        return self.generated(self.commutators())

    def exponent(self):
        r = 1
        for x in self.el:
            o = self.order(x)
            r = r * o // gcd(r, o)
        return r

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.el for y in self.el)

    def class_at_most_two(self):
        Z = set(self.centre())
        return self.commutators() <= Z

    def is_endo(self, f):
        return all(f(self.mul(x, y)) == self.mul(f(x), f(y)) for x in self.el for y in self.el)

    def conj_class(self, x):
        return {self.mul(self.mul(g, x), self.inv(g)) for g in self.el}

    def is_subgroup(self, S):
        S = set(S)
        return self.e in S and all(self.mul(x, self.inv(y)) in S for x in S for y in S)

    def second_centre(self):
        Z = set(self.centre())
        return [x for x in self.el if all(self.comm(x, g) in Z for g in self.el)]


def perm_mul(s, t):  # (s t)(i) = s(t(i)), right to left
    return tuple(s[t[i]] for i in range(len(t)))


def perm_inv(s):
    r = [0] * len(s)
    for i, j in enumerate(s):
        r[j] = i
    return tuple(r)


def cyc(n, *cycles):  # cycles on points 1..n
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def perm_group(name, n, gens):
    e = tuple(range(n))
    tmp = Group(name, [e], perm_mul, e, perm_inv)
    els = tmp.generated(gens)
    return Group(name, sorted(els), perm_mul, e, perm_inv)


def heis(n):  # (a, b, z) <-> [[1, a, z], [0, 1, b], [0, 0, 1]] over Z/n
    els = [(a, b, z) for a in range(n) for b in range(n) for z in range(n)]
    mul = lambda x, y: ((x[0] + y[0]) % n, (x[1] + y[1]) % n, (x[2] + y[2] + x[0] * y[1]) % n)
    inv = lambda x: ((-x[0]) % n, (-x[1]) % n, (-x[2] + x[0] * x[1]) % n)
    return Group(f"U3(Z/{n})", els, mul, (0, 0, 0), inv)


def cyclic(n):
    return Group(f"C{n}", range(n), lambda x, y: (x + y) % n, 0, lambda x: (-x) % n)


def direct(G, H):
    els = [(g, h) for g in G.el for h in H.el]
    mul = lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1]))
    inv = lambda x: (G.inv(x[0]), H.inv(x[1]))
    return Group(f"{G.name}x{H.name}", els, mul, (G.e, H.e), inv)


def metacyclic_p3(p):  # C_{p^2} x| C_p with y acting by u -> (1+p)u
    q = p * p
    els = [(u, k) for u in range(q) for k in range(p)]
    mul = lambda x, y: ((x[0] + pow(1 + p, x[1], q) * y[0]) % q, (x[1] + y[1]) % p)
    return Group(f"M({p}^3)", els, mul, (0, 0))


def quat_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, MINUS = (1, 0, 0, 0), (-1, 0, 0, 0)
QI, QJ, QK = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
Q8 = Group("Q8", [tuple(s * v for v in u) for u in (ONE, QI, QJ, QK) for s in (1, -1)],
           quat_mul, ONE, lambda x: (x[0], -x[1], -x[2], -x[3]))

S3 = perm_group("S3", 3, [cyc(3, (1, 2)), cyc(3, (1, 2, 3))])
S4 = perm_group("S4", 4, [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))])
A4 = perm_group("A4", 4, [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
R4, S4REF = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = perm_group("D4", 4, [R4, S4REF])
R8, S8REF = cyc(8, (1, 2, 3, 4, 5, 6, 7, 8)), cyc(8, (2, 8), (3, 7), (4, 6))
D8 = perm_group("D8", 8, [R8, S8REF])
D5 = perm_group("D5", 5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4))])


def dic3():  # a^k x^s, a^6 = e, x^2 = a^3, x a x^-1 = a^-1
    def mul(u, v):
        k, s = u
        l, t = v
        if s == 0:
            return ((k + l) % 6, t)
        k2 = (k - l) % 6
        return (k2, 1) if t == 0 else ((k2 + 3) % 6, 0)
    return Group("Dic3", [(k, s) for k in range(6) for s in range(2)], mul, (0, 0))


DIC3 = dic3()


def c3_by_c8():  # C_3 x| C_8, generator of C_8 inverting C_3
    mul = lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 3, (x[1] + y[1]) % 8)
    return Group("C3:C8", [(u, k) for u in range(3) for k in range(8)], mul, (0, 0))


def mat_mul(A, B, q):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % q for j in range(n)) for i in range(n))


def mat_id(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mat_pw(A, k, q):
    R = mat_id(len(A))
    for _ in range(k):
        R = mat_mul(R, A, q)
    return R


def mat_order(A, q):
    k, B = 1, A
    while B != mat_id(len(A)):
        B = mat_mul(B, A, q)
        k += 1
    return k


def unitriangular(n, q):
    pos = [(i, j) for i in range(n) for j in range(i + 1, n)]
    els = []
    for vals in product(range(q), repeat=len(pos)):
        M = [[int(i == j) for j in range(n)] for i in range(n)]
        for (i, j), v in zip(pos, vals):
            M[i][j] = v
        els.append(tuple(tuple(r) for r in M))
    def inv(A):  # (I + N)^-1 = I - N + N^2 - ... for N strictly upper triangular
        N = tuple(tuple((A[i][j] - int(i == j)) % q for j in range(n)) for i in range(n))
        R, P, sign = mat_id(n), mat_id(n), 1
        for _ in range(n - 1):
            P, sign = mat_mul(P, N, q), -sign
            R = tuple(tuple((R[i][j] + sign * P[i][j]) % q for j in range(n)) for i in range(n))
        return R
    return Group(f"U{n}(F{q})", els, lambda A, B: mat_mul(A, B, q), mat_id(n), inv)


def line(uid, text):
    print(f"{uid}: {text}")


def power_of_product_formula(G, x, y, n):
    """(xy)^n == x^n y^n [y,x]^(n(n-1)/2) ?"""
    lhs = G.pw(G.mul(x, y), n)
    rhs = G.mul(G.mul(G.pw(x, n), G.pw(y, n)), G.pw(G.comm(y, x), n * (n - 1) // 2))
    return lhs == rhs


def order_stats(G):
    stats = {}
    for x in G.el:
        o = G.order(x)
        stats[o] = stats.get(o, 0) + 1
    return stats


# ---------------------------------------------------------------------------
# The move: the rules, on every class-2 group used in the lesson.

HEIS = {n: heis(n) for n in (2, 3, 4, 5, 7)}
H9 = heis(9)
M27, M125 = metacyclic_p3(3), metacyclic_p3(5)
C2D4 = direct(cyclic(2), D4)
H3C9 = direct(HEIS[3], cyclic(9))
H3C3 = direct(HEIS[3], cyclic(3))
CLASS_TWO = [D4, Q8, HEIS[2], HEIS[3], HEIS[4], HEIS[5], M27, C2D4, H3C9, H3C3]

for G in CLASS_TWO:
    assert G.class_at_most_two() and not G.is_abelian(), G.name
    for x in G.el:
        for y in G.el:
            c = G.comm(x, y)
            # the two conventions give the same element when commutators are central
            assert G.comm_other(x, y) == c
            # exchange rule
            assert G.mul(x, y) == G.mul(c, G.mul(y, x))
    els = G.el if len(G) <= 125 else G.el[::7]
    for x, y, z in product(els[:25], els[:25], els[:25]):
        assert G.comm(G.mul(x, y), z) == G.mul(G.comm(x, z), G.comm(y, z))
        assert G.comm(x, G.mul(y, z)) == G.mul(G.comm(x, y), G.comm(x, z))
    for x, y in product(els[:30], els[:30]):
        for m in range(-3, 5):
            for n in range(-3, 5):
                assert G.comm(G.pw(x, m), G.pw(y, n)) == G.pw(G.comm(x, y), m * n)
            assert power_of_product_formula(G, x, y, m)
line("the move", "rules checked on " + ", ".join(G.name for G in CLASS_TWO))

# ---------------------------------------------------------------------------
# Problem 1: p odd, groups of order p^3: {x : x^p = e} is a subgroup.

for p in (3, 5):
    groups = [HEIS[p], metacyclic_p3(p)]
    abelian = [cyclic(p ** 3), direct(cyclic(p * p), cyclic(p)),
               direct(direct(cyclic(p), cyclic(p)), cyclic(p))]
    for G in groups:
        Z = G.centre()
        assert len(Z) == p and set(G.derived()) == set(Z)
        assert G.is_endo(lambda x: G.pw(x, p))
    omega = [sum(1 for x in G.el if G.pw(x, p) == G.e) for G in groups + abelian]
    assert omega == [p ** 3, p ** 2, p, p ** 2, p ** 3], omega
    counts = [sum(1 for x in G.el if G.order(x) == p) for G in groups + abelian]
    assert counts == [p ** 3 - 1, p * p - 1, p - 1, p * p - 1, p ** 3 - 1], counts
    for G in groups + abelian:
        assert G.is_subgroup([x for x in G.el if G.pw(x, p) == G.e])
D4_OMEGA = [x for x in D4.el if D4.pw(x, 2) == D4.e]
assert len(D4_OMEGA) == 6 and not D4.is_subgroup(D4_OMEGA)
Q8_OMEGA = [x for x in Q8.el if Q8.pw(x, 2) == Q8.e]
assert sorted(Q8_OMEGA) == sorted([ONE, MINUS]) and Q8.is_subgroup(Q8_OMEGA)
assert not D4.is_endo(lambda x: D4.pw(x, 2)) and not Q8.is_endo(lambda x: Q8.pw(x, 2))
line("problem 1", "order 27 and 125: Omega_1 is a subgroup, counts p^3-1, p^2-1 (non-abelian), p-1, p^2-1, p^3-1 (abelian); D4 has 6 solutions of x^2=e, not a subgroup; Q8 has 2")

# ---------------------------------------------------------------------------
# Problem 2: U3(F_p), X = (1,0,0), Y = (0,1,0); (XY)^k = X^k Y^k ?

for p in (2, 3, 5, 7):
    G = HEIS[p]
    # the triples model the matrices
    for x in G.el:
        for y in G.el:
            mx = ((1, x[0], x[2]), (0, 1, x[1]), (0, 0, 1))
            my = ((1, y[0], y[2]), (0, 1, y[1]), (0, 0, 1))
            xy = G.mul(x, y)
            assert mat_mul(mx, my, p) == ((1, xy[0], xy[2]), (0, 1, xy[1]), (0, 0, 1))
    X, Y = (1, 0, 0), (0, 1, 0)
    assert G.comm(Y, X) == (0, 0, (-1) % p)
    for k in range(-40, 41):
        ok = G.pw(G.mul(X, Y), k) == G.mul(G.pw(X, k), G.pw(Y, k))
        pred = (k % p in (0, 1)) if p > 2 else (k % 4 in (0, 1))
        assert ok == pred, (p, k)
line("problem 2", "triples model U3(F_p) for p = 2, 3, 5, 7; (XY)^k = X^k Y^k iff k = 0, 1 mod p (p odd), mod 4 (p = 2), for -40 <= k <= 40")

# ---------------------------------------------------------------------------
# Problem 3: class at most 2, coprime orders commute; S3 is a witness that it needs the hypothesis.

H4C24 = direct(HEIS[4], cyclic(24))
for G in CLASS_TWO + [H4C24]:
    assert G.class_at_most_two()
    els = G.el if len(G) <= 250 else G.el[::5]
    for x in els:
        for y in els:
            if gcd(G.order(x), G.order(y)) == 1:
                assert G.mul(x, y) == G.mul(y, x)
a, b = cyc(3, (1, 2)), cyc(3, (1, 2, 3))
assert S3.order(a) == 2 and S3.order(b) == 3 and S3.mul(a, b) != S3.mul(b, a)
line("problem 3", "coprime orders commute in eleven groups of class 2; (1 2) and (1 2 3) do not commute in S3")

# ---------------------------------------------------------------------------
# Worked instances

uid = "tech.compute-with-central-commutators.eg-heisenberg-exponent"
for p in (2, 3, 5, 7):
    G = HEIS[p]
    assert set(G.centre()) == {(0, 0, z) for z in range(p)} == set(G.derived())
    for x in G.el:
        for n in range(-6, 12):
            a_, b_, z_ = x
            assert G.pw(x, n) == ((n * a_) % p, (n * b_) % p, (n * z_ + a_ * b_ * (n * (n - 1) // 2)) % p)
    assert G.exponent() == (p if p > 2 else 4)
st = order_stats(HEIS[2])
assert st == {1: 1, 2: 5, 4: 2} == order_stats(D4)
X, Y = (1, 0, 0), (0, 1, 0)
assert HEIS[2].order(X) == HEIS[2].order(Y) == 2 and HEIS[2].order(HEIS[2].mul(X, Y)) == 4
assert HEIS[2].mul(X, Y) == (1, 1, 1)
assert HEIS[2].generated([X, Y]) == set(HEIS[2].el)
line(uid, "power formula, centre = derived subgroup, exponent p (p = 3, 5, 7) and 4 (p = 2); U3(F2) has 5 involutions, X, Y of order 2, XY = (1,1,1) of order 4")

uid = "tech.compute-with-central-commutators.eg-commutator-pairing"
for G in CLASS_TWO:
    Z = G.centre()
    for x in G.el[:40]:
        for y in G.el[:40]:
            c = G.comm(x, y)
            assert all(G.comm(G.mul(x, z), G.mul(y, w)) == c for z in Z for w in Z)
            assert G.comm(y, x) == G.inv(c)
    # exponent of G' divides the exponent of G/Z(G)
    expGZ = 1
    Zs = set(Z)
    for x in G.el:
        k, y = 1, x
        while y not in Zs:
            y = G.mul(y, x)
            k += 1
        expGZ = expGZ * k // gcd(expGZ, k)
    D = G.derived()
    expD = 1
    for d in D:
        o = G.order(d)
        expD = expD * o // gcd(expD, o)
    assert expGZ % expD == 0
# two-generated: G' = <[x, y]>
for G, gens in ((D4, (R4, S4REF)), (Q8, (QI, QJ)), (HEIS[5], ((1, 0, 0), (0, 1, 0))), (H9, ((1, 0, 0), (0, 1, 0))),
                (M27, ((1, 0), (0, 1)))):
    assert G.generated(gens) == set(G.el)
    assert G.derived() == G.generated([G.comm(*gens)])
# Heisenberg pairing is the determinant
for p in (3, 5):
    G = HEIS[p]
    for x in G.el:
        for y in G.el:
            assert G.comm(x, y) == (0, 0, (x[0] * y[1] - y[0] * x[1]) % p)
line(uid, "[x,y] depends only on cosets of Z(G), [y,x] = [x,y]^-1, exp G' | exp G/Z(G) in ten groups; G' = <[x,y]> for five 2-generated groups; Heisenberg pairing = ab' - a'b")

uid = "tech.compute-with-central-commutators.eg-power-map-into-the-centre"
for G, p in ((H3C9, 3), (M27, 3), (M125, 5), (HEIS[3], 3), (HEIS[5], 5)):
    f = lambda x: G.pw(x, p)
    assert G.is_endo(f)
    img = {f(x) for x in G.el}
    ker = [x for x in G.el if f(x) == G.e]
    assert len(img) * len(ker) == len(G)
    if G in (M27, M125):
        assert img == set(G.centre()) and len(ker) == p * p
        assert sum(1 for x in G.el if G.order(x) == p * p) == p ** 3 - p * p
    if G in (HEIS[3], HEIS[5]):
        assert img == {G.e}
    if G is H3C9:
        assert len(img) == 3 and len(ker) == 81
        assert not set(img) <= {(G.e[0], 0)}
line(uid, "p-th power map is an endomorphism of U3(F3)xC9 (image 3, kernel 81), M(27), M(125) (image = centre, kernel p^2, p^3-p^2 elements of order p^2), U3(F3), U3(F5) (trivial)")

uid = "tech.compute-with-central-commutators.eg-squares-in-d4-and-q8"
for G, x, y in ((D4, R4, S4REF), (Q8, QI, QJ)):
    Z = G.centre()
    assert len(Z) == 2
    z = next(t for t in Z if t != G.e)
    assert G.comm(x, y) == z
    for u in G.el:
        assert all(G.pw(G.mul(u, w), 2) == G.pw(u, 2) for w in Z)  # q well defined on G/Z
    for u in G.el:
        for v in G.el:
            assert G.pw(G.mul(u, v), 2) == G.mul(G.mul(G.pw(u, 2), G.pw(v, 2)), G.comm(v, u))
    # the pairing: [u, v] != e iff uZ, vZ independent (distinct and both non-trivial)
    Zs = set(Z)
    for u in G.el:
        for v in G.el:
            indep = (u not in Zs) and (v not in Zs) and (G.mul(G.inv(u), v) not in Zs)
            assert (G.comm(u, v) != G.e) == indep
    # squares of the three non-trivial cosets
    sq = sorted(G.pw(w, 2) for w in (x, y, G.mul(x, y)))
    if G is D4:
        assert sq == sorted([z, G.e, G.e])
        assert order_stats(G) == {1: 1, 2: 5, 4: 2}
    else:
        assert sq == [z, z, z]
        assert order_stats(G) == {1: 1, 2: 1, 4: 6}
line(uid, "D4, Q8: q(uZ) = u^2 well defined, q(uv) = q(u) q(v) [v,u], same pairing; squares of r, s, rs are r^2, e, e and of i, j, k all -1; 5 vs 1 involutions")

uid = "tech.compute-with-central-commutators.eg-second-centre"
S3D4 = direct(S3, D4)
for G, x in ((D8, cyc(8, (1, 3, 5, 7), (2, 4, 6, 8))), (S3D4, (S3.e, R4))):
    Z = set(G.centre())
    Z2 = set(G.second_centre())
    assert x in Z2 and x not in Z
    phi = lambda g: G.comm(x, g)
    assert all(phi(g) in Z for g in G.el)
    assert G.is_endo(phi)
    assert all(phi(d) == G.e for d in G.derived())
    img = {phi(g) for g in G.el}
    assert G.conj_class(x) == {G.mul(i, x) for i in img} == {G.mul(x, i) for i in img}
    if G is D8:
        assert len(Z) == 2 and len(Z2) == 4 and img == Z
        assert Z2 == {G.pw(R8, 2 * k) for k in range(4)}
        assert G.conj_class(x) == {x, G.pw(R8, 6)}
        assert {g for g in G.el if phi(g) == G.e} == G.generated([R8])
        assert G.comm(x, S8REF) == G.pw(R8, 4)
    else:
        assert not G.class_at_most_two()
        assert len(Z) == 2 and len(Z2) == 8 and len(img) == 2
        ker = {g for g in G.el if phi(g) == G.e}
        assert ker == {(pi, R) for pi in S3.el for R in D4.generated([R4])}
        assert G.conj_class(x) == {(S3.e, R4), (S3.e, D4.pw(R4, 3))}
        assert G.comm((cyc(3, (1, 2)), D4.e), (cyc(3, (1, 2, 3)), D4.e)) == (cyc(3, (1, 2, 3)), D4.e)
# Z_2 is all of G for class 2, and a general Z_2 element: check all of Z_2(D8) and of S3 x D4
for G in (D8, S3D4):
    Z = set(G.centre())
    for x in G.second_centre():
        assert G.is_endo(lambda g: G.comm(x, g))
line(uid, "D8 (x = r^2) and S3 x D4 (x = (e, r)): g -> [x, g] is a homomorphism into Z(G), kills G', class of x = x Im; S3 x D4 is not of class 2")

# ---------------------------------------------------------------------------
# Where it fails

uid = "tech.compute-with-central-commutators.false-odd-exponent-without-centrality"
assert {S3.order(c) for c in S3.commutators()} == {1, 3}
x, y = cyc(3, (1, 2)), cyc(3, (1, 3))
assert S3.pw(S3.mul(x, y), 3) == S3.e and S3.mul(S3.pw(x, 3), S3.pw(y, 3)) == S3.mul(x, y)
assert S3.mul(x, y) == cyc(3, (1, 3, 2))
assert S3.centre() == [S3.e]
assert S3.comm(y, x) == cyc(3, (1, 3, 2)) and S3.mul(S3.mul(x, S3.comm(y, x)), S3.inv(x)) == S3.inv(S3.comm(y, x))
assert not power_of_product_formula(S3, x, y, 3)
line(uid, "S3: commutators have order 1 or 3, but ((1 2)(1 3))^3 = e while (1 2)^3 (1 3)^3 = (1 3 2); Z(S3) trivial")

uid = "tech.compute-with-central-commutators.false-squaring-in-class-two"
for G, x, y in ((D4, R4, S4REF), (Q8, QI, QJ)):
    assert G.class_at_most_two() and len(G.derived()) == 2
    assert G.pw(G.mul(x, y), 2) != G.mul(G.pw(x, 2), G.pw(y, 2))
assert D4.pw(D4.mul(R4, S4REF), 2) == D4.e and D4.mul(D4.pw(R4, 2), D4.pw(S4REF, 2)) == D4.pw(R4, 2)
assert Q8.pw(QK, 2) == MINUS and Q8.mul(QI, QJ) == QK and Q8.mul(Q8.pw(QI, 2), Q8.pw(QJ, 2)) == ONE
assert S3.class_at_most_two() is False
line(uid, "D4: (rs)^2 = e, r^2 s^2 = r^2; Q8: (ij)^2 = -1, i^2 j^2 = 1; both of class 2 with G' of order 2; S3 not of class 2")

uid = "tech.compute-with-central-commutators.false-odd-p-without-exponent-p"
G = H9
assert len(G) == 729
Zs = set(G.centre())
assert Zs == {(0, 0, z) for z in range(9)}
for x in G.el:
    for y in G.el:
        assert G.comm(x, y) == (0, 0, (x[0] * y[1] - y[0] * x[1]) % 9)
assert G.class_at_most_two()
X, Y = (1, 0, 0), (0, 1, 0)
c = G.comm(X, Y)
assert c == (0, 0, 1) and G.order(c) == 9
assert G.pw(G.mul(X, Y), 3) == (3, 3, 6) and G.mul(G.pw(X, 3), G.pw(Y, 3)) == (3, 3, 0)
assert not G.is_endo(lambda t: G.pw(t, 3))
# the minimality argument on this group: x Z has order >= 9 and y^j in <x> Z only for 9 | j
XZ = {G.mul(G.pw(X, i), z) for i in range(9) for z in Zs}
assert len(XZ) == 81
assert all((G.pw(Y, j) in XZ) == (j % 9 == 0) for j in range(30))
assert all((G.pw(X, i) in Zs) == (i % 9 == 0) for i in range(30))
line(uid, "U3(Z/9): order 729, class 2, [X,Y] of order 9, (XY)^3 = (3,3,6) != X^3 Y^3 = (3,3,0); cube map not an endomorphism")

# ---------------------------------------------------------------------------
# Near techniques

H = HEIS[3]
A = ((1, 1, 0), (0, 1, 1), (0, 0, 1))
assert mat_order(A, 3) == 3 and mat_order(A, 2) == 4
B = ((1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1), (0, 0, 0, 1))
assert mat_order(B, 3) == 9
N = tuple(tuple((B[i][j] - int(i == j)) % 3 for j in range(4)) for i in range(4))
N3 = mat_pw(N, 3, 3)
assert N3 != tuple(tuple(0 for _ in range(4)) for _ in range(4))
assert mat_pw(B, 3, 3) == tuple(tuple((mat_id(4)[i][j] + N3[i][j]) % 3 for j in range(4)) for i in range(4))
U43 = unitriangular(4, 3)
assert all(U43.mul(g, U43.inv(g)) == U43.e for g in U43.el)
E12 = ((1, 1, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
E23 = ((1, 0, 0, 0), (0, 1, 1, 0), (0, 0, 1, 0), (0, 0, 0, 1))
E34 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 0, 0, 1))
C12_23 = U43.comm(E12, E23)
assert C12_23 == ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
assert U43.mul(C12_23, E34) != U43.mul(E34, C12_23)  # a commutator that is not central
a3, v = cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))
assert A4.generated([A4.comm(a3, v)]) != A4.derived()
assert len(A4.derived()) == 4 and A4.comm(a3, v) not in A4.centre() and A4.order(A4.comm(a3, v)) == 2
line("near techniques", "3x3 unitriangular with ones has order 3 over F3, 4 over F2; 4x4 has order 9 over F3, (I+N)^3 = I+N^3 != I; U4(F3) not of class 2; in A4 <[a,b]> is smaller than A4' = V4")

# ---------------------------------------------------------------------------
# Exercises

uid = "x.tech.compute-with-central-commutators.01"
G = HEIS[7]
g, h = (2, 3, 5), (1, 4, 0)
assert G.comm(g, h) == (0, 0, 5)
assert G.comm(G.pw(g, 3), G.pw(h, 5)) == (0, 0, 5)
assert G.pw(G.mul(g, h), 7) == G.e
assert G.pw(g, 4) == (1, 5, (20 + 6 * 6) % 7) == (1, 5, 0)
line(uid, "U3(F7): [g,h] = (0,0,5), [g^3,h^5] = (0,0,5), (gh)^7 = I, g^4 = (1,5,0)")

uid = "x.tech.compute-with-central-commutators.02"
assert mat_order(A, 3) == 3 and mat_order(B, 3) == 9 and U43.exponent() == 9
U33 = unitriangular(3, 3)
assert U33.exponent() == 3
line(uid, "3x3 and 4x4 unitriangular matrices with ones above the diagonal over F3: orders 3 and 9; U4(F3) has exponent 9 and is not of class 2")

uid = "x.tech.compute-with-central-commutators.03"
for G, p in ((D4, 2), (Q8, 2), (HEIS[3], 3), (M27, 3), (C2D4, 2), (HEIS[5], 5), (H3C3, 3)):
    assert len(G) // len(G.centre()) == p * p
    assert len(G.derived()) == p
line(uid, "[G:Z(G)] = p^2 and |G'| = p in D4, Q8, U3(F3), M(27), C2xD4, U3(F5), U3(F3)xC3")

uid = "x.tech.compute-with-central-commutators.04"
S3C2, S3C4, S3C3 = direct(S3, cyclic(2)), direct(S3, cyclic(4)), direct(S3, cyclic(3))
C3C8 = c3_by_c8()
for G in (S3, S3C2, S3C4, S3C3, DIC3, C3C8):
    Z = G.centre()
    assert len(G) // len(Z) == 6
    D = G.derived()
    assert {G.order(d) for d in D} == {1, 3}
    assert not set(D) <= set(Z)
    # the subgroup N of index 2 containing Z with N/Z of order 3 is abelian; D = {s(n) n^-1}
    N = [n for n in G.el if G.pw(n, 3) in set(Z)]
    assert len(N) == len(G) // 2 and G.is_subgroup(N)
    assert all(G.mul(m, n) == G.mul(n, m) for m in N for n in N)
    t = next(g for g in G.el if g not in set(N))
    Dset = {G.mul(G.mul(G.mul(t, n), G.inv(t)), G.inv(n)) for n in N}
    assert set(D) <= Dset and G.is_subgroup(Dset)
line(uid, "centre of index 6 in S3, S3xC2, S3xC3, S3xC4, Dic3, C3:C8: G' of exponent 3, not central, inside {t n t^-1 n^-1}")

uid = "x.tech.compute-with-central-commutators.05"
G = H4C24
x1 = ((1, 0, 0), 3)
x2 = ((2, 0, 0), 3)
y1 = ((0, 1, 0), 8)
xa, ya = ((0, 0, 0), 3), ((0, 0, 0), 2)
assert G.order(x1) == G.order(x2) == G.order(xa) == 8
assert G.order(y1) == G.order(ya) == 12
assert G.order(G.comm(x1, y1)) == 4 and G.order(G.comm(x2, y1)) == 2 and G.comm(xa, ya) == G.e
for x in G.el:
    for y in G.el[::3]:
        if G.order(x) == 8 and G.order(y) == 12:
            assert 4 % G.order(G.comm(x, y)) == 0
line(uid, "U3(Z/4)xC24: pairs of orders 8, 12 with commutators of orders 4, 2, 1; in this group the order of such a commutator always divides 4")

uid = "x.tech.compute-with-central-commutators.06"
G = DIC3
a_, x_ = (1, 0), (0, 1)
assert G.comm(x_, a_) == (4, 0) and G.comm(x_, a_) not in G.centre()
assert order_stats(G) == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}
assert all(G.order((k, 1)) == 4 for k in range(6))
assert G.pw(G.mul(a_, x_), 3) == (4, 1)
assert G.mul(G.mul(G.pw(a_, 3), G.pw(x_, 3)), G.pw(G.comm(x_, a_), 3)) == (0, 1)
line(uid, "Dic3: [x,a] = a^4 = a^-2 not central; orders 1:1, 2:1, 3:2, 4:6, 6:2; (ax)^3 = a^4 x but the formula gives x")

uid = "x.tech.compute-with-central-commutators.07"
for G, p in ((D4, 2), (Q8, 2), (HEIS[3], 3), (M27, 3), (HEIS[5], 5), (M125, 5)):
    Z = set(G.centre())
    assert all(G.pw(x, p) in Z for x in G.el)
line(uid, "x^p is central in D4, Q8, U3(F3), M(27), U3(F5), M(125)")

uid = "x.tech.compute-with-central-commutators.08"
for G, A_, n in ((HEIS[3], None, 3), (H3C3, None, 3), (M27, None, 3), (HEIS[5], None, 5)):
    Z = set(G.centre())
    assert len(G) // len(Z) == n * n
    f = lambda x: G.pw(x, n)
    assert G.is_endo(f) and all(f(x) in Z for x in G.el)
assert not D4.is_endo(lambda x: D4.pw(x, 2))
line(uid, "G/Z(G) = C_n x C_n, n odd: x -> x^n is a homomorphism into Z(G) in U3(F3), U3(F3)xC3, M(27), U3(F5); fails for D4, n = 2")

uid = "x.tech.compute-with-central-commutators.09"
for G, gens in ((S4, (cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2)))), (A4, (a3, v)), (S3, (cyc(3, (1, 2)), cyc(3, (1, 2, 3)))),
                (D5, (cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4)))), (D4, (R4, S4REF))):
    assert G.generated(gens) == set(G.el)
    c = G.comm(*gens)
    closure = G.generated({G.mul(G.mul(g, c), G.inv(g)) for g in G.el})
    assert closure == G.derived()
assert len(S4.generated([S4.comm(cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2)))])) == 3 and len(S4.derived()) == 12
assert S4.comm(cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))) == cyc(4, (1, 3, 2))
line(uid, "G' = normal closure of [a,b] in S4, A4, S3, D5, D4; in S4 <[a,b]> has 3 elements, S4' has 12")

uid = "x.tech.compute-with-central-commutators.10"
for p in (3, 5):
    G = metacyclic_p3(p)
    om = [x for x in G.el if G.pw(x, p) == G.e]
    assert len(om) == p * p and G.is_subgroup(om)
    assert G.order((1, 0)) == p * p
    gZ = set(G.centre())
    assert all(G.pw(x, p) in gZ for x in G.el)
    assert G.generated([(1, 0), (0, 1)]) == set(G.el)
line(uid, "M(27), M(125): elements of order dividing p form a subgroup of order p^2; (1,0) has order p^2; x^p central for all x")

uid = "x.tech.compute-with-central-commutators.11"
for G in (D4, HEIS[3], Q8):
    for x in G.el:
        for y in G.el:
            for m in range(-5, 6):
                assert G.comm(G.pw(x, m), y) == G.pw(G.comm(x, y), m)
x, y = cyc(3, (1, 2)), cyc(3, (1, 2, 3))
assert S3.comm(S3.pw(x, 2), y) != S3.pw(S3.comm(x, y), 2)
assert D4.mul(R4, S4REF) != D4.mul(S4REF, R4)
line(uid, "[x^m, y] = [x,y]^m for -5 <= m <= 5 in D4, Q8, U3(F3); fails in S3; distractor G fails in D4")


def heisZ_mul(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2] + x[0] * y[1])


def heisZ_inv(x):
    return (-x[0], -x[1], -x[2] + x[0] * x[1])


def heisZ_pw(x, n):
    if n < 0:
        x, n = heisZ_inv(x), -n
    r = (0, 0, 0)
    for _ in range(n):
        r = heisZ_mul(r, x)
    return r


uid = "x.tech.compute-with-central-commutators.12"
X, Y = (1, 0, 0), (0, 1, 0)
c = heisZ_mul(heisZ_mul(X, Y), heisZ_mul(heisZ_inv(X), heisZ_inv(Y)))
assert c == (0, 0, 1)
for m in range(-8, 9):
    for n in range(-8, 9):
        xm, yn = heisZ_pw(X, m), heisZ_pw(Y, n)
        cm = heisZ_mul(heisZ_mul(xm, yn), heisZ_mul(heisZ_inv(xm), heisZ_inv(yn)))
        assert cm == (0, 0, m * n)
        assert (heisZ_mul(xm, yn) == heisZ_mul(yn, xm)) == (m * n == 0)
line(uid, "U3(Z): [X,Y] = (0,0,1); [X^m, Y^n] = (0,0,mn) and X^m Y^n = Y^n X^m iff mn = 0, for |m|, |n| <= 8")

uid = "x.tech.compute-with-central-commutators.13"
for G in (D4, Q8, HEIS[3], HEIS[5], H9, C2D4, HEIS[4], M27, H3C9):
    D = G.derived()
    e_ = 1
    for d in D:
        o = G.order(d)
        e_ = e_ * o // gcd(e_, o)
    E = G.exponent()
    for n in range(0, 2 * E + 1):
        endo = G.is_endo(lambda x: G.pw(x, n)) if len(G) <= 250 else all(
            G.pw(G.mul(x, y), n) == G.mul(G.pw(x, n), G.pw(y, n)) for x in G.el[::4] for y in G.el[::9])
        assert endo == ((n * (n - 1) // 2) % e_ == 0), (G.name, n)
G = H3C9
assert G.is_endo(lambda x: G.pw(x, 3)) and len({G.pw(x, 3) for x in G.el}) == 3
assert G.exponent() == 9 and H9.exponent() == 9 and D4.exponent() == 4 and M27.exponent() == 9
assert all(S3.is_endo(lambda x: S3.pw(x, n)) == (n % 6 in (0, 1)) for n in range(12))
line(uid, "x -> x^n is an endomorphism iff exp(G') divides n(n-1)/2, for 0 <= n <= 2 exp(G), in nine groups of class 2")

uid = "x.tech.compute-with-central-commutators.14"
G = HEIS[3]
assert not G.is_abelian()
assert all(G.pw(G.mul(x, y), 3) == G.mul(G.pw(x, 3), G.pw(y, 3)) for x in G.el for y in G.el)
assert G.exponent() == 3
line(uid, "U3(F3) is non-abelian and (xy)^3 = x^3 y^3 for all x, y (exponent 3)")
