"""Checks of the concrete claims in 01-centre.md.

Run from the cluster directory: python3 checks/centre.py
Plain Python; no third-party packages needed. Groups are built as sets of hashable
elements closed under a multiplication function, from generators.
Permutations are tuples of images of 0..n-1 (points are numbered from 0 here, from 1
in the lesson) and compose right to left, as in the lesson: (s t)(i) = s(t(i)).
"""
from fractions import Fraction
from itertools import product
from math import factorial


def done(unit):
    print("ok", unit)


# --- a small toolkit ---------------------------------------------------------------

class Group:
    def __init__(self, gens, mul, identity):
        self.mul, self.e = mul, identity
        elts, frontier = {identity}, [identity]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = mul(g, x)
                if y not in elts:
                    elts.add(y)
                    frontier.append(y)
        self.elts = elts
        self.inv = {}
        for x in elts:
            for y in elts:
                if mul(x, y) == identity:
                    self.inv[x] = y
                    break

    def __len__(self):
        return len(self.elts)

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(x, y), k + 1
        return k

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv[g])

    def classes(self):
        seen, out = set(), []
        for x in self.elts:
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in self.elts)
                seen |= c
                out.append(c)
        return out

    def class_sizes(self):
        return sorted(len(c) for c in self.classes())

    def centre(self):
        return {z for z in self.elts if all(self.mul(z, g) == self.mul(g, z) for g in self.elts)}

    def is_abelian(self):
        return len(self.centre()) == len(self)

    def commuting_pairs(self):
        return sum(1 for x in self.elts for y in self.elts if self.mul(x, y) == self.mul(y, x))


def pmul(s, t):                      # (s t)(i) = s(t(i))
    return tuple(s[t[i]] for i in range(len(t)))


def perm_from_cycles(cycles, n):
    img = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            img[a] = b
    return tuple(img)


def perm_group(cycle_gens, n):
    return Group([perm_from_cycles(c, n) for c in cycle_gens], pmul, tuple(range(n)))


def direct_product(G, H):
    gens = [(g, H.e) for g in G.elts] + [(G.e, h) for h in H.elts]
    return Group(gens, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e))


def heisenberg(p):
    """Upper unitriangular 3 x 3 matrices over F_p, written (a, b, c) for rows (1 a c), (0 1 b), (0 0 1)."""
    mul = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)
    return Group([(1, 0, 0), (0, 1, 0)], mul, (0, 0, 0))


def mat_mul(m, n, p):
    k = len(m)
    return tuple(tuple(sum(m[i][l] * n[l][j] for l in range(k)) % p for j in range(k)) for i in range(k))


def identity_matrix(k):
    return tuple(tuple(int(i == j) for j in range(k)) for i in range(k))


def elementary(k, i, j, a=1):
    return tuple(tuple(int(r == c) + (a if (r, c) == (i, j) else 0) for c in range(k)) for r in range(k))


def unitriangular(n, p):
    gens = [elementary(n, i, i + 1) for i in range(n - 1)]
    return Group(gens, lambda x, y: mat_mul(x, y, p), identity_matrix(n))


def quaternion_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


def dihedral(n):
    """D_n, of order 2n, acting on the corners 0..n-1 of a regular n-gon."""
    return perm_group([[list(range(n))], [[i, (-i) % n] for i in range(1, (n + 1) // 2)]], n)


def cyclic(n):
    return Group([1 % n], lambda x, y: (x + y) % n, 0)


Q8 = Group([(0, 1, 0, 0), (0, 0, 1, 0)], quaternion_mul, (1, 0, 0, 0))
D4 = dihedral(4)
D8 = dihedral(8)
S3 = perm_group([[[0, 1, 2]], [[0, 1]]], 3)
S4 = perm_group([[[0, 1, 2, 3]], [[0, 1]]], 4)
A4 = perm_group([[[0, 1, 2]], [[1, 2, 3]]], 4)
A5 = perm_group([[[0, 1, 2]], [[0, 1, 2, 3, 4]]], 5)
C2 = cyclic(2)
C2D4 = direct_product(C2, D4)
H3, H5 = heisenberg(3), heisenberg(5)
assert [len(G) for G in (Q8, D4, D8, S3, S4, A4, A5, C2D4, H3, H5)] == [8, 8, 16, 6, 24, 12, 60, 16, 27, 125]


def metacyclic(m, k, r):
    """C_m x| C_k: pairs (i, j) meaning a^i b^j with b a b^-1 = a^r."""
    def mul(x, y):
        i, j = x
        u, v = y
        return ((i + u * pow(r, j, m)) % m, (j + v) % k)
    return Group([(1, 0), (0, 1)], mul, (0, 0))


M27 = metacyclic(9, 3, 4)          # the non-abelian group of order 27 with an element of order 9
M125 = metacyclic(25, 5, 6)
assert len(M27) == 27 and len(M125) == 125 and max(M27.order(x) for x in M27.elts) == 9


def jordan_group(p):
    """F_p^3 x| <J>, J = I + N with N e1 = 0, N e2 = e1, N e3 = e2; elements (v, i) meaning (v, J^i)."""
    def apply_power(i, v):
        for _ in range(i):
            v = ((v[0] + v[1]) % p, (v[1] + v[2]) % p, v[2])
        return v
    order_J = 1
    while apply_power(order_J, (0, 0, 1)) != (0, 0, 1) or apply_power(order_J, (0, 1, 0)) != (0, 1, 0):
        order_J += 1
    mul = lambda x, y: (tuple((a + b) % p for a, b in zip(x[0], apply_power(x[1], y[0]))), (x[1] + y[1]) % order_J)
    gens = [((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((0, 0, 0), 1)]
    return Group(gens, mul, ((0, 0, 0), 0)), order_J


# --- grp.pgroups.pair-dihedral-and-heisenberg --------------------------------------
r, s = perm_from_cycles([[0, 1, 2, 3]], 4), perm_from_cycles([[1, 3]], 4)
e4 = tuple(range(4))
r2, r3 = pmul(r, r), pmul(r, pmul(r, r))
listed = [{e4}, {r2}, {r, r3}, {s, pmul(r2, s)}, {pmul(r, s), pmul(r3, s)}]
assert sorted(map(sorted, listed)) == sorted(map(sorted, D4.classes()))
assert D4.class_sizes() == [1, 1, 2, 2, 2] and D4.centre() == {e4, r2}
assert H3.class_sizes() == [1, 1, 1] + [3] * 8
assert H3.centre() == {(0, 0, c) for c in range(3)}
assert pmul(pmul(s, r), s) == r3          # s r s^-1 = r^-1 (s is its own inverse)
rp = [e4, r, r2, r3]
for i in range(4):                        # the four conjugation rules of Case 1
    assert D4.conj(r, rp[i]) == rp[i] and D4.conj(s, rp[i]) == rp[(-i) % 4]
    assert D4.conj(r, pmul(rp[i], s)) == pmul(rp[(i + 2) % 4], s)
    assert D4.conj(s, pmul(rp[i], s)) == pmul(rp[(-i) % 4], s)
assert all(H3.mul(x, y) == ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3)
           for x in H3.elts for y in H3.elts) and H3.elts == set(product(range(3), repeat=3))
done("grp.pgroups.pair-dihedral-and-heisenberg")

# --- grp.pgroups.eg-heisenberg-class-equation --------------------------------------
for p, H in ((3, H3), (5, H5)):
    for g in H.elts:
        x, y, z = g
        for h in H.elts:
            a, b, c = h
            assert H.conj(g, h) == (a, b, (c + x * b - a * y) % p)
        assert H.inv[g] == ((-x) % p, (-y) % p, (-z + x * y) % p)
    assert H.centre() == {(0, 0, c) for c in range(p)}
    for h in H.elts:
        if h[:2] != (0, 0):
            cl = frozenset(H.conj(g, h) for g in H.elts)
            assert cl == {(h[0], h[1], c) for c in range(p)}
    assert H.class_sizes() == [1] * p + [p] * (p * p - 1)
    assert len(H.classes()) == p * p + p - 1
done("grp.pgroups.eg-heisenberg-class-equation")

# --- grp.pgroups.eg-c2-times-d4 ----------------------------------------------------
assert C2D4.class_sizes() == [1] * 4 + [2] * 6
Z = C2D4.centre()
assert len(Z) == 4 and Z == {(a, z) for a in C2.elts for z in (e4, r2)}
assert all(C2D4.order(z) <= 2 for z in Z)           # the centre is C_2 x C_2, not cyclic
assert len(C2D4.classes()) == 10 and not C2D4.is_abelian()
done("grp.pgroups.eg-c2-times-d4")

# --- grp.pgroups.eg-unitriangular-centre -------------------------------------------
for n, p in ((3, 2), (3, 3), (4, 2), (4, 3), (5, 2)):
    U = unitriangular(n, p)
    assert len(U) == p ** (n * (n - 1) // 2)
    corner = {elementary(n, 0, n - 1, a) for a in range(p)}
    gens = [elementary(n, i, i + 1) for i in range(n - 1)]
    cent = {z for z in U.elts if all(U.mul(z, g) == U.mul(g, z) for g in gens)}
    assert cent == corner
done("grp.pgroups.eg-unitriangular-centre")

# --- grp.pgroups.eg-two-primes-centreless ------------------------------------------
assert S3.centre() == {tuple(range(3))} and A4.centre() == {tuple(range(4))}
assert S3.class_sizes() == [1, 2, 3] and A4.class_sizes() == [1, 3, 4, 4]
done("grp.pgroups.eg-two-primes-centreless")

# --- grp.pgroups.false-prime-power-class-sizes -------------------------------------
assert S3.class_sizes() == [1, 2, 3] and len(S3.centre()) == 1
done("grp.pgroups.false-prime-power-class-sizes")

# --- grp.pgroups.false-centre-of-order-p -------------------------------------------
assert len(C2D4) == 16 and not C2D4.is_abelian() and len(C2D4.centre()) == 4
for G in (D4, Q8):
    assert not G.is_abelian() and len(G.centre()) == 2
for G in (H3, M27):
    assert not G.is_abelian() and len(G.centre()) == 3
done("grp.pgroups.false-centre-of-order-p")

# --- grp.pgroups.false-central-quotient-centreless ---------------------------------
ZD4 = D4.centre()
coset = lambda x: frozenset(D4.mul(x, z) for z in ZD4)
cosets = {coset(x) for x in D4.elts}
assert len(cosets) == 4
# the quotient is abelian: every commutator lies in the centre
assert all(D4.mul(D4.mul(x, y), D4.mul(D4.inv[x], D4.inv[y])) in ZD4 for x in D4.elts for y in D4.elts)
# every non-identity coset has order 2, so the quotient is V_4, not C_4
assert all(D4.mul(x, x) in ZD4 for x in D4.elts)
done("grp.pgroups.false-central-quotient-centreless")

# --- x.grp.pgroups.centre.01 -------------------------------------------------------
one, minus = (1, 0, 0, 0), (-1, 0, 0, 0)
assert Q8.centre() == {one, minus} and Q8.class_sizes() == [1, 1, 2, 2, 2]
for u in ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
    neg = tuple(-t for t in u)
    assert frozenset(Q8.conj(g, u) for g in Q8.elts) == {u, neg}
r8 = perm_from_cycles([list(range(8))], 8)
s8 = perm_from_cycles([[i, (-i) % 8] for i in range(1, 4)], 8)
pw = [tuple(range(8))]
for _ in range(7):
    pw.append(pmul(r8, pw[-1]))
assert D8.centre() == {pw[0], pw[4]}
assert D8.class_sizes() == [1, 1, 2, 2, 2, 4, 4]
expected = [{pw[0]}, {pw[4]}, {pw[1], pw[7]}, {pw[2], pw[6]}, {pw[3], pw[5]},
            {pmul(pw[i], s8) for i in (0, 2, 4, 6)}, {pmul(pw[i], s8) for i in (1, 3, 5, 7)}]
assert sorted(map(sorted, expected)) == sorted(map(sorted, D8.classes()))
assert all(D8.conj(pw[j], s8) == pmul(pw[(2 * j) % 8], s8) for j in range(8))
for i in range(8):                        # the four rules of (b): conjugation by r and by s
    assert D8.conj(r8, pw[i]) == pw[i] and D8.conj(s8, pw[i]) == pw[(-i) % 8]
    assert D8.conj(r8, pmul(pw[i], s8)) == pmul(pw[(i + 2) % 8], s8)
    assert D8.conj(s8, pmul(pw[i], s8)) == pmul(pw[(-i) % 8], s8)
done("x.grp.pgroups.centre.01")

# --- x.grp.pgroups.centre.02 -------------------------------------------------------
# (d) and (f) occur; the others fail for the reasons given
assert D4.class_sizes() == [1, 1, 2, 2, 2] and C2D4.class_sizes() == [1, 1, 1, 1] + [2] * 6
cands = {"a": (9, [1, 2, 3, 3]), "b": (16, [1, 1, 2, 4, 8]), "c": (27, [1, 1, 1, 3, 3, 9, 9]),
         "d": (8, [1, 1, 2, 2, 2]), "e": (25, [1] * 5 + [5] * 4), "f": (16, [1] * 4 + [2] * 6)}
for key, (order, sizes) in cands.items():
    assert sum(sizes) == order
assert 9 % 2 != 0                                            # (a): a class of size 2 in a group of order 9
assert 8 > 16 // 4                                           # (b): 8 exceeds p^(n-2) = 4
assert 9 > 27 // 9                                           # (c): 9 exceeds p^(n-2) = 3
assert 5 > 25 // 25                                          # (e): no non-central class at all when n = 2


def passes_general_tests(order, sizes):
    """The tests in the 'Where else' for groups that are not p-groups."""
    z = sizes.count(1)
    return (sum(sizes) == order and order % z == 0 and all(order % c == 0 for c in sizes)
            and all((order // z) % c == 0 for c in sizes)
            and not (order // z > 1 and all((order // z) % q for q in range(2, order // z))))


# the two lists of order 6 that pass "each size divides |G|" fail the centraliser test
for sizes in ([1, 1, 2, 2], [1, 1, 1, 3]):
    assert sum(sizes) == 6 and all(6 % c == 0 for c in sizes) and not passes_general_tests(6, sizes)
assert cyclic(6).class_sizes() == [1] * 6 and S3.class_sizes() == [1, 2, 3]
# 12 = 1 + 1 + 2 + 2 + 2 + 2 + 2 passes every general test and is the class equation of none of the five
# groups of order 12 (that these are all the groups of order 12 is cited, not checked here)
twelve = [1, 1, 2, 2, 2, 2, 2]
assert passes_general_tests(12, twelve)
order12 = [cyclic(12), direct_product(cyclic(2), cyclic(6)), A4, dihedral(6), metacyclic(3, 4, 2)]
assert all(len(G) == 12 for G in order12)
assert sorted(G.class_sizes() for G in order12) == sorted([[1] * 12, [1] * 12, [1, 3, 4, 4],
                                                          [1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3]])
assert all(G.class_sizes() != twelve for G in order12)
# the last two are told apart by orders: Dic3 has an element of order 4 and D6 has none
assert any(order12[4].order(x) == 4 for x in order12[4].elts)
assert not any(order12[3].order(x) == 4 for x in order12[3].elts)
done("x.grp.pgroups.centre.02")

# --- x.grp.pgroups.centre.03 -------------------------------------------------------
V4 = direct_product(C2, C2)
assert V4.is_abelian() and all(V4.order(x) <= 2 for x in V4.elts)       # centre V_4, not cyclic
assert all(C2D4.order(z) <= 2 for z in C2D4.centre()) and len(C2D4.centre()) == 4
C3 = cyclic(3)
assert C3.class_sizes() == [1, 1, 1]
C3D4 = direct_product(C3, D4)
assert len(C3D4) == 24 and set(C3D4.class_sizes()) == {1, 2} and not C3D4.is_abelian()
for G in (D4, Q8, D8, C2D4, H3, H5, M27):
    p = min(q for q in (2, 3, 5) if len(G) % q == 0)
    assert sum(1 for c in G.classes() if len(c) == 1) >= p
done("x.grp.pgroups.centre.03")

# --- x.grp.pgroups.centre.13 -------------------------------------------------------
C16 = cyclic(16)
assert len(D8.centre()) == 2 and len(C2D4.centre()) == 4 and len(C16.centre()) == 16
for p in (3, 5):
    J, order_J = jordan_group(p)
    assert order_J == p and len(J) == p ** 4
    assert len(J.centre()) == p and J.centre() == {((a, 0, 0), 0) for a in range(p)}
    CH = direct_product(cyclic(p), heisenberg(p))
    assert len(CH) == p ** 4 and len(CH.centre()) == p ** 2
J2, order_J2 = jordan_group(2)
assert order_J2 == 4 and len(J2) == 32                               # for p = 2 the matrix J has order 4
done("x.grp.pgroups.centre.13")

# --- x.grp.pgroups.centre.14 -------------------------------------------------------
for p, G in ((2, D4), (2, Q8), (3, H3), (3, M27), (5, H5), (5, M125)):
    assert len(G) == p ** 3 and not G.is_abelian()
    assert len(G.centre()) == p
    assert G.class_sizes() == [1] * p + [p] * (p * p - 1)
    k = len(G.classes())
    assert k == p * p + p - 1 and (k - 1) % (p - 1) == 0
done("x.grp.pgroups.centre.14")

# --- x.grp.pgroups.centre.15 -------------------------------------------------------
for p, G in ((2, D4), (2, Q8), (2, D8), (2, C2D4), (3, H3), (3, M27), (5, H5)):
    central_order_p = sum(1 for z in G.centre() if G.order(z) == p)
    assert central_order_p % p == p - 1
for G in (S3, S4, A4, A5, D4, Q8, D8, H3, M27):
    for p in (2, 3, 5):
        if len(G) % p == 0:
            assert sum(1 for x in G.elts if G.order(x) == p) % p == p - 1
            # the count behind the solution: p-tuples with product e, and the constant ones among them
            if len(G) <= 24 and p <= 3:
                tuples = [t for t in product(sorted(G.elts), repeat=p - 1)]
                assert len(tuples) == len(G) ** (p - 1)
                fixed = sum(1 for x in G.elts if G.order(x) in (1, p))
                assert (len(G) ** (p - 1) - fixed) % p == 0
done("x.grp.pgroups.centre.15")

# --- x.grp.pgroups.centre.16 -------------------------------------------------------
def vp(n, p):
    k = 0
    while n % p == 0:
        n, k = n // p, k + 1
    return k


for p in (2, 3, 5, 7):
    assert min(m for m in range(1, 30) if vp(factorial(m), p) >= 2) == 2 * p
    assert min(m for m in range(1, 60) if vp(factorial(m), p) >= 1) == p
# C_p x C_p acting faithfully on 2p points: one factor turns each of two disjoint p-cycles
for p in (2, 3, 5):
    a = perm_from_cycles([list(range(p))], 2 * p)
    b = perm_from_cycles([list(range(p, 2 * p))], 2 * p)
    G = Group([a, b], pmul, tuple(range(2 * p)))
    assert len(G) == p * p and G.is_abelian() and all(G.order(x) in (1, p) for x in G.elts)
# V_4 does not embed in S_3 (4 does not divide 6); C_4 acts faithfully on 4 points and on no fewer
assert 6 % 4 != 0 and min(m for m in range(1, 10) if factorial(m) % 4 == 0) == 4
done("x.grp.pgroups.centre.16")

# --- x.grp.pgroups.centre.17 -------------------------------------------------------
table = {"D4": (D4, Fraction(5, 8)), "Q8": (Q8, Fraction(5, 8)), "H3": (H3, Fraction(11, 27)),
         "D8": (D8, Fraction(7, 16)), "C2xD4": (C2D4, Fraction(5, 8)), "S3": (S3, Fraction(1, 2)),
         "H5": (H5, Fraction(29, 125)), "M27": (M27, Fraction(11, 27))}
for name, (G, value) in table.items():
    cp = Fraction(G.commuting_pairs(), len(G) ** 2)
    assert cp == value == Fraction(len(G.classes()), len(G)), name
for p, G in ((2, D4), (2, Q8), (2, D8), (2, C2D4), (3, H3), (3, M27), (5, H5)):
    cp = Fraction(G.commuting_pairs(), len(G) ** 2)
    bound = Fraction(p * p + p - 1, p ** 3)
    assert cp <= bound
    index = len(G) // len(G.centre())
    assert (cp == bound) == (index == p * p)
for G in (D4, Q8, D8, C2D4, H3, H5, M27, S3, S4, A4, A5, C3D4):
    assert Fraction(G.commuting_pairs(), len(G) ** 2) <= Fraction(5, 8)
assert Fraction(1, 4) + Fraction(1, 2) * Fraction(3, 4) == Fraction(5, 8)
assert Fraction(1, 4) + Fraction(1, 2) - Fraction(1, 8) == Fraction(5, 8)
done("x.grp.pgroups.centre.17")

# --- x.grp.pgroups.centre.10 -------------------------------------------------------
assert S3.class_sizes() == [1, 2, 3] and 3 % 2 != 0 and 2 % 3 != 0
done("x.grp.pgroups.centre.10")

# --- grp.pgroups.class-number-congruence (instances of the bound only) -------------
for p, n, G in ((2, 3, D4), (2, 3, Q8), (2, 4, D8), (2, 4, C2D4), (3, 3, H3), (3, 3, M27), (5, 3, H5)):
    k = len(G.classes())
    assert k <= p ** (n - 2) + p ** (n - 1) - p ** (n - 3)
    assert (k - 1) % (p - 1) == 0
done("grp.pgroups.class-number-congruence (instances only)")

# --- grp.pgroups.false-infinite-p-group-has-centre (finite analogues only) ---------
# C_p wr A for a finite elementary abelian A: functions A -> C_p (as tuples indexed by A) and a in A,
# (f, a)(g, b) = (f + a.g, a + b) with (a.g)(x) = g(x - a). For finite A the centre is the constant
# functions with a = 0, so it is not trivial: the witness in the lesson needs A infinite.
def wreath(p, m):
    A = list(product(range(p), repeat=m))
    index = {a: i for i, a in enumerate(A)}
    sub = lambda x, y: tuple((u - v) % p for u, v in zip(x, y))
    add = lambda x, y: tuple((u + v) % p for u, v in zip(x, y))
    shift = lambda a, g: tuple(g[index[sub(x, a)]] for x in A)
    mul = lambda x, y: (tuple((u + v) % p for u, v in zip(x[0], shift(x[1], y[0]))), add(x[1], y[1]))
    zero_f, zero_a = tuple(0 for _ in A), tuple(0 for _ in range(m))
    delta = tuple(int(x == zero_a) for x in A)
    gens = [(delta, zero_a)] + [(zero_f, tuple(int(i == j) for j in range(m))) for i in range(m)]
    return Group(gens, mul, (zero_f, zero_a)), A, shift, delta, zero_f, zero_a


for p, m in ((2, 2), (3, 1)):
    W, A, shift, delta, zero_f, zero_a = wreath(p, m)
    assert len(W) == p ** len(A) * p ** m
    assert all(W.order(x) in (1, p, p * p) for x in W.elts)
    assert W.centre() == {(tuple(c for _ in A), zero_a) for c in range(p)}
    # the two computations of the lesson: (f, a)(0, b) against (0, b)(f, a), and a.delta_0 = delta_a
    for (f, a) in list(W.elts)[:40]:
        for b in A:
            assert W.mul((f, a), (zero_f, b)) == (f, tuple((u + v) % p for u, v in zip(a, b)))
            assert W.mul((zero_f, b), (f, a)) == (shift(b, f), tuple((u + v) % p for u, v in zip(a, b)))
    for a in A:
        assert shift(a, delta) == tuple(int(x == a) for x in A)
done("grp.pgroups.false-infinite-p-group-has-centre (finite analogues only)")
