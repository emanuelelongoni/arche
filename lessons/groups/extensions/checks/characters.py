"""Checks of the concrete claims in 11-characters.md.

Run from the cluster directory: python3 checks/characters.py
Needs sympy (pip install sympy), used only for cyclotomic polynomials and ranks.

Conventions. Permutations are tuples on points 0..n-1 (the lesson numbers points from 1) and the
product a*b applies b first, as in the lesson. Numbers are exact: an element of the field generated
by a primitive N-th root of unity z is stored as a dictionary {k: coefficient of z^k}, and two such
numbers are compared by reducing their difference modulo the N-th cyclotomic polynomial. Floating
point is used only for inequalities between absolute values.
"""
import cmath
from fractions import Fraction
from itertools import permutations, product
from math import gcd

from sympy import Matrix, Poly, cyclotomic_poly, symbols

_x = symbols("x")
_PHI = {}


def phi(n):
    if n not in _PHI:
        _PHI[n] = [int(c) for c in Poly(cyclotomic_poly(n, _x), _x).all_coeffs()]  # highest power first
    return _PHI[n]


class Cyc:
    """An element of Q(z), z a primitive N-th root of unity."""

    __slots__ = ("n", "c")

    def __init__(self, n, c):
        self.n = n
        self.c = {}
        for k, v in c.items():
            if v != 0:
                self.c[k % n] = self.c.get(k % n, 0) + v
        self.c = {k: v for k, v in self.c.items() if v != 0}

    @staticmethod
    def lift(n, a):
        return a if isinstance(a, Cyc) else Cyc(n, {0: Fraction(a)})

    def to(self, n):
        """The same number written with a primitive n-th root of unity, for n a multiple of self.n."""
        if n == self.n:
            return self
        assert n % self.n == 0
        return Cyc(n, {k * (n // self.n): v for k, v in self.c.items()})

    def common(self, o):
        o = Cyc.lift(self.n, o)
        n = self.n * o.n // gcd(self.n, o.n)
        return self.to(n), o.to(n)

    def __add__(self, o):
        self, o = self.common(o)
        c = dict(self.c)
        for k, v in o.c.items():
            c[k] = c.get(k, 0) + v
        return Cyc(self.n, c)

    __radd__ = __add__

    def __neg__(self):
        return Cyc(self.n, {k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-Cyc.lift(self.n, o))

    def __rsub__(self, o):
        return Cyc.lift(self.n, o) - self

    def __mul__(self, o):
        self, o = self.common(o)
        c = {}
        for k, v in self.c.items():
            for l, w in o.c.items():
                m = (k + l) % self.n
                c[m] = c.get(m, 0) + v * w
        return Cyc(self.n, c)

    __rmul__ = __mul__

    def conj(self):
        c = {}
        for k, v in self.c.items():
            m = (-k) % self.n
            c[m] = c.get(m, 0) + v
        return Cyc(self.n, c)

    def is_zero(self):
        if not self.c:
            return True
        dense = [Fraction(0)] * self.n  # dense[i] is the coefficient of z^(n-1-i)
        for k, v in self.c.items():
            dense[self.n - 1 - k] += v
        p = phi(self.n)
        d = len(p) - 1
        for i in range(self.n - d):
            lead = dense[i]
            if lead != 0:
                for j, pj in enumerate(p):
                    dense[i + j] -= lead * pj
        return all(v == 0 for v in dense)

    def __eq__(self, o):
        return (self - Cyc.lift(self.n, o)).is_zero()

    def __hash__(self):
        raise TypeError("Cyc is not hashable")

    def value(self):
        return sum(complex(v) * cmath.exp(2j * cmath.pi * k / self.n) for k, v in self.c.items())

    def __repr__(self):
        return f"Cyc{self.n}{self.c}"


def root(n, k=1):
    return Cyc(n, {k % n: Fraction(1)})


def done(unit):
    print("ok", unit)


# --- groups given by a multiplication ------------------------------------------------------------
class Group:
    def __init__(self, gens, mul, identity):
        self.mul, self.e = mul, identity
        elts, frontier = {identity}, [identity]
        while frontier:
            new = []
            for g in frontier:
                for s in gens:
                    h = mul(s, g)
                    if h not in elts:
                        elts.add(h)
                        new.append(h)
            frontier = new
        self.elts = sorted(elts)
        self.gens = list(gens)
        self.order = len(self.elts)
        self.inv = {}
        for g in self.elts:
            for h in self.elts:
                if mul(g, h) == identity:
                    self.inv[g] = h
                    break
        self._classes = None

    def conj(self, g, x):
        """g x g^-1."""
        return self.mul(self.mul(g, x), self.inv[g])

    def classes(self):
        if self._classes is None:
            seen, out = set(), []
            for x in self.elts:
                if x not in seen:
                    cl = sorted({self.conj(g, x) for g in self.elts})
                    seen |= set(cl)
                    out.append(cl)
            self._classes = out
        return self._classes

    def class_of(self, x):
        return next(cl for cl in self.classes() if x in cl)

    def subgroup(self, gens):
        return Group(gens, self.mul, self.e)

    def derived(self):
        comms = {self.mul(self.mul(a, b), self.mul(self.inv[a], self.inv[b])) for a in self.elts for b in self.elts}
        return self.subgroup(sorted(comms))

    def centre(self):
        return [z for z in self.elts if all(self.mul(z, g) == self.mul(g, z) for g in self.elts)]

    def centraliser(self, x):
        return [g for g in self.elts if self.mul(g, x) == self.mul(x, g)]

    def elt_order(self, g):
        k, h = 1, g
        while h != self.e:
            h, k = self.mul(h, g), k + 1
        return k

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.gens for b in self.gens)


def pmul(a, b):
    """The lesson's product ab of permutations: apply b first."""
    return tuple(a[b[i]] for i in range(len(a)))


def perm(n, *cycles):
    """The permutation of 0..n-1 with the given cycles; the lesson's point k is k-1 here."""
    p = list(range(n))
    for cyc in cycles:
        for i, a in enumerate(cyc):
            p[a - 1] = cyc[(i + 1) % len(cyc)] - 1
    return tuple(p)


def perm_group(n, *gens):
    return Group(gens, pmul, tuple(range(n)))


# --- matrices and representations ----------------------------------------------------------------
def mat_mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), 0) for j in range(len(B[0]))] for i in range(len(A))]


def mat_eq(A, B):
    return all(a == b for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def identity_matrix(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def trace(A):
    return sum((A[i][i] for i in range(len(A))), 0)


def representation(G, images):
    """Extend generator images to all of G by rho(sg) = rho(s) rho(g) and check rho is a homomorphism."""
    d = len(next(iter(images.values())))
    rho, frontier = {G.e: identity_matrix(d)}, [G.e]
    while frontier:
        new = []
        for g in frontier:
            for s, S in images.items():
                h = G.mul(s, g)
                if h not in rho:
                    rho[h] = mat_mul(S, rho[g])
                    new.append(h)
        frontier = new
    assert len(rho) == G.order
    for g in G.elts:
        for h in G.elts:
            assert mat_eq(rho[G.mul(g, h)], mat_mul(rho[g], rho[h]))
    return rho


def permutation_representation(G, points, act):
    """The matrices of the permutation representation: rho(g) e_x = e_{g.x}."""
    index = {x: i for i, x in enumerate(points)}
    rho = {}
    for g in G.elts:
        M = [[0] * len(points) for _ in points]
        for x in points:
            M[index[act(g, x)]][index[x]] = 1
        rho[g] = M
    for g in G.elts:
        for h in G.elts:
            assert mat_eq(rho[G.mul(g, h)], mat_mul(rho[g], rho[h]))
    return rho


def character(rho):
    return {g: trace(M) for g, M in rho.items()}


def fl(a):
    return a.value() if isinstance(a, Cyc) else complex(a)


def cj(a):
    return a.conj() if isinstance(a, Cyc) else a


def inner(G, a, b):
    """(1/|G|) sum of a(g) conj(b(g)), as an exact number."""
    return sum((a[g] * cj(b[g]) for g in G.elts), 0) * Fraction(1, G.order)


def as_int(a):
    """A number known to be a whole number, as a Python int."""
    if isinstance(a, Cyc):
        n = round(a.value().real)
        assert a == n
        return n
    assert a == int(a)
    return int(a)


def is_class_function(G, a):
    return all(a[x] == a[cl[0]] for cl in G.classes() for x in cl)


def on_classes(G, a, reps):
    return [a[r] for r in reps]


def same_values(u, v):
    return len(u) == len(v) and all(a == b for a, b in zip(u, v))


def is_scalar(M):
    d = len(M)
    return all(M[i][j] == 0 for i in range(d) for j in range(d) if i != j) and all(M[i][i] == M[0][0] for i in range(d))


def check_character_values(G, rho):
    """The claims of grp.extensions.character-values for one representation."""
    chi = character(rho)
    d = len(rho[G.e])
    assert chi[G.e] == d
    assert is_class_function(G, chi)
    for g in G.elts:
        assert chi[G.inv[g]] == cj(chi[g])
        size = abs(fl(chi[g]))
        assert size <= d + 1e-9
        assert (abs(size - d) < 1e-9) == is_scalar(rho[g])
        assert (chi[g] == d) == mat_eq(rho[g], identity_matrix(d))
    return chi


def check_table(G, rows, reps):
    """rows: characters (dictionaries on G) claimed to be all the irreducible ones.

    Asserts: orthonormal rows, as many rows as classes, squares of degrees add to |G|, orthogonal
    columns weighted as in the lesson, degrees dividing |G|, and the sum over rows of
    chi(1) chi(g) equal to 0 for g not the identity.
    """
    classes = [G.class_of(r) for r in reps]
    assert len(classes) == len(G.classes()) and sum(len(c) for c in classes) == G.order
    for i, a in enumerate(rows):
        assert is_class_function(G, a)
        for j, b in enumerate(rows):
            assert inner(G, a, b) == (1 if i == j else 0)
    assert len(rows) == len(classes)
    degrees = [as_int(a[G.e]) for a in rows]
    assert sum(d * d for d in degrees) == G.order
    assert all(G.order % d == 0 for d in degrees)
    for r, cr in zip(reps, classes):
        for s in reps:
            col = sum((a[r] * cj(a[s]) for a in rows), 0)
            assert col == (Fraction(G.order, len(cr)) if s in cr else 0)
        if r != G.e:
            assert sum((a[G.e] * a[r] for a in rows), 0) == 0
    # where the class size is coprime to the degree, the value is 0 or of full absolute value
    for a in rows:
        for r, cr in zip(reps, classes):
            if gcd(len(cr), as_int(a[G.e])) == 1:
                assert a[r] == 0 or abs(abs(fl(a[r])) - as_int(a[G.e])) < 1e-9
    return degrees


def schur_relations(G, rho, sigma, same):
    """(1/|G|) sum_g sigma(g)_{ij} rho(g^-1)_{kl}: 0 if the two are not isomorphic,
    and delta_{il} delta_{jk} / d if sigma = rho."""
    d, dd = len(rho[G.e]), len(sigma[G.e])
    for i, j, k, l in product(range(dd), range(dd), range(d), range(d)):
        s = sum((sigma[g][i][j] * rho[G.inv[g]][k][l] for g in G.elts), 0) * Fraction(1, G.order)
        if same:
            assert s == (Fraction(1, d) if (i == l and j == k) else 0)
        else:
            assert s == 0


def scale(lam, rho):
    return {g: [[lam[g] * a for a in row] for row in M] for g, M in rho.items()}


def sum_zero_part(G, rho):
    """The character of the sum-zero subspace of a permutation representation: pi - 1.

    Checked through explicit matrices on the basis e_0 - e_i of that subspace."""
    n = len(rho[G.e])
    out = {}
    for g, M in rho.items():
        # image of e_0 - e_i written in the basis e_0 - e_j (j = 1..n-1): coefficient of e_0 - e_j is -(entry at e_j)
        N = [[0] * (n - 1) for _ in range(n - 1)]
        for i in range(1, n):
            col = [M[r][0] - M[r][i] for r in range(n)]
            assert sum(col) == 0
            for j in range(1, n):
                N[j - 1][i - 1] = -col[j]
        out[g] = N
    for g in G.elts:
        for h in G.elts:
            assert mat_eq(out[G.mul(g, h)], mat_mul(out[g], out[h]))
    return out


def rank_of_average(G, rho):
    d = len(rho[G.e])
    S = [[sum((rho[g][i][j] for g in G.elts), 0) for j in range(d)] for i in range(d)]
    return Matrix(S).rank()


def count_orbits(G, points, act):
    seen, n = set(), 0
    for x in points:
        if x not in seen:
            n += 1
            seen |= {act(g, x) for g in G.elts}
    return n


def on_point(g, x):
    return g[x]


def on_pair(g, xy):
    return (g[xy[0]], g[xy[1]])


def linear_characters(G, n):
    """All homomorphisms G -> the n-th roots of unity, by brute force over images of the generators."""
    found = []
    for choice in product(range(n), repeat=len(G.gens)):
        lam, frontier, ok = {G.e: 0}, [G.e], True
        while frontier and ok:
            new = []
            for g in frontier:
                for s, k in zip(G.gens, choice):
                    h = G.mul(s, g)
                    v = (k + lam[g]) % n
                    if h not in lam:
                        lam[h] = v
                        new.append(h)
                    elif lam[h] != v:
                        ok = False
            frontier = new
        if ok and all(lam[G.mul(g, h)] == (lam[g] + lam[h]) % n for g in G.elts for h in G.elts):
            found.append({g: root(n, k) for g, k in lam.items()})
    return found


def exponent(G):
    m = 1
    for g in G.elts:
        k = G.elt_order(g)
        m = m * k // gcd(m, k)
    return m


# =================================================================================================
# The groups
# =================================================================================================
C3 = perm_group(3, perm(3, (1, 2, 3)))
S3 = perm_group(3, perm(3, (1, 2)), perm(3, (1, 2, 3)))
S4 = perm_group(4, perm(4, (1, 2)), perm(4, (1, 2, 3, 4)))
A4 = perm_group(4, perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4)))
A5 = perm_group(5, perm(5, (1, 2, 3)), perm(5, (1, 2, 3, 4, 5)))
r4, s4 = perm(4, (1, 2, 3, 4)), perm(4, (2, 4))
D4 = perm_group(4, r4, s4)
assert (C3.order, S3.order, S4.order, A4.order, A5.order, D4.order) == (3, 6, 24, 12, 60, 8)

# Q_8 as pairs (sign, unit): unit 0, 1, 2, 3 stands for 1, i, j, k.
_QT = {(0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
       (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
       (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
       (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0)}


def qmul(a, b):
    s, u = _QT[(a[1], b[1])]
    return (a[0] * b[0] * s, u)


Q8 = Group([(1, 1), (1, 2)], qmul, (1, 0))
assert Q8.order == 8
for a, b, c in product(Q8.elts, repeat=3):
    assert qmul(qmul(a, b), c) == qmul(a, qmul(b, c))
qi, qj, qk, qm = (1, 1), (1, 2), (1, 3), (-1, 0)
assert qmul(qi, qi) == qmul(qj, qj) == qmul(qk, qk) == qm and qmul(qi, qj) == qk

w = root(3)
assert w * w * w == 1 and not (w == 1) and 1 + w + w * w == 0

# --- grp.extensions.pair-tables-of-c3-and-s3 ---------------------------------------------------
c = perm(3, (1, 2, 3))
c3_rows = [{C3.e: root(3, 0), c: root(3, k), pmul(c, c): root(3, 2 * k)} for k in range(3)]
for k, row in enumerate(c3_rows):
    for g in C3.elts:
        for h in C3.elts:
            assert row[pmul(g, h)] == row[g] * row[h]          # each row is a homomorphism
check_table(C3, c3_rows, [C3.e, c, pmul(c, c)])
assert 1 + w + w * w == 0                                        # the computation shown in the pair

t12, c123 = perm(3, (1, 2)), perm(3, (1, 2, 3))
s3_reps = [S3.e, t12, c123]
assert [len(S3.class_of(r)) for r in s3_reps] == [1, 3, 2]
s3_perm = permutation_representation(S3, [0, 1, 2], on_point)
pi3 = character(s3_perm)
assert on_classes(S3, pi3, s3_reps) == [3, 1, 0]
s3_std = sum_zero_part(S3, s3_perm)
chi_std = check_character_values(S3, s3_std)
assert on_classes(S3, chi_std, s3_reps) == [2, 0, -1]
s3_triv = {g: 1 for g in S3.elts}
s3_sign = {g: (1 if len(S3.class_of(g)) != 3 else -1) for g in S3.elts}
for g in S3.elts:
    for h in S3.elts:
        assert s3_sign[pmul(g, h)] == s3_sign[g] * s3_sign[h]
assert on_classes(S3, s3_sign, s3_reps) == [1, -1, 1]
s3_rows = [s3_triv, s3_sign, chi_std]
assert check_table(S3, s3_rows, s3_reps) == [1, 1, 2]
# the three weighted sums written out in the pair
assert 1 * 1 * 1 + 3 * 1 * (-1) + 2 * 1 * 1 == 0
assert 1 * 1 * 2 + 3 * 1 * 0 + 2 * 1 * (-1) == 0
assert 1 * 2 * 2 + 3 * 0 * 0 + 2 * (-1) * (-1) == 6
done("grp.extensions.pair-tables-of-c3-and-s3")

# --- more representations used below -------------------------------------------------------------
s4_reps = [S4.e, perm(4, (1, 2)), perm(4, (1, 2), (3, 4)), perm(4, (1, 2, 3)), perm(4, (1, 2, 3, 4))]
assert [len(S4.class_of(r)) for r in s4_reps] == [1, 6, 3, 8, 6]
s4_perm = permutation_representation(S4, [0, 1, 2, 3], on_point)
pi4 = character(s4_perm)
assert on_classes(S4, pi4, s4_reps) == [4, 2, 0, 1, 0]
s4_std = sum_zero_part(S4, s4_perm)
chi4_std = check_character_values(S4, s4_std)
s4_triv = {g: 1 for g in S4.elts}
s4_sign = {g: (-1 if len(S4.class_of(g)) == 6 else 1) for g in S4.elts}
for g in S4.elts:
    for h in S4.elts:
        assert s4_sign[pmul(g, h)] == s4_sign[g] * s4_sign[h]
s4_std_sign = scale(s4_sign, s4_std)
for g in S4.elts:
    for h in S4.elts:
        assert mat_eq(s4_std_sign[pmul(g, h)], mat_mul(s4_std_sign[g], s4_std_sign[h]))
chi4_std_sign = check_character_values(S4, s4_std_sign)
# the three ways of splitting four points into two pairs
partitions = [frozenset([frozenset([0, 1]), frozenset([2, 3])]), frozenset([frozenset([0, 2]), frozenset([1, 3])]),
              frozenset([frozenset([0, 3]), frozenset([1, 2])])]


def on_partition(g, P):
    return frozenset(frozenset(g[i] for i in block) for block in P)


s4_on_partitions = permutation_representation(S4, partitions, on_partition)
pi_part = character(s4_on_partitions)
assert on_classes(S4, pi_part, s4_reps) == [3, 1, 3, 0, 1]
s4_two = sum_zero_part(S4, s4_on_partitions)
chi4_two = check_character_values(S4, s4_two)
s4_rows = [s4_triv, s4_sign, chi4_two, chi4_std, chi4_std_sign]

# D_4 and Q_8
d4_reps = [D4.e, pmul(r4, r4), r4, s4, pmul(r4, s4)]
assert [sorted(D4.class_of(x)) for x in d4_reps] == [
    [D4.e], [pmul(r4, r4)], sorted([r4, pmul(r4, pmul(r4, r4))]),
    sorted([s4, pmul(pmul(r4, r4), s4)]), sorted([pmul(r4, s4), pmul(pmul(r4, pmul(r4, r4)), s4)])]
i4 = root(4)
d4_two = representation(D4, {r4: [[i4, 0], [0, -i4]], s4: [[0, 1], [1, 0]]})
q8_two = representation(Q8, {qi: [[i4, 0], [0, -i4]], qj: [[0, -1], [1, 0]]})
q8_reps = [(1, 0), qm, qi, qj, qk]
assert [sorted(Q8.class_of(x)) for x in q8_reps] == [[(1, 0)], [(-1, 0)], [(-1, 1), (1, 1)], [(-1, 2), (1, 2)],
                                                    [(-1, 3), (1, 3)]]

# A_4
a4_c, a4_v = perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4))
a4_reps = [A4.e, a4_v, a4_c, pmul(a4_c, a4_c)]
assert [len(A4.class_of(x)) for x in a4_reps] == [1, 3, 4, 4]
assert pmul(a4_c, a4_c) not in A4.class_of(a4_c)
a4_perm = permutation_representation(A4, [0, 1, 2, 3], on_point)
a4_std = sum_zero_part(A4, a4_perm)

# --- grp.extensions.character ----------------------------------------------------------------------
# traces are class functions, the degree is the value at e, direct sums add, and for a line the
# character is the homomorphism itself
for G, rho in [(S3, s3_std), (S3, s3_perm), (S4, s4_std), (S4, s4_two), (D4, d4_two), (Q8, q8_two), (A4, a4_std)]:
    chi = character(rho)
    assert is_class_function(G, chi) and chi[G.e] == len(rho[G.e])
assert all(pi3[g] == 1 + chi_std[g] for g in S3.elts)            # C^3 = constants + sum-zero plane
assert inner(S3, pi3, s3_triv) == 1 and inner(S3, pi3, pi3) == 2
assert inner(S3, chi_std, chi_std) == 1
done("grp.extensions.character (instances only)")

# --- grp.extensions.character-values ---------------------------------------------------------------
for G, rho in [(S3, s3_std), (S3, s3_perm), (S4, s4_std), (S4, s4_std_sign), (S4, s4_two), (S4, s4_perm),
               (D4, d4_two), (Q8, q8_two), (A4, a4_std)]:
    check_character_values(G, rho)
# eigenvalues of the 3-cycle on the sum-zero plane are w and w^2: trace -1 and determinant 1
M = s3_std[c123]
assert trace(M) == -1 and M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1 and w + w * w == -1 and w * w * w == 1
done("grp.extensions.character-values (instances only)")

# --- grp.extensions.fixed-space-dimension -----------------------------------------------------------
for G, rho, expected in [(S3, s3_perm, 1), (S3, s3_std, 0), (S4, s4_perm, 1), (S4, s4_std, 0),
                         (S4, s4_on_partitions, 1), (D4, d4_two, 0), (Q8, q8_two, 0)]:
    chi = character(rho)
    avg = sum((chi[g] for g in G.elts), 0) * Fraction(1, G.order)
    assert avg == expected
    if all(not isinstance(a, Cyc) for M in rho.values() for row in M for a in row):
        assert rank_of_average(G, rho) == expected
done("grp.extensions.fixed-space-dimension (instances only)")

# --- grp.extensions.hom-representation ----------------------------------------------------------------
# the trace of T -> sigma(g) T rho(g)^-1 on matrix units is the sum of sigma(g)_jj rho(g^-1)_ii
for G, rho, sigma in [(S3, s3_std, s3_perm), (S3, s3_perm, s3_std), (S4, s4_std, s4_two), (Q8, q8_two, q8_two)]:
    chi_v, chi_w = character(rho), character(sigma)
    d, dd = len(rho[G.e]), len(sigma[G.e])
    for g in G.elts:
        A_inv, B = rho[G.inv[g]], sigma[g]
        tr = 0
        for i in range(d):
            for j in range(dd):
                # E_ji has a 1 in row j, column i; the (j, i) entry of B E_ji A_inv is B[j][j] * A_inv[i][i]
                tr = tr + B[j][j] * A_inv[i][i]
        assert tr == cj(chi_v[g]) * chi_w[g]
# dimension of the space of homomorphisms: C^3 of S_3 to itself has 2 = 1 + 1
assert inner(S3, pi3, pi3) == 2
done("grp.extensions.hom-representation (instances only)")

# --- grp.extensions.character-orthogonality ---------------------------------------------------------
schur_relations(S3, s3_std, s3_std, True)
schur_relations(S4, s4_std, s4_std, True)
schur_relations(S4, s4_two, s4_two, True)
schur_relations(S4, s4_std_sign, s4_std_sign, True)
schur_relations(S4, s4_std, s4_std_sign, False)
schur_relations(S4, s4_std, s4_two, False)
schur_relations(S4, s4_two, s4_std_sign, False)
schur_relations(D4, d4_two, d4_two, True)
schur_relations(Q8, q8_two, q8_two, True)
assert check_table(S4, s4_rows, s4_reps) == [1, 1, 2, 3, 3]
done("grp.extensions.character-orthogonality (instances only)")

# --- grp.extensions.character-determines-representation -----------------------------------------------


def multiplicities(G, chi, rows):
    return [inner(G, chi, a) for a in rows]


def class_function(G, reps, values):
    out = {}
    for r, v in zip(reps, values):
        for x in G.class_of(r):
            out[x] = v
    return out


assert multiplicities(S3, pi3, s3_rows) == [1, 0, 1]
assert inner(S3, pi3, pi3) == 1 + 1
assert multiplicities(S4, pi4, s4_rows) == [1, 0, 0, 1, 0]
done("grp.extensions.character-determines-representation (instances only)")

# --- grp.extensions.linear-characters ------------------------------------------------------------------
H27 = Group([(1, 0, 0), (0, 1, 0)], lambda a, b: ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2] + a[0] * b[1]) % 3),
            (0, 0, 0))
M27 = Group([(1, 0), (0, 1)], lambda a, b: ((a[0] + pow(4, a[1], 9) * b[0]) % 9, (a[1] + b[1]) % 3), (0, 0))
D5 = perm_group(5, perm(5, (1, 2, 3, 4, 5)), perm(5, (2, 5), (3, 4)))
assert (H27.order, M27.order, D5.order) == (27, 27, 10)
assert not H27.is_abelian() and not M27.is_abelian()
assert exponent(H27) == 3 and exponent(M27) == 9
for G, index in [(C3, 3), (S3, 2), (A4, 3), (D4, 4), (Q8, 4), (S4, 2), (D5, 2), (H27, 9), (M27, 9), (A5, 1)]:
    Gd = G.derived()
    assert G.order // Gd.order == index
    if G.order <= 27:
        lin = linear_characters(G, exponent(G))
        assert len(lin) == index
done("grp.extensions.linear-characters (instances only)")

# --- grp.extensions.new-characters-from-old -------------------------------------------------------------
# twisting by a linear character: the product of the 3-dimensional character of S_4 with the sign
assert all(chi4_std_sign[g] == s4_sign[g] * chi4_std[g] for g in S4.elts)
assert inner(S4, chi4_std_sign, chi4_std_sign) == 1 and inner(S4, chi4_std_sign, chi4_std) == 0
# lifting from a quotient: the 2-dimensional representation of S_4 has kernel V_4 and image of order 6
ker = [g for g in S4.elts if mat_eq(s4_two[g], identity_matrix(2))]
V4 = sorted([S4.e, perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))])
assert sorted(ker) == V4
assert on_classes(S4, chi4_two, s4_reps) == [2, 0, 2, -1, 0]
done("grp.extensions.new-characters-from-old (instances only)")

# --- grp.extensions.permutation-character ---------------------------------------------------------------
for G, points, act in [(S3, [0, 1, 2], on_point), (S4, [0, 1, 2, 3], on_point), (A4, [0, 1, 2, 3], on_point),
                       (D4, [0, 1, 2, 3], on_point), (S4, partitions, on_partition),
                       (S4, [(a, b) for a in range(4) for b in range(4)], on_pair)]:
    rho = permutation_representation(G, points, act)
    pi = character(rho)
    assert all(pi[g] == sum(1 for x in points if act(g, x) == x) for g in G.elts)
    orbits = count_orbits(G, points, act)
    assert sum(pi[g] for g in G.elts) == orbits * G.order
    assert rank_of_average(G, rho) == orbits
# the regular character and the multiplicities in it
for G, rows in [(S3, s3_rows), (S4, s4_rows), (C3, c3_rows)]:
    reg = {g: (G.order if g == G.e else 0) for g in G.elts}
    regular = permutation_representation(G, G.elts, G.mul)
    assert all(character(regular)[g] == reg[g] for g in G.elts)
    assert [inner(G, reg, a) for a in rows] == [a[G.e] for a in rows]
    assert sum(a[G.e] * a[G.e] for a in rows) == G.order
    for g in G.elts:
        if g != G.e:
            assert sum((a[G.e] * a[g] for a in rows), 0) == 0
done("grp.extensions.permutation-character (instances only)")

# --- grp.extensions.character-table-facts -----------------------------------------------------------------
# asserted table by table by check_table: S_3, S_4 and C_3 above; D_4, Q_8, A_4, D_n and order 27 below
done("grp.extensions.character-table-facts (instances only: the tables in this script)")

# --- grp.extensions.eg-table-of-s4 --------------------------------------------------------------------------
assert [on_classes(S4, a, s4_reps) for a in s4_rows] == [
    [1, 1, 1, 1, 1], [1, -1, 1, 1, -1], [2, 0, 2, -1, 0], [3, 1, -1, 0, -1], [3, -1, -1, 0, 1]]
assert 1 + 1 + 4 + 9 + 9 == 24
assert inner(S4, chi4_std, chi4_std) == 1 and inner(S4, chi4_two, chi4_two) == 1
assert Fraction(1 * 9 + 6 * 1 + 3 * 1 + 8 * 0 + 6 * 1, 24) == 1
assert Fraction(1 * 4 + 6 * 0 + 3 * 4 + 8 * 1 + 6 * 0, 24) == 1
done("grp.extensions.eg-table-of-s4")

# --- grp.extensions.eg-decomposing-by-inner-products ---------------------------------------------------------
reg3 = class_function(S3, s3_reps, [6, 0, 0])
assert multiplicities(S3, reg3, s3_rows) == [1, 1, 2]
pairs_pts = [(a, b) for a in range(3) for b in range(3)]
pi9 = character(permutation_representation(S3, pairs_pts, on_pair))
assert on_classes(S3, pi9, s3_reps) == [9, 1, 0]
assert multiplicities(S3, pi9, s3_rows) == [2, 1, 3]
assert inner(S3, pi9, pi9) == 4 + 1 + 9
done("grp.extensions.eg-decomposing-by-inner-products")

# --- grp.extensions.prime-power-class (instances only) --------------------------------------------------------


def is_prime_power(n):
    if n < 2:
        return False
    p = next(q for q in range(2, n + 1) if n % q == 0)
    while n % p == 0:
        n //= p
    return n == 1


assert sorted(len(cl) for cl in A5.classes()) == [1, 12, 12, 15, 20]
assert not any(is_prime_power(len(cl)) for cl in A5.classes())
# small groups that do have such a class are not simple: each has a proper non-trivial normal subgroup
for G in [S3, S4, A4, D4, Q8, D5, H27, M27]:
    assert any(is_prime_power(len(cl)) for cl in G.classes())
    Gd = G.derived()
    assert Gd.order < G.order and (Gd.order > 1 or G.order > 1)
done("grp.extensions.prime-power-class (instances only)")

# --- grp.solvable.burnside-paqb.proof-prime-power-class (the step on class sizes, instances) -----------------
P2 = S4.subgroup([perm(4, (1, 2, 3, 4)), perm(4, (1, 3))])
assert P2.order == 8
ZP = [z for z in P2.elts if all(pmul(z, g) == pmul(g, z) for g in P2.elts)]
assert sorted(ZP) == sorted([S4.e, perm(4, (1, 3), (2, 4))])
assert len(S4.class_of(perm(4, (1, 3), (2, 4)))) == 3
P3 = S4.subgroup([perm(4, (1, 2, 3))])
assert P3.order == 3 and len(S4.class_of(perm(4, (1, 2, 3)))) == 8
PA = A4.subgroup([perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4))])
assert PA.order == 4 and all(len(A4.class_of(z)) == 3 for z in PA.elts if z != A4.e)
assert all(len(A4.class_of(z)) == 4 for z in [a4_c, pmul(a4_c, a4_c)])
done("grp.solvable.burnside-paqb.proof-prime-power-class (instances only)")

# --- grp.extensions.false-character-table-determines-group; x.grp.extensions.characters.02 -------------------
d4_lin = linear_characters(D4, 2)
q8_lin = linear_characters(Q8, 2)
assert len(d4_lin) == 4 and len(q8_lin) == 4
d4_rows = d4_lin + [check_character_values(D4, d4_two)]
q8_rows = q8_lin + [check_character_values(Q8, q8_two)]
assert check_table(D4, d4_rows, d4_reps) == [1, 1, 1, 1, 2]
assert check_table(Q8, q8_rows, q8_reps) == [1, 1, 1, 1, 2]
claimed_d4 = [[1, 1, 1, 1, 1], [1, 1, 1, -1, -1], [1, 1, -1, 1, -1], [1, 1, -1, -1, 1], [2, -2, 0, 0, 0]]


def table_matches(G, rows, reps, claimed):
    values = [on_classes(G, a, reps) for a in rows]
    return any(all(same_values(values[p[i]], claimed[i]) for i in range(len(claimed)))
               for p in permutations(range(len(rows))))


assert table_matches(D4, d4_rows, d4_reps, claimed_d4)
assert table_matches(Q8, q8_rows, q8_reps, claimed_d4)
assert sum(1 for g in D4.elts if D4.elt_order(g) == 2) == 5
assert sum(1 for g in Q8.elts if Q8.elt_order(g) == 2) == 1
done("grp.extensions.false-character-table-determines-group")
done("x.grp.extensions.characters.02")

# --- grp.extensions.false-three-primes-solvable ---------------------------------------------------------------
assert A5.order == 60 == 2 ** 2 * 3 * 5 and A5.derived().order == 60
done("grp.extensions.false-three-primes-solvable")

# --- grp.extensions.false-full-value-only-at-identity -----------------------------------------------------------
chi_q = character(q8_two)
assert chi_q[qm] == -2 and mat_eq(q8_two[qm], [[-1, 0], [0, -1]])
assert s3_sign[t12] == -1 and abs(s3_sign[t12]) == 1
done("grp.extensions.false-full-value-only-at-identity")

# --- grp.extensions.false-norm-one-test-over-the-reals ----------------------------------------------------------
Mrot = [[0, -1], [1, -1]]
assert mat_eq(mat_mul(Mrot, mat_mul(Mrot, Mrot)), identity_matrix(2)) and not mat_eq(Mrot, identity_matrix(2))
rot = representation(C3, {c: Mrot})
chi_rot = character(rot)
assert [chi_rot[g] for g in [C3.e, c, pmul(c, c)]] == [2, -1, -1]
assert inner(C3, chi_rot, chi_rot) == 2
assert trace(Mrot) ** 2 - 4 * 1 == -3                      # discriminant of x^2 + x + 1: no real eigenvalue
assert [inner(C3, chi_rot, a) for a in c3_rows] == [0, 1, 1]
done("grp.extensions.false-norm-one-test-over-the-reals")

# --- grp.extensions.false-norm-one-class-function-is-a-character ---------------------------------------------------
neg = {g: -s3_sign[g] for g in S3.elts}
assert inner(S3, neg, neg) == 1 and neg[S3.e] == -1
mixed = {g: s3_triv[g] + s3_sign[g] - chi_std[g] for g in S3.elts}
assert on_classes(S3, mixed, s3_reps) == [0, 0, 3] and inner(S3, mixed, mixed) == 3
done("grp.extensions.false-norm-one-class-function-is-a-character")

# --- x.grp.extensions.characters.01 -------------------------------------------------------------------------------
assert multiplicities(S3, class_function(S3, s3_reps, [4, 0, 1]), s3_rows) == [1, 1, 1]
assert multiplicities(S3, class_function(S3, s3_reps, [5, -1, -1]), s3_rows) == [0, 1, 2]
bad = multiplicities(S3, class_function(S3, s3_reps, [3, 1, 1]), s3_rows)
assert bad == [Fraction(4, 3), Fraction(1, 3), Fraction(2, 3)]
done("x.grp.extensions.characters.01")

# --- x.grp.extensions.characters.03: the table of A_4 ---------------------------------------------------------------
a4_lin = linear_characters(A4, 3)
assert len(a4_lin) == 3
lam = next(a for a in a4_lin if a[a4_c] == w)
lam2 = next(a for a in a4_lin if a[a4_c] == w * w)
a4_triv = next(a for a in a4_lin if a[a4_c] == 1)
chi_a4 = check_character_values(A4, a4_std)
a4_rows = [a4_triv, lam, lam2, chi_a4]
assert check_table(A4, a4_rows, a4_reps) == [1, 1, 1, 3]
claimed_a4 = [[1, 1, 1, 1], [1, 1, w, w * w], [1, 1, w * w, w], [3, -1, 0, 0]]
assert all(same_values(on_classes(A4, a, a4_reps), row) for a, row in zip(a4_rows, claimed_a4))
assert sorted(A4.class_of(a4_c)) == sorted([perm(4, (1, 2, 3)), perm(4, (1, 3, 4)), perm(4, (1, 4, 2)), perm(4, (2, 4, 3))])
assert A4.derived().order == 4
done("x.grp.extensions.characters.03")

# --- x.grp.extensions.characters.04: S_4 on four points ---------------------------------------------------------------
assert inner(S4, pi4, s4_triv) == 1 and inner(S4, pi4, pi4) == 2
assert Fraction(1 * 16 + 6 * 4 + 3 * 0 + 8 * 1 + 6 * 0, 24) == 2
assert count_orbits(S4, [(a, b) for a in range(4) for b in range(4)], on_pair) == 2
done("x.grp.extensions.characters.04")

# --- x.grp.extensions.characters.05: non-abelian groups of order p^3 --------------------------------------------------
for G, p in [(D4, 2), (Q8, 2), (H27, 3), (M27, 3)]:
    assert G.order == p ** 3 and not G.is_abelian()
    assert len(G.centre()) == p and G.derived().order == p
    assert len(G.classes()) == p * p + p - 1
    assert sorted(len(cl) for cl in G.classes()) == [1] * p + [p] * (p * p - 1)
    assert p * p * 1 + (p - 1) * p * p == p ** 3
    # an abelian subgroup of index p: the centre together with one more element
    x = next(g for g in G.elts if g not in G.centre())
    A = G.subgroup(G.centre() + [x])
    assert A.order == p * p and A.is_abelian()
# the faithful characters of degree 3 of the Heisenberg group of order 27, built on functions on F_3
z3 = (0, 0, 1)
for G in [H27]:
    X = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]                     # (1,0,0): shift
    Y = [[1, 0, 0], [0, w, 0], [0, 0, w * w]]               # (0,1,0): multiply by powers of w
    rho = representation(G, {(1, 0, 0): X, (0, 1, 0): Y})
    chi = check_character_values(G, rho)
    assert inner(G, chi, chi) == 1 and chi[G.e] == 3
    assert all(chi[g] == 0 for g in G.elts if g not in G.centre())
    lin = linear_characters(G, 3)
    assert len(lin) == 9
    chibar = {g: cj(chi[g]) for g in G.elts}
    assert inner(G, chi, chibar) == 0
    reps27 = [cl[0] for cl in G.classes()]
    assert check_table(G, lin + [chi, chibar], reps27) == [1] * 9 + [3, 3]
done("x.grp.extensions.characters.05 (instances only)")

# --- x.grp.extensions.characters.06: two irreducible characters force order 2 -------------------------------------------
for G in [C3, S3, A4, D4, Q8, S4, D5, H27, A5]:
    assert len(G.classes()) > 2
C2 = perm_group(2, perm(2, (1, 2)))
assert len(C2.classes()) == 2
assert [n for n in range(2, 2000) if n % (n - 1) == 0] == [2]          # n - 1 divides n only for n = 2
done("x.grp.extensions.characters.06 (instances only)")

# --- x.grp.extensions.characters.07: a character vanishing off the identity ----------------------------------------------
for G, rows in [(S3, s3_rows), (S4, s4_rows)]:
    for m in (1, 2):
        chi = {g: (m * G.order if g == G.e else 0) for g in G.elts}
        assert inner(G, chi, rows[0]) == m
done("x.grp.extensions.characters.07 (instances only)")

# --- x.grp.extensions.characters.08: chi(1)^2 <= [G : Z(G)] -------------------------------------------------------------
for G, rows in [(S3, s3_rows), (S4, s4_rows), (D4, d4_rows), (Q8, q8_rows), (A4, a4_rows)]:
    z = len(G.centre())
    for a in rows:
        assert as_int(a[G.e]) ** 2 * z <= G.order
        assert all(abs(abs(fl(a[g])) - as_int(a[G.e])) < 1e-9 for g in G.centre())
assert 2 * 2 * 2 == 8                                      # equality for D_4 and Q_8
done("x.grp.extensions.characters.08")

# --- x.grp.extensions.characters.09: kernels of characters and the normal subgroups of S_4 -------------------------------
kernels = [sorted(g for g in S4.elts if a[g] == a[S4.e]) for a in s4_rows]
A4_in_S4 = sorted(g for g in S4.elts if s4_sign[g] == 1)
assert kernels[0] == S4.elts and kernels[1] == A4_in_S4 and kernels[2] == V4
assert kernels[3] == [S4.e] and kernels[4] == [S4.e]
normal = []
classes4 = S4.classes()
for mask in product([0, 1], repeat=len(classes4)):
    union = sorted(x for use, cl in zip(mask, classes4) if use for x in cl)
    if S4.e in union and all(pmul(a, b) in union for a in union for b in union):
        normal.append(union)
assert sorted(normal, key=len) == [[S4.e], V4, A4_in_S4, S4.elts]
done("x.grp.extensions.characters.09")

# --- x.grp.extensions.characters.10: the flawed check -------------------------------------------------------------------
assert Fraction(2 ** 2 + 0 ** 2 + (-1) ** 2, 3) == Fraction(5, 3)          # the wrong value of step (2)
assert Fraction(1 * 4 + 3 * 0 + 2 * 1, 6) == 1                              # the right value
done("x.grp.extensions.characters.10")

# --- x.grp.extensions.characters.11: the class of an element in the centre of a Sylow subgroup ---------------------------
D6 = perm_group(6, perm(6, (1, 2, 3, 4, 5, 6)), perm(6, (2, 6), (3, 5)))
assert D6.order == 12
for G, p, q in [(S4, 2, 3), (S4, 3, 2), (A4, 2, 3), (A4, 3, 2), (S3, 2, 3), (S3, 3, 2), (D6, 2, 3), (D6, 3, 2),
                (D5, 2, 5), (D5, 5, 2)]:
    pa = 1
    while G.order % (pa * p) == 0:
        pa *= p
    qb = G.order // pa
    assert is_prime_power(qb) or qb == 1
    # every element whose centraliser has order divisible by p^a has a class of size dividing q^b
    for g in G.elts:
        if len(G.centraliser(g)) % pa == 0:
            assert qb % len(G.class_of(g)) == 0
# part (b): a non-central element of the Sylow 2-subgroup P2 of S_4 whose class is not of 3-power size
t13 = perm(4, (1, 3))
assert t13 in P2.elts and t13 not in ZP and len(S4.class_of(t13)) == 6
assert pmul(t13, perm(4, (1, 2, 3, 4))) != pmul(perm(4, (1, 2, 3, 4)), t13)
done("x.grp.extensions.characters.11")

# --- x.grp.extensions.characters.12: the two matrices in the solution -----------------------------------------------------
A1, A2 = [[1, 1], [0, 0]], [[-1, 0], [0, 0]]
N = [[A1[i][j] + A2[i][j] for j in range(2)] for i in range(2)]
assert N == [[0, 1], [0, 0]] and mat_mul(N, N) == [[0, 0], [0, 0]]          # nilpotent, not zero: no basis of eigenvectors
assert trace(A1) == 1 and A1[0][0] * A1[1][1] - A1[0][1] * A1[1][0] == 0   # eigenvalues 1 and 0
done("x.grp.extensions.characters.12 (the example in the solution only)")

# --- x.grp.extensions.characters.13: lists of degrees ---------------------------------------------------------------------
assert sorted(len(cl) for cl in D5.classes()) == [1, 2, 2, 5]
assert D5.order // D5.derived().order == 2 and 1 + 1 + 4 + 4 == 10
assert 1 + 1 + 1 + 4 == 7 and 1 + 1 + 1 + 9 == 12 and 6 * 1 + 4 == 10 and 10 % 6 != 0 and 1 + 4 + 9 == 14
assert A4.order // A4.derived().order == 3
done("x.grp.extensions.characters.13")

# --- x.grp.extensions.characters.15: columns ------------------------------------------------------------------------------
# asserted for every table by check_table
done("x.grp.extensions.characters.15 (instances: every table in this script)")

# --- x.grp.extensions.characters.16: the tables of the dihedral groups -----------------------------------------------------
for n in range(3, 10):
    rn = perm(n, tuple(range(1, n + 1)))
    sn = perm(n, *[(k, n + 2 - k) for k in range(2, n // 2 + 2) if k < n + 2 - k])
    Dn = perm_group(n, rn, sn)
    assert Dn.order == 2 * n
    assert pmul(sn, pmul(rn, sn)) == Dn.inv[rn]
    lin = linear_characters(Dn, 2)
    assert len(lin) == (2 if n % 2 else 4)
    assert Dn.order // Dn.derived().order == len(lin)
    z = root(n)
    rows = list(lin)
    ks = [k for k in range(1, n) if 2 * k < n]
    assert len(ks) == ((n - 1) // 2 if n % 2 else n // 2 - 1)
    for k in ks:
        rho = representation(Dn, {rn: [[root(n, k), 0], [0, root(n, -k)]], sn: [[0, 1], [1, 0]]})
        chi = check_character_values(Dn, rho)
        assert inner(Dn, chi, chi) == 1
        g = Dn.e
        for j in range(n):
            assert chi[g] == root(n, j * k) + root(n, -j * k)        # 2 cos(2 pi j k / n)
            assert chi[pmul(sn, g)] == 0
            g = pmul(rn, g)
        rows.append(chi)
    repsn = [cl[0] for cl in Dn.classes()]
    assert len(repsn) == ((n + 3) // 2 if n % 2 else (n + 6) // 2)
    degs = check_table(Dn, rows, repsn)
    assert sum(d * d for d in degs) == 2 * n
done("x.grp.extensions.characters.16")

# --- x.grp.extensions.characters.17: permutation characters and orbits on pairs ---------------------------------------------
two_subsets = [frozenset(s) for s in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]]


def on_set(g, s):
    return frozenset(g[i] for i in s)


C4 = perm_group(4, r4)
found = []
for G, points, act in [(S3, [0, 1, 2], on_point), (S4, [0, 1, 2, 3], on_point), (A4, [0, 1, 2, 3], on_point),
                       (D4, [0, 1, 2, 3], on_point), (C4, [0, 1, 2, 3], on_point), (S4, two_subsets, on_set)]:
    pi = character(permutation_representation(G, points, act))
    pairs = [(x, y) for x in points for y in points]
    rank = count_orbits(G, pairs, lambda g, xy: (act(g, xy[0]), act(g, xy[1])))
    assert inner(G, pi, pi) == rank
    found.append(rank)
assert found == [2, 2, 2, 3, 4, 3]
# D_4 on the corners: pi = trivial + one linear character + the character of degree 2
pi_d4 = character(permutation_representation(D4, [0, 1, 2, 3], on_point))
assert sorted(as_int(inner(D4, pi_d4, a)) for a in d4_rows) == [0, 0, 1, 1, 1]
assert inner(D4, pi_d4, d4_rows[4]) == 1
# S_4 on the six 2-subsets: trivial + degree 2 + degree 3 (the sum-zero character of four points)
pi_6 = character(permutation_representation(S4, two_subsets, on_set))
assert multiplicities(S4, pi_6, s4_rows) == [1, 0, 1, 1, 0]
done("x.grp.extensions.characters.17")

# --- x.grp.extensions.characters.18: commuting pairs ------------------------------------------------------------------------
for G in [S3, D4, Q8, A4, S4, D5]:
    commuting = sum(1 for a in G.elts for b in G.elts if G.mul(a, b) == G.mul(b, a))
    assert commuting == G.order * len(G.classes())
assert 6 * 3 == 18 and 8 * 5 == 40
done("x.grp.extensions.characters.18")

# --- x.grp.extensions.characters.14: a class function orthogonal to all rows is zero (instances) ------------------------------
# the rows of each table are linearly independent and as many as the classes, so they span the class functions
for G, rows, reps in [(S3, s3_rows, s3_reps), (S4, s4_rows, s4_reps)]:
    assert Matrix([[a[r] for r in reps] for a in rows]).rank() == len(reps)
done("x.grp.extensions.characters.14 (instances only)")

print("all checks passed")
