"""Checks of the concrete claims in 09-free-abelian.md.

Run from the cluster directory: python3 checks/free_abelian.py
Needs sympy (pip install sympy) for exact determinants and rational solving.

Vectors of Z^n are tuples of int. A matrix "with columns v_1, ..., v_m" is built by cols(...).
Claims about infinite groups (Z^n, its subgroups, Q) are checked in one of two ways, and each
block says which: by exact algebra (a determinant, an integer inverse matrix, a symbolic identity),
or on a finite window of vectors or fractions, with the text proving the general statement.
Membership of a vector in a subgroup of Z^n given by generators is decided exactly, by an
integer echelon form computed here (not taken from a library), and is cross-checked on windows
against a brute-force search for integer coefficients.
"""
from fractions import Fraction
from itertools import product
from math import gcd

from sympy import Matrix, Rational, symbols, simplify


def done(unit):
    print("ok", unit)


def cols(*vs):
    """The integer matrix whose columns are the given vectors."""
    return Matrix([list(r) for r in zip(*vs)])


def det(*vs):
    return int(cols(*vs).det())


def window(n, r):
    return product(range(-r, r + 1), repeat=n)


# --- integer echelon form ---------------------------------------------------------------------

def echelon(gens):
    """Rows in echelon form generating the same subgroup of Z^n as gens (Euclid on each column).

    The returned rows r_1, ..., r_k have strictly increasing pivot columns and positive pivots, and
    entries above each pivot reduced into [0, pivot). This is a basis of the subgroup.
    """
    rows = [list(g) for g in gens if any(g)]
    if not rows:
        return []
    n = len(rows[0])
    out, col = [], 0
    while rows and col < n:
        # Euclid on column `col` among the remaining rows
        while True:
            nz = [r for r in rows if r[col] != 0]
            if len(nz) <= 1:
                break
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for j in range(n):
                    r[j] -= q * p[j]
            rows = [r for r in rows if any(r)]
        nz = [r for r in rows if r[col] != 0]
        if nz:
            p = nz[0]
            if p[col] < 0:
                p = [-x for x in p]
            rows = [r for r in rows if r is not nz[0] and any(r)]
            out.append(p)
        col += 1
    # reduce entries above pivots
    for i in range(len(out)):
        pc = next(j for j in range(n) if out[i][j])
        for k in range(i):
            q = out[k][pc] // out[i][pc]
            out[k] = [a - q * b for a, b in zip(out[k], out[i])]
    return [tuple(r) for r in out]


def member(v, ech):
    """Is v an integer combination of the echelon rows ech?"""
    v = list(v)
    for r in ech:
        pc = next(j for j in range(len(r)) if r[j])
        if v[pc] % r[pc]:
            return False
        q = v[pc] // r[pc]
        v = [a - q * b for a, b in zip(v, r)]
    return not any(v)


def brute_member(v, gens, r=6):
    """Search for integer coefficients in [-r, r]; a finite-window cross-check of member()."""
    for c in product(range(-r, r + 1), repeat=len(gens)):
        if all(sum(ci * g[j] for ci, g in zip(c, gens)) == v[j] for j in range(len(v))):
            return True
    return False


def coords(v, basis):
    """Coordinates of v in a basis of Q^n (exact rationals)."""
    return list(cols(*basis).solve(Matrix(v)))


def is_integral(xs):
    return all(Rational(x).q == 1 for x in xs)


# self-test of echelon/member against brute force on a few subgroups of Z^3
for gens in ([(1, 2, 3), (4, 5, 6), (7, 8, 9)], [(2, 0, 0), (1, 1, 0), (1, 0, 1)], [(2, 4), (6, 2)]):
    ech = echelon(gens)
    for v in window(len(gens[0]), 2):
        assert member(v, ech) == brute_member(v, gens, 4), (gens, v)


# --- grp.abelian.pair-a-basis-of-z2-and-q -----------------------------------------------------
u, v = (2, 1), (1, 1)
assert det(u, v) == 1
# every (x, y) is (x - y) u + (2y - x) v, and these are the only coordinates: exact algebra
x, y = symbols("x y")
a, b = x - y, 2 * y - x
assert simplify(2 * a + b - x) == 0 and simplify(a + b - y) == 0
assert cols(u, v).inv() == Matrix([[1, -1], [-1, 2]])  # integer inverse: coordinates are unique
assert all(is_integral(coords(w, [u, v])) for w in window(2, 6))
assert (1, 0) == tuple(1 * p - 1 * q for p, q in zip(u, v))
assert (0, 1) == tuple(-1 * p + 2 * q for p, q in zip(u, v))
u2, v2 = (2, 0), (0, 1)
assert det(u2, v2) == 2
assert coords((1, 0), [u2, v2]) == [Rational(1, 2), 0]
# their span is the set of (x, y) with x even (window), of index 2
span = echelon([u2, v2])
assert all(member(w, span) == (w[0] % 2 == 0) for w in window(2, 8))
# Q: (bc)(a/b) - (ad)(c/d) = 0 (symbolic), instance 2/3 and 5/4
A, B, C, D = symbols("A B C D", nonzero=True)
assert simplify(B * C * (A / B) - A * D * (C / D)) == 0
assert 15 * Fraction(2, 3) - 8 * Fraction(5, 4) == 0
# k * (a/b) = a/(2b) forces k = 1/2
assert Fraction(1, 2) * Fraction(2, 3) == Fraction(2, 3) / 2
done("grp.abelian.pair-a-basis-of-z2-and-q")


# --- grp.abelian.bases-and-unimodular-matrices (instances of the two proofs) ------------------
M = cols((3, 5), (1, 2))
assert M.det() == 1 and M.adjugate() == Matrix([[2, -1], [-5, 3]]) and M * M.adjugate() == Matrix.eye(2)
# Proof B's column operations on the columns (3, 5), (1, 2): first row 3, 1 -> 0, 1, then triangular
c1, c2 = [3, 5], [1, 2]
c1 = [p - 3 * q for p, q in zip(c1, c2)]  # c1 - 3 c2 = (0, -1)
assert c1 == [0, -1] and c2 == [1, 2]
# swap: lower triangular with columns (1, 2), (0, -1) and diagonal 1, -1
assert det((1, 2), (0, -1)) == -1
# e_2 = -(0, -1) = -v1 + 3 v2 and e_1 = (1, 2) - 2 e_2 = 2 v1 - 5 v2, the columns of M^(-1)
v1, v2 = (3, 5), (1, 2)
assert tuple(-p + 3 * q for p, q in zip(v1, v2)) == (0, 1)
assert tuple(2 * p - 5 * q for p, q in zip(v1, v2)) == (1, 0)
assert M.inv() == Matrix([[2, -1], [-5, 3]])
done("grp.abelian.bases-and-unimodular-matrices.proof-primes-and-column-operations (instance)")


# --- grp.abelian.eg-q-has-no-basis ------------------------------------------------------------
# window: every pair of non-zero rationals with numerators and denominators up to 6 has the relation
fr = [Fraction(p, q) for p in range(-6, 7) for q in range(1, 7) if p]
for s in fr:
    for t in fr:
        aa, bb, cc, dd = s.numerator, s.denominator, t.numerator, t.denominator
        assert bb * cc * s - aa * dd * t == 0 and bb * cc != 0 and aa * dd != 0
    # s/2 is not an integer multiple of s
    assert (s / 2) / s == Fraction(1, 2)
# the subgroup generated by 2/3 and 5/4 is (1/12) Z: 2/3 = 8/12, 5/4 = 15/12, 2*8 - 15 = 1
assert Fraction(2, 3) == Fraction(8, 12) and Fraction(5, 4) == Fraction(15, 12) and gcd(8, 15) == 1
assert 2 * Fraction(2, 3) - Fraction(5, 4) == Fraction(1, 12)
done("grp.abelian.eg-q-has-no-basis")


# --- grp.abelian.eg-basis-of-a-subgroup-of-z3 -------------------------------------------------
basisH = [(2, 0, 0), (1, 1, 0), (1, 0, 1)]
assert det(*basisH) == 2
inH = lambda w: sum(w) % 2 == 0
for w in window(3, 4):
    c = coords(w, basisH)
    assert is_integral(c) == inH(w), w
# the steps of Proof A: last coordinate of H is all of Z (d = 1, w = (1, 0, 1));
# H_0 = vectors of H with last coordinate 0 projects onto Z in the second coordinate, w' = (1, 1, 0);
# the vectors of H with the last two coordinates 0 are 2Z x 0 x 0
assert inH((1, 0, 1)) and not inH((0, 0, 1))
assert inH((1, 1, 0)) and not inH((0, 1, 0))
assert all(inH((t, 0, 0)) == (t % 2 == 0) for t in range(-8, 9))
# index 2: the vectors in [0, 2)^3 that lie in H are half of them; |Z^3 / H| = |det| = 2
assert sum(inH(w) for w in product(range(2), repeat=3)) == 4
# the explicit coordinates: (x, y, z) = (x - y - z)/2 (2, 0, 0) + y (1, 1, 0) + z (1, 0, 1)
for w in window(3, 4):
    if inH(w):
        xx, yy, zz = w
        assert (xx - yy - zz) % 2 == 0
        assert coords(w, basisH) == [Rational(xx - yy - zz, 2), yy, zz]
assert echelon(basisH) == [(1, 0, 1), (0, 1, 1), (0, 0, 2)]
done("grp.abelian.eg-basis-of-a-subgroup-of-z3")


# --- grp.abelian.eg-splitting-a-map-onto-z2 ---------------------------------------------------
f = lambda w: (w[0] + 2 * w[1] + 3 * w[2], w[1] + w[2])
assert f((1, 0, 0)) == (1, 0) and f((-3, 0, 1)) == (0, 1)
assert f((0, 0, 1)) == (3, 1)
k = (1, 1, -1)
assert f(k) == (0, 0)
# the kernel is Z k: on a window, f(w) = 0 exactly for the multiples of k
for w in window(3, 5):
    assert (f(w) == (0, 0)) == (w[0] == w[1] == -w[2])
assert det(k, (1, 0, 0), (-3, 0, 1)) == -1
# decomposition w = (w - s f w) + s f w for a window of w
s = lambda z: (z[0] - 3 * z[1], 0, z[1])
for w in window(3, 3):
    t = tuple(p - q for p, q in zip(w, s(f(w))))
    assert f(t) == (0, 0) and t[0] == t[1] == -t[2]
assert f((0, 1, 0)) == (2, 1) and s((2, 1)) == (-1, 0, 1)
assert tuple(p - q for p, q in zip((0, 1, 0), s((2, 1)))) == (1, 1, -1)
done("grp.abelian.eg-splitting-a-map-onto-z2")


# --- grp.abelian.false-independent-set-extends-to-basis ---------------------------------------
# det((2, 0), (c, d)) = 2d is even, never +-1 (window, and exact: 2d is even)
assert all(det((2, 0), w) % 2 == 0 for w in window(2, 6))
assert det((2, 0), (0, 1)) == 2
assert not member((1, 0), echelon([(2, 0), (0, 1)]))
# where the argument fails, first step: (1, 0) is not in <(2, 0)>, yet 2 (1, 0) - (2, 0) = 0
assert not member((1, 0), echelon([(2, 0)])) and tuple(2 * p - q for p, q in zip((1, 0), (2, 0))) == (0, 0)
done("grp.abelian.false-independent-set-extends-to-basis")


# --- grp.abelian.false-generating-set-contains-a-basis ----------------------------------------
assert 3 - 2 == 1 and 3 * 2 - 2 * 3 == 0
gen_Z = lambda S: gcd(*S) if S else 0  # the subgroup of Z generated by S is gcd(S) Z
assert gen_Z([2, 3]) == 1 and gen_Z([2]) == 2 and gen_Z([3]) == 3 and gen_Z([]) == 0
done("grp.abelian.false-generating-set-contains-a-basis")


# --- grp.abelian.false-full-rank-subgroup-is-whole --------------------------------------------
for n in range(1, 5):
    # 2Z^n has the basis 2e_1, ..., 2e_n, of determinant 2^n; the cosets are the 2^n parity patterns
    basis2 = [tuple(2 * (i == j) for j in range(n)) for i in range(n)]
    assert det(*basis2) == 2 ** n
    assert len({tuple(t % 2 for t in w) for w in window(n, 2)}) == 2 ** n
done("grp.abelian.false-full-rank-subgroup-is-whole")


# --- grp.abelian.false-zn-is-a-free-group -----------------------------------------------------
def compose(p, q):
    """(p q)(i) = p(q(i)), permutations of {0, 1, 2} as tuples."""
    return tuple(p[q[i]] for i in range(3))


t12, t23 = (1, 0, 2), (0, 2, 1)  # (1 2) and (2 3), points 1, 2, 3 written 0, 1, 2
assert compose(t12, t23) != compose(t23, t12)
assert compose(t12, t23) == (1, 2, 0) and compose(t23, t12) == (2, 0, 1)  # (1 2 3) and (1 3 2)
done("grp.abelian.false-zn-is-a-free-group")


# --- grp.abelian.false-every-surjection-splits ------------------------------------------------
# a homomorphism Z/2 -> Z sends 1 to an element t with 2t = 0, so t = 0 (window)
assert [t for t in range(-50, 51) if 2 * t == 0] == [0]
done("grp.abelian.false-every-surjection-splits")


# --- x.grp.abelian.free-abelian.01 ------------------------------------------------------------
assert det((3, 5), (1, 2)) == 1
assert det((2, 3), (4, 5)) == -2
assert all((2 * p + 4 * q) % 2 == 0 for p, q in window(2, 6))  # first coordinate always even
assert not member((1, 0), echelon([(2, 3), (4, 5)]))
assert det((1, 2, 3), (0, 1, 4), (5, 6, 0)) == 1
assert det((1, 1, 0), (0, 1, 1), (1, 0, 1)) == 2
assert not member((1, 0, 0), echelon([(1, 1, 0), (0, 1, 1), (1, 0, 1)]))
assert tuple(p - 2 * q + r for p, q, r in zip((1, 2), (3, 4), (5, 6))) == (0, 0)
done("x.grp.abelian.free-abelian.01")


# --- x.grp.abelian.free-abelian.02 ------------------------------------------------------------
assert det((5, 7), (2, 3)) == 1
assert 7 == 1 * 5 + 2 and 5 == 2 * 2 + 1 and 5 - 2 * 2 == 1 and 3 * 5 - 2 * 7 == 1
sols = {w for w in window(2, 20) if abs(det((5, 7), w)) == 1}
claimed = {tuple(e * p + t * q for p, q in zip((2, 3), (5, 7))) for e in (1, -1) for t in range(-10, 11)}
assert sols == {w for w in claimed if max(map(abs, w)) <= 20}
done("x.grp.abelian.free-abelian.02")


# --- x.grp.abelian.free-abelian.03 (instances) ------------------------------------------------
for p, q in window(2, 6):
    if (p, q) != (0, 0):
        extendable = any(abs(det((p, q), w)) == 1 for w in window(2, 7))
        assert extendable == (gcd(p, q) == 1)
done("x.grp.abelian.free-abelian.03")


# --- x.grp.abelian.free-abelian.04 (the instance (6, 10, 15)) ---------------------------------
assert 6 * 1 + 10 * 1 + 15 * (-1) == 1
uu, ww = (0, 1, 1), (1, 0, 1)
cross = (uu[1] * ww[2] - uu[2] * ww[1], uu[2] * ww[0] - uu[0] * ww[2], uu[0] * ww[1] - uu[1] * ww[0])
assert cross == (1, 1, -1)
assert det((6, 10, 15), uu, ww) == 1
# the Euclid steps of the solution, on (6, 10, 15)
steps = [(6, 10, 15), (6, 4, 15), (2, 4, 15), (2, 0, 15), (2, 0, 1), (0, 0, 1)]
assert gcd(6, 10, 15) == 1
for before, after in zip(steps, steps[1:]):
    diff = [i for i in range(3) if before[i] != after[i]]
    assert len(diff) == 1  # each step changes one coordinate by a multiple of another
    i = diff[0]
    assert any((after[i] - before[i]) % before[j] == 0 for j in range(3) if j != i and before[j])
done("x.grp.abelian.free-abelian.04")


# --- x.grp.abelian.free-abelian.05 ------------------------------------------------------------
gens5 = [(1, 2, 3), (4, 5, 6), (7, 8, 9)]
assert tuple(p - 4 * q for p, q in zip((4, 5, 6), (1, 2, 3))) == (0, -3, -6)
assert tuple(p - 7 * q for p, q in zip((7, 8, 9), (1, 2, 3))) == (0, -6, -12)
ech5 = echelon(gens5)
assert ech5 == [(1, 2, 3), (0, 3, 6)]
assert member((1, 2, 3), ech5) and member((0, 3, 6), ech5)
assert det((1, 2, 3), (4, 5, 6), (7, 8, 9)) == 0
assert tuple(2 * p - q for p, q in zip((1, 2, 3), (0, 3, 6))) == (2, 1, 0)
assert member((2, 1, 0), ech5) and not member((1, 1, 1), ech5) and not member((0, 1, 2), ech5)
for w in [(2, 1, 0), (1, 1, 1), (0, 1, 2)]:
    assert member(w, ech5) == brute_member(w, gens5, 5)
# (1, 2, 3) and (0, 3, 6) are independent: the 2 x 2 minor of the first two coordinates is 3
assert 1 * 3 - 2 * 0 == 3
# every element of H satisfies x - 2y + z = 0, and (1, 1, 1) does too, so the test is not just the plane
assert all(p - 2 * q + r == 0 for p, q, r in gens5) and 1 - 2 + 1 == 0
# in the basis (1, 0, -1), (0, 1, 2) of the plane lattice, H is generated by (1, 2) and (0, 3): index 3
P1, P2 = (1, 0, -1), (0, 1, 2)
assert tuple(1 * p + 2 * q for p, q in zip(P1, P2)) == (1, 2, 3)
assert tuple(0 * p + 3 * q for p, q in zip(P1, P2)) == (0, 3, 6)
assert det((1, 2), (0, 3)) == 3
for w in window(3, 4):
    if w[0] - 2 * w[1] + w[2] == 0:
        assert member(w, echelon([P1, P2]))
# Z^3 / H is Z x C_3: the gcd of the entries is 1 and the gcd of the 2 x 2 minors of the rows is 3
rows5 = Matrix([[1, 2, 3], [0, 3, 6]])
minors = [rows5.extract([0, 1], list(c)).det() for c in ((0, 1), (0, 2), (1, 2))]
assert minors == [3, 6, 3] and gcd(*[int(m) for m in minors]) == 3
done("x.grp.abelian.free-abelian.05")


# --- x.grp.abelian.free-abelian.06 (the concrete parts) ---------------------------------------
assert det((2, 0), (0, 2)) == 4
done("x.grp.abelian.free-abelian.06")


# --- x.grp.abelian.free-abelian.07 ------------------------------------------------------------
assert det((2, 0), (0, 1)) == 2 and 2 * (1, 0)[0] - 1 * (2, 0)[0] == 0
done("x.grp.abelian.free-abelian.07")


# --- x.grp.abelian.free-abelian.11 ------------------------------------------------------------
f4 = lambda w: (w[0] + w[1] + w[2] + w[3], w[0] - w[1] + 2 * w[2])
E = [tuple(int(i == j) for j in range(4)) for i in range(4)]
assert [f4(e) for e in E] == [(1, 1), (1, -1), (1, 2), (1, 0)]
assert f4((0, 0, 0, 1)) == (1, 0) and f4((1, 0, 0, -1)) == (0, 1)
k1, k2 = (1, 1, 0, -2), (-2, 0, 1, 1)
assert f4(k1) == (0, 0) and f4(k2) == (0, 0)
for w in window(4, 3):
    in_ker = f4(w) == (0, 0)
    # kernel = {(x2 - 2 x3, x2, x3, -2 x2 + x3)}: coordinates (x2, x3)
    assert in_ker == (w == tuple(w[1] * p + w[2] * q for p, q in zip(k1, k2)))
assert det(k1, k2, (0, 0, 0, 1), (1, 0, 0, -1)) == -1
done("x.grp.abelian.free-abelian.11")


# --- x.grp.abelian.free-abelian.12 ------------------------------------------------------------
def quotient_size(r, m, n):
    """|G / nG| for G = Z^r x C_m: nG = nZ^r x nC_m, so it is n^r |C_m / nC_m|."""
    nCm = {(n * t) % m for t in range(m)}
    return n ** r * (m // len(nCm))


assert quotient_size(1, 2, 2) == 4 and quotient_size(1, 2, 3) == 3
assert quotient_size(2, 6, 2) == 8 and quotient_size(2, 6, 3) == 27
assert quotient_size(4, 1, 3) == 81
# the windows behind nG = nZ^r x nC_m for r = 1: residues of Z modulo 2 and 3
assert {t % 2 for t in range(-6, 7)} == {0, 1} and {t % 3 for t in range(-6, 7)} == {0, 1, 2}
assert 6 % 6 == 0 and all((k * 1) % 6 for k in range(1, 6))  # (0, 0, 1) has order 6
done("x.grp.abelian.free-abelian.12")


# --- x.grp.abelian.free-abelian.13 ------------------------------------------------------------
three = [(2, 0), (0, 3), (1, 1)]
assert det(three[0], three[1]) == 6 and det(three[0], three[2]) == 2 and det(three[1], three[2]) == -3
assert tuple(3 * c - b - a for a, b, c in zip(*three)) == (1, 0)
assert tuple(c - e for c, e in zip((1, 1), (1, 0))) == (0, 1)
assert echelon(three) == [(1, 0), (0, 1)]
assert gcd(6, 10) == 2 and gcd(6, 15) == 3 and gcd(10, 15) == 5 and gcd(6, 10, 15) == 1
assert 6 + 10 - 15 == 1
# the idea: none of 6, 2, -3 is +-1, yet gcd(6, 2, 3) = 1, already gcd(2, 3) = 1; the pairs generate
# subgroups of index 6, 2, 3 (product of the pivots of an echelon basis), and all three generate Z^2
assert gcd(6, 2, 3) == 1 and gcd(2, 3) == 1 and all(abs(d) != 1 for d in (6, 2, -3))


def index_in_z2(gens):
    ech = echelon(gens)
    assert len(ech) == 2
    return ech[0][0] * ech[1][1]


assert index_in_z2([three[0], three[1]]) == 6
assert index_in_z2([three[0], three[2]]) == 2
assert index_in_z2([three[1], three[2]]) == 3
assert index_in_z2(three) == 1
done("x.grp.abelian.free-abelian.13")


# --- x.grp.abelian.free-abelian.14 (the concrete parts) ---------------------------------------
# (b): the kernel of Z^3 -> Z^2 has rank 1: |K/2K| * 4 = 8
assert 8 // 4 == 2 ** 1
# (c): 1/2^k and 1/2^(k+1): 2 * (1/2^(k+1)) - 1 * (1/2^k) = 0; 1/2^(k+1) is not a multiple of 1/2^k
for kk in range(6):
    assert 2 * Fraction(1, 2 ** (kk + 1)) - Fraction(1, 2 ** kk) == 0
    assert (Fraction(1, 2 ** (kk + 1)) / Fraction(1, 2 ** kk)).denominator == 2
done("x.grp.abelian.free-abelian.14")


# --- x.grp.abelian.free-abelian.15 (the concrete parts) ---------------------------------------
assert compose(t12, t23) != compose(t23, t12)
# part (c): g(a, b) = x2 a - x1 b vanishes at x = (x1, x2) (exact algebra) and is not zero for x != 0
X1, X2 = symbols("X1 X2")
assert simplify(X2 * X1 - X1 * X2) == 0
for xv in window(2, 3):
    if xv != (0, 0):
        assert (xv[1], -xv[0]) != (0, 0)  # g(e_1) = x2, g(e_2) = -x1
done("x.grp.abelian.free-abelian.15")


# --- x.grp.abelian.free-abelian.16 (window) ---------------------------------------------------
primes = [2, 3, 5, 7, 11, 13]


def exponents(q):
    """Exponents of 2, 3, 5, 7, 11, 13 in a positive rational q built from those primes."""
    out = []
    num, den = q.numerator, q.denominator
    for p in primes:
        e = 0
        while num % p == 0:
            num //= p
            e += 1
        while den % p == 0:
            den //= p
            e -= 1
        out.append(e)
    assert num == den == 1
    return tuple(out)


for es in window(3, 2):
    q = Fraction(1)
    for p, e in zip(primes, es):
        q *= Fraction(p) ** e
    assert exponents(q)[:3] == es and exponents(q)[3:] == (0, 0, 0)
assert exponents(Fraction(12, 35)) == (2, 1, -1, -1, 0, 0)
assert Fraction(2 ** 2 * 3, 5 * 7) == Fraction(12, 35)
done("x.grp.abelian.free-abelian.16")


# --- x.grp.abelian.free-abelian.17 ------------------------------------------------------------
def sigma(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def subgroups_of_order(n):
    """All subgroups of (Z/n)^2 of order n, by closing every pair of generators (each is 2-generated)."""
    elts = list(product(range(n), repeat=2))
    found = set()
    for g in elts:
        for h in elts:
            S = frozenset(((i * g[0] + j * h[0]) % n, (i * g[1] + j * h[1]) % n)
                          for i in range(n) for j in range(n))
            if len(S) == n:
                found.add(S)
    return found


def hermite_subgroups(n):
    """The subgroups <(a, 0), (b, d)> with ad = n and 0 <= b < a, as subsets of (Z/n)^2."""
    out = []
    for a_ in range(1, n + 1):
        if n % a_:
            continue
        d_ = n // a_
        for b_ in range(a_):
            out.append(frozenset(((i * a_ + j * b_) % n, (j * d_) % n) for i in range(n) for j in range(n)))
    return out


for n in range(1, 11):
    found = subgroups_of_order(n)
    herm = hermite_subgroups(n)
    assert len(found) == sigma(n), n
    assert len(set(herm)) == len(herm) == sigma(n) and set(herm) == found, n
assert [sigma(n) for n in range(1, 7)] == [1, 3, 4, 7, 6, 12]
assert sigma(12) == 28
# a prime p gives p + 1 subgroups: p with (a, d) = (p, 1) and one with (a, d) = (1, p)
for p in (2, 3, 5, 7):
    assert sigma(p) == p + 1
    # the lines of F_p^2: p^2 - 1 non-zero vectors, p - 1 on each line
    lines = {frozenset(((k * v[0]) % p, (k * v[1]) % p) for k in range(p))
             for v in product(range(p), repeat=2) if v != (0, 0)}
    assert len(lines) == p + 1 == (p * p - 1) // (p - 1)
    assert all(len(L) == p for L in lines)
    # (c), what else: one subgroup with a = 1 and p with a = p
    assert sum(1 for a_ in (1, p) for b_ in range(a_)) == p + 1


def subgroup_mod(n, gens):
    return frozenset(((i * gens[0][0] + j * gens[1][0]) % n, (i * gens[0][1] + j * gens[1][1]) % n)
                     for i in range(n) for j in range(n))


# (b), n = 4: the listed subgroups are the 7 of order 4 in (Z/4)^2; 12 elements of order 4, 6 cyclic subgroups
# of order 4, and one subgroup of order 4 with every non-zero element of order 2, namely {0, 2}^2
list4 = [((1, 0), (0, 4))] + [((2, 0), (b_, 2)) for b_ in (0, 1)] + [((4, 0), (b_, 1)) for b_ in range(4)]
found4 = subgroups_of_order(4)
assert len(found4) == 7 and {subgroup_mod(4, g) for g in list4} == found4 and len(list4) == 7


def order_mod(v, n):
    k = 1
    while any((k * t) % n for t in v):
        k += 1
    return k


elts4 = list(product(range(4), repeat=2))
order4 = [v for v in elts4 if order_mod(v, 4) == 4]
assert len(order4) == 12 == 16 - 4
assert set(elts4) - set(order4) == set(product((0, 2), repeat=2))
cyclic4 = {frozenset(((k * v[0]) % 4, (k * v[1]) % 4) for k in range(4)) for v in order4}
assert len(cyclic4) == 6 and all(sum(order_mod(w, 4) == 4 for w in C) == 2 for C in cyclic4)
exp2 = [S for S in found4 if all(order_mod(w, 4) <= 2 for w in S)]
assert exp2 == [frozenset(product((0, 2), repeat=2))] and len(found4) == len(cyclic4) + 1
# (b), n = 6: the listed subgroups are the 12 of order 6; each is the sum of its parts of order 2 and 3, which
# are one of 3 lines in {0, 3}^2 and one of 4 lines in {0, 2, 4}^2, and every pair occurs once
list6 = ([((1, 0), (0, 6))] + [((2, 0), (b_, 3)) for b_ in range(2)] + [((3, 0), (b_, 2)) for b_ in range(3)]
         + [((6, 0), (b_, 1)) for b_ in range(6)])
found6 = subgroups_of_order(6)
assert len(found6) == 12 and {subgroup_mod(6, g) for g in list6} == found6 and len(list6) == 12
parts = set()
for K in found6:
    K2 = frozenset(w for w in K if order_mod(w, 6) in (1, 2))
    K3 = frozenset(w for w in K if order_mod(w, 6) in (1, 3))
    assert len(K2) == 2 and len(K3) == 3 and K2 <= set(product((0, 3), repeat=2)) <= set(product(range(6), repeat=2))
    assert K3 <= set(product((0, 2, 4), repeat=2))
    assert K == frozenset(((u[0] + v[0]) % 6, (u[1] + v[1]) % 6) for u in K2 for v in K3)
    parts.add((K2, K3))
assert len(parts) == 12 == 3 * 4
# (c): the recipe reads (a, b, d) back from <(a, 0), (b, d)> (window of Z^2, membership by echelon form)
for n in range(1, 9):
    for a_ in (a_ for a_ in range(1, n + 1) if n % a_ == 0):
        d_ = n // a_
        for b_ in range(a_):
            ech = echelon([(a_, 0), (b_, d_)])
            axis = [x_ for x_ in range(1, 3 * n) if member((x_, 0), ech)]
            assert axis[0] == a_
            seconds = [y_ for y_ in range(1, 3 * n) if any(member((x_, y_), ech) for x_ in range(-3 * n, 3 * n))]
            assert seconds[0] == d_
            assert [x_ for x_ in range(a_) if member((x_, d_), ech)] == [b_]
done("x.grp.abelian.free-abelian.17")
