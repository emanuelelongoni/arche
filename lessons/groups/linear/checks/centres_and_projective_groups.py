"""Checks of the concrete claims in 03-centres-and-projective-groups.md.

Run from the cluster directory: python3 checks/centres_and_projective_groups.py
Needs sympy. Fields are built with exact arithmetic as in the cluster's conventions:
F_p as integers mod p, F_4 = F_2[w]/(w^2 + w + 1), F_8 = F_2[t]/(t^3 + t + 1),
F_9 = F_3[i]/(i^2 + 1). An element of F_{p^k} is stored as the integer whose base-p
digits (lowest first) are its coefficients. Matrices are tuples of rows. Projective
groups are modelled as sympy permutation groups on the points of P^(n-1)(F_q).
"""
from itertools import product
from math import gcd, prod

from sympy import Matrix, symbols, expand, zeros, eye, ones
from sympy.combinatorics import Permutation, PermutationGroup


# --- finite fields ------------------------------------------------------------------
class Field:
    def __init__(self, p, k=1, modulus=None):
        """modulus: the coefficients m_0, ..., m_{k-1} of the monic polynomial x^k + ... + m_0."""
        self.p, self.k, self.q = p, k, p ** k
        q = self.q

        def digits(a):
            return [(a // p ** i) % p for i in range(k)]

        def number(ds):
            return sum(d * p ** i for i, d in enumerate(ds))

        def pmul(a, b):
            c = [0] * (2 * k - 1)
            for i, x in enumerate(digits(a)):
                for j, y in enumerate(digits(b)):
                    c[i + j] += x * y
            for d in range(2 * k - 2, k - 1, -1):
                t, c[d] = c[d], 0
                for i, m in enumerate(modulus or [0]):
                    c[d - k + i] -= t * m
            return number([x % p for x in c[:k]])

        self.add = [[number([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        for a, b, c in product(range(q), repeat=3):
            assert self.mul[a][self.add[b][c]] == self.add[self.mul[a][b]][self.mul[a][c]]
            assert self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c]

    def power(self, a, n):
        r = 1
        for _ in range(n):
            r = self.mul[r][a]
        return r

    def units(self):
        return range(1, self.q)


F = {2: Field(2), 3: Field(3), 5: Field(5), 7: Field(7), 11: Field(11), 13: Field(13),
     4: Field(2, 2, [1, 1]), 8: Field(2, 3, [1, 1, 0]), 9: Field(3, 2, [1, 0])}


def done(unit):
    print("ok", unit)


# --- matrices -----------------------------------------------------------------------
def mmul(a, b, f):
    n = len(a)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            s = 0
            for t in range(n):
                s = f.add[s][f.mul[a[i][t]][b[t][j]]]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def det(a, f):
    n = len(a)
    if n == 1:
        return a[0][0]
    s = 0
    for j in range(n):
        minor = tuple(tuple(a[i][k] for k in range(n) if k != j) for i in range(1, n))
        term = f.mul[a[0][j]][det(minor, f)]
        s = f.add[s][term if j % 2 == 0 else f.neg[term]]
    return s


def ident(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def scalar(c, n):
    return tuple(tuple(c if i == j else 0 for j in range(n)) for i in range(n))


def elem(n, i, j, c):
    """E_ij(c) = I + c e_ij, indices from 1."""
    return tuple(tuple(1 if r == s else (c if (r, s) == (i - 1, j - 1) else 0) for s in range(n)) for r in range(n))


def diag(ds):
    n = len(ds)
    return tuple(tuple(ds[i] if i == j else 0 for j in range(n)) for i in range(n))


def all_matrices(n, f):
    for entries in product(range(f.q), repeat=n * n):
        yield tuple(tuple(entries[i * n:(i + 1) * n]) for i in range(n))


def gl(n, f):
    return [m for m in all_matrices(n, f) if det(m, f) != 0]


def sl(n, f):
    return [m for m in all_matrices(n, f) if det(m, f) == 1]


def commute(a, b, f):
    return mmul(a, b, f) == mmul(b, a, f)


def closure(gens, f):
    n = len(gens[0])
    seen = {ident(n)}
    frontier = [ident(n)]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mmul(g, x, f)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


def order_gl(n, q):
    return prod(q ** n - q ** i for i in range(n))


def roots_of_one(n, f):
    return [a for a in f.units() if f.power(a, n) == 1]


def is_scalar(m):
    n = len(m)
    return all(m[i][j] == 0 for i in range(n) for j in range(n) if i != j) and len({m[i][i] for i in range(n)}) == 1


def mat_order_mod_scalars(m, f):
    """Order of mZ in GL_n/Z, Z the scalar matrices."""
    k, x = 1, m
    while not is_scalar(x):
        x = mmul(x, m, f)
        k += 1
    return k


def mat_order(m, f):
    n = len(m)
    k, x = 1, m
    while x != ident(n):
        x = mmul(x, m, f)
        k += 1
    return k


# --- projective space ------------------------------------------------------------------
def points(n, f):
    """Normalised representatives of the points of P^(n-1)(F): first non-zero entry 1."""
    pts = []
    for v in product(range(f.q), repeat=n):
        nz = [x for x in v if x != 0]
        if nz and nz[0] == 1:
            pts.append(v)
    return pts


def normalise(v, f):
    first = next(x for x in v if x != 0)
    c = f.inv[first]
    return tuple(f.mul[c][x] for x in v)


def act(m, v, f):
    n = len(m)
    out = []
    for i in range(n):
        s = 0
        for j in range(n):
            s = f.add[s][f.mul[m[i][j]][v[j]]]
        out.append(s)
    return tuple(out)


def perm_on_points(m, pts, f):
    index = {p: i for i, p in enumerate(pts)}
    return Permutation([index[normalise(act(m, p, f), f)] for p in pts])


def projective_orders(n, q):
    """Orders of the images of GL_n(F_q) and SL_n(F_q) acting on P^(n-1)(F_q)."""
    f = F[q]
    pts = points(n, f)
    assert len(pts) == (q ** n - 1) // (q - 1)
    sl_gens = [elem(n, i, j, c) for i in range(1, n + 1) for j in range(1, n + 1) if i != j for c in f.units()]
    gl_gens = sl_gens + [diag([g] + [1] * (n - 1)) for g in f.units()]
    PG = PermutationGroup([perm_on_points(m, pts, f) for m in gl_gens])
    PS = PermutationGroup([perm_on_points(m, pts, f) for m in sl_gens])
    return PG, PS


# --- the lemma, symbolically (used for every centre below) -------------------------------
# Over any commutative ring, the entries of A e_ij - e_ij A are 0, a_ki (k != i), -a_jl (l != j)
# and a_ii - a_jj. So A commutes with every E_ij(1) iff A is scalar, over every field.
for n in range(2, 6):
    a = Matrix(n, n, lambda r, s: symbols(f"a{r}{s}"))
    forced_zero, equal_pairs = set(), set()
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            e = zeros(n, n)
            e[i, j] = 1
            d = (a * e - e * a).applyfunc(expand)
            for r in range(n):
                for s in range(n):
                    x = d[r, s]
                    if x == 0:
                        continue
                    if (r, s) == (i, j):
                        assert x == a[i, i] - a[j, j]
                        equal_pairs.add((i, j))
                    elif s == j and r != i:
                        assert x == a[r, i]
                        forced_zero.add((r, i))
                    elif r == i and s != j:
                        assert x == -a[j, s]
                        forced_zero.add((j, s))
                    else:
                        raise AssertionError((n, i, j, r, s, x))
    assert forced_zero == {(r, s) for r in range(n) for s in range(n) if r != s}
    assert equal_pairs == {(i, j) for i in range(n) for j in range(n) if i != j}
done("grp.linear.centraliser-of-elementary-matrices (symbolic, n = 2..5, every field)")


# --- grp.linear.pair-centres-of-sl2-f3-and-sl3-f3 -----------------------------------------
f3 = F[3]
SL23 = sl(2, f3)
assert len(SL23) == 24
u, l = elem(2, 1, 2, 1), elem(2, 2, 1, 1)
for (a_, b_, c_, d_) in product(range(3), repeat=4):
    A = ((a_, b_), (c_, d_))
    assert mmul(A, u, f3) == ((a_, (a_ + b_) % 3), (c_, (c_ + d_) % 3))
    assert mmul(u, A, f3) == (((a_ + c_) % 3, (b_ + d_) % 3), (c_, d_))
    assert mmul(A, l, f3) == (((a_ + b_) % 3, b_), ((c_ + d_) % 3, d_))
    assert mmul(l, A, f3) == ((a_, b_), ((a_ + c_) % 3, (b_ + d_) % 3))
comm_ul = [A for A in SL23 if commute(A, u, f3) and commute(A, l, f3)]
assert sorted(comm_ul) == sorted([scalar(1, 2), scalar(2, 2)])
centre23 = [z for z in SL23 if all(commute(z, g, f3) for g in SL23)]
assert sorted(centre23) == sorted([scalar(1, 2), scalar(2, 2)])
assert all(f3.power(x, 3) == x for x in range(3))
SL33 = sl(3, f3)
assert len(SL33) == 5616
gens33 = [elem(3, i, j, 1) for i in range(1, 4) for j in range(1, 4) if i != j]
assert len(closure(gens33, f3)) == 5616  # the six E_ij(1) generate SL_3(F_3)
centre33 = [z for z in SL33 if all(commute(z, g, f3) for g in gens33)]
assert centre33 == [ident(3)]
# among all 3^9 matrices over F_3, those commuting with the six E_ij(1) are exactly the aI
assert sorted(m for m in all_matrices(3, f3) if all(commute(m, g, f3) for g in gens33)) == \
    sorted(scalar(c, 3) for c in range(3))
assert len(SL23) // len(centre23) == 12
assert sorted(roots_of_one(2, F[5])) == [1, 4] and sorted(roots_of_one(3, F[7])) == [1, 2, 4]
done("grp.linear.pair-centres-of-sl2-f3-and-sl3-f3")


# --- centres by brute force, for the small groups ------------------------------------------
def centre_by_generators(group, gens, f):
    return [z for z in group if all(commute(z, g, f) for g in gens)]


small_centres = {}
for n, q in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3)]:
    f = F[q]
    G, S = gl(n, f), sl(n, f)
    assert len(G) == order_gl(n, q) and len(S) == order_gl(n, q) // (q - 1)
    sgens = [elem(n, i, j, c) for i in range(1, n + 1) for j in range(1, n + 1) if i != j for c in f.units()]
    ggens = sgens + [diag([g] + [1] * (n - 1)) for g in f.units()]
    assert len(closure(sgens, f)) == len(S) and len(closure(ggens, f)) == len(G)
    ZG, ZS = centre_by_generators(G, ggens, f), centre_by_generators(S, sgens, f)
    assert sorted(ZG) == sorted(scalar(c, n) for c in f.units())
    assert sorted(ZS) == sorted(scalar(c, n) for c in roots_of_one(n, f))
    assert len(ZS) == gcd(n, q - 1)
    small_centres[(n, q)] = (len(ZG), len(ZS))


# --- x.grp.linear.centres-and-projective-groups.01 -------------------------------------------
table = {  # (n, q): |Z(GL)|, |Z(SL)|, |PGL|, |PSL|
    (2, 2): (1, 1, 6, 6), (2, 3): (2, 2, 24, 12), (2, 4): (3, 1, 60, 60), (2, 5): (4, 2, 120, 60),
    (3, 2): (1, 1, 168, 168), (3, 3): (2, 1, 5616, 5616), (3, 4): (3, 3, 60480, 20160),
}
for (n, q), (zg, zs, pg, ps) in table.items():
    f = F[q]
    assert zg == q - 1 and zs == len(roots_of_one(n, f)) == gcd(n, q - 1)
    if (n, q) in small_centres:
        assert small_centres[(n, q)] == (zg, zs)
    PG, PS = projective_orders(n, q)
    assert PG.order() == pg == order_gl(n, q) // (q - 1)
    assert PS.order() == ps == order_gl(n, q) // (q - 1) // gcd(n, q - 1)
assert order_gl(3, 4) == 181440
done("x.grp.linear.centres-and-projective-groups.01")


# --- grp.linear.eg-centres-of-small-special-linear-groups -----------------------------------
for (n, q), size in {(2, 5): 2, (3, 4): 3, (3, 7): 3, (4, 5): 4, (4, 3): 2, (6, 7): 6}.items():
    assert len(roots_of_one(n, F[q])) == size == gcd(n, q - 1)
assert roots_of_one(3, F[4]) == [1, 2, 3]  # 1, w, w^2 = w + 1
assert sorted(roots_of_one(4, F[5])) == [1, 2, 3, 4]
assert sorted(roots_of_one(6, F[7])) == [1, 2, 3, 4, 5, 6]
assert sorted(roots_of_one(3, F[7])) == [1, 2, 4] and sorted(roots_of_one(2, F[5])) == [1, 4]
assert sorted(roots_of_one(4, F[3])) == [1, 2]
done("grp.linear.eg-centres-of-small-special-linear-groups")


# --- grp.linear.psl-inside-pgl, statement 1 (instances) -------------------------------------
# Z(SL_n(F_q)) = Z, i.e. every a in F_q^* has a^n = 1, exactly when q - 1 divides n
for q, f in F.items():
    for n in range(1, 7):
        assert (len(roots_of_one(n, f)) == q - 1) == (n % (q - 1) == 0)
# the cosets s Z(SL_n) and s Z, for s in SL_2(F_q): equal for q = 2, 3; for q = 5 every coset of Z leaves SL_2
for q in (2, 3, 5):
    f = F[q]
    for s in sl(2, f):
        small = {mmul(s, scalar(a, 2), f) for a in roots_of_one(2, f)}
        big = {mmul(s, scalar(a, 2), f) for a in f.units()}
        assert small <= big and (small == big) == (q in (2, 3))
        assert (q == 5) == any(det(g, f) != 1 for g in big)
print("instances only: grp.linear.psl-inside-pgl")


# --- grp.linear.eg-orders-of-small-projective-groups -----------------------------------------
psl2 = {2: 6, 3: 12, 4: 60, 5: 60, 7: 168, 8: 504, 9: 360, 11: 660}
for q, size in psl2.items():
    PG, PS = projective_orders(2, q)
    assert PS.order() == size == q * (q * q - 1) // gcd(2, q - 1)
    assert PG.order() == q * (q * q - 1)
PG, PS = projective_orders(3, 2)
assert PG.order() == PS.order() == 168
assert order_gl(3, 2) == 168
done("grp.linear.eg-orders-of-small-projective-groups")


# --- the false statements ------------------------------------------------------------------
GL23 = gl(2, f3)
# PGL_2(F_3): elements are the cosets {g, 2g}
cosets = {frozenset([g, mmul(scalar(2, 2), g, f3)]) for g in GL23}
assert len(cosets) == 24
inv_pgl = [c for c in cosets if mat_order_mod_scalars(next(iter(c)), f3) == 2]
assert len(inv_pgl) == 9
# the two kinds of matrix behind them: g^2 = I with g != +-I (trace 0, det -1), and g^2 = -I
sq_I = [g for g in GL23 if mmul(g, g, f3) == ident(2) and not is_scalar(g)]
sq_mI = [g for g in GL23 if mmul(g, g, f3) == scalar(2, 2)]
assert len(sq_I) == 12 and len(sq_mI) == 6
assert all((g[0][0] + g[1][1]) % 3 == 0 and det(g, f3) == 2 for g in sq_I)
assert all((g[0][0] + g[1][1]) % 3 == 0 and det(g, f3) == 1 for g in sq_mI)
# Cayley-Hamilton: the non-scalar g with g^2 scalar are exactly the invertible g of trace 0
trace0 = [g for g in GL23 if (g[0][0] + g[1][1]) % 3 == 0]
assert not any(is_scalar(g) for g in trace0)
assert sorted(trace0) == sorted(g for g in GL23 if not is_scalar(g) and is_scalar(mmul(g, g, f3)))
assert sorted(trace0) == sorted(sq_I + sq_mI) and len(trace0) == 18
# the count of (a, b, c) with a^2 + bc = 1 (det -1) and = 2 (det 1), split by a = 0, 1, 2
for target, split in [(1, [2, 5, 5]), (2, [2, 2, 2])]:
    assert [sum(1 for b_ in range(3) for c_ in range(3) if (a_ * a_ + b_ * c_) % 3 == target) for a_ in range(3)] == split
    assert sorted(g for g in trace0 if det(g, f3) == (-target) % 3) == sorted(
        ((a_, b_), (c_, (-a_) % 3)) for a_ in range(3) for b_ in range(3) for c_ in range(3) if (a_ * a_ + b_ * c_) % 3 == target)
assert len({frozenset([g, mmul(scalar(2, 2), g, f3)]) for g in trace0}) == 9
inv_sl = [g for g in SL23 if mat_order(g, f3) == 2]
assert inv_sl == [scalar(2, 2)]
def commutator_is_scalar(g, h, f):
    """g h = c h g for a scalar c."""
    gh, hg = mmul(g, h, f), mmul(h, g, f)
    n = len(g)
    for c in f.units():
        if gh == mmul(scalar(c, n), hg, f):
            return True
    return False


pgl_centre = [g for g in GL23 if all(commutator_is_scalar(g, h, f3) for h in GL23)]
assert sorted(pgl_centre) == sorted([scalar(1, 2), scalar(2, 2)])  # only the identity coset
done("grp.linear.false-sl-isomorphic-to-pgl")

# PSL_2(F_3) = SL_2(F_3)/{+-I}: three involutions; y = [[0, 2], [1, 0]]
y = ((0, 2), (1, 0))
assert det(y, f3) == 1 and mmul(y, y, f3) == scalar(2, 2) and not is_scalar(y)
psl_cosets = {frozenset([g, mmul(scalar(2, 2), g, f3)]) for g in SL23}
assert len(psl_cosets) == 12
inv_psl = [c for c in psl_cosets if mat_order_mod_scalars(next(iter(c)), f3) == 2]
assert len(inv_psl) == 3
# involutions in PSL_2(F_3) x C_2: (a, 1) with a an involution, (1, c), (a, c)
assert len(inv_psl) + 1 + len(inv_psl) == 7
# a complement of {+-I} in SL_2(F_3) would have order 12 and an involution other than -I
assert len([g for g in SL23 if mmul(g, g, f3) == ident(2) and g != ident(2)]) == 1
done("grp.linear.false-sl-is-psl-times-centre")

# PGL_2(F_3) has trivial centre (above); PSL_2(F_3) x C_2 has the central element (1, c)
done("grp.linear.false-pgl-is-psl-times-cyclic")

# PSL_2(F_3) has order 12, PGL_2(F_3) order 24, and diag(2, 1) Z is not in the image of SL_2
image_sl = {frozenset([g, mmul(scalar(2, 2), g, f3)]) for g in SL23}
assert len(image_sl) == 12
assert frozenset([diag([2, 1]), mmul(scalar(2, 2), diag([2, 1]), f3)]) not in image_sl
assert {det(mmul(s, scalar(c, 2), f3), f3) for s in SL23 for c in (1, 2)} == {1}
done("grp.linear.false-psl-equals-pgl")

# SL_2(F_2) and SL_3(F_3) have trivial centre
f2 = F[2]
SL22 = sl(2, f2)
assert [z for z in SL22 if all(commute(z, g, f2) for g in SL22)] == [ident(2)]
assert centre33 == [ident(3)]
done("grp.linear.false-centre-of-sl-has-order-n")


# --- grp.linear.eg-diagonal-matrices-not-central (instance) ---------------------------------
t = diag([2, 1])
assert not commute(t, u, f3)
assert mmul(t, u, f3)[0][1] == 2 and mmul(u, t, f3)[0][1] == 1
assert [m for m in gl(2, f2) if is_scalar(m) or all(m[i][j] == 0 for i in range(2) for j in range(2) if i != j)] == [ident(2)]
print("instance only: grp.linear.eg-diagonal-matrices-not-central")


# --- grp.linear.eg-inner-automorphisms-of-gl (instance: GL_2(F_3) and SL_2(F_3)) -------------
idx = {g: i for i, g in enumerate(GL23)}
conj = {tuple(idx[mmul(mmul(g, h, f3), next(k for k in GL23 if mmul(g, k, f3) == ident(2)), f3)] for h in GL23)
        for g in GL23}
assert len(conj) == 24
sidx = {g: i for i, g in enumerate(SL23)}
inv = {g: next(k for k in GL23 if mmul(g, k, f3) == ident(2)) for g in GL23}
on_sl = {tuple(sidx[mmul(mmul(g, h, f3), inv[g], f3)] for h in SL23) for g in GL23}
assert len(on_sl) == 24  # PGL_2(F_3) acts faithfully on SL_2(F_3) by conjugation
on_sl_from_sl = {tuple(sidx[mmul(mmul(g, h, f3), inv[g], f3)] for h in SL23) for g in SL23}
assert len(on_sl_from_sl) == 12
print("instance only: grp.linear.eg-inner-automorphisms-of-gl")


# --- x.grp.linear.centres-and-projective-groups.03 -------------------------------------------
# (a) PSL_2(F_8) = PGL_2(F_8); (b) index 3 for n = 3, q = 7; (c) SL_3(F_5) -> PSL_3(F_5) injective;
# (d) index 4 for n = 4, q = 5; (e) SL_2(F_4) is isomorphic to PGL_2(F_4); (f) not for F_5
PG, PS = projective_orders(2, 8)
assert PG.order() == PS.order() == 504
PG, PS = projective_orders(3, 7)
assert PG.order() == 3 * PS.order() and PG.order() == order_gl(3, 7) // 6
assert len(roots_of_one(3, F[5])) == 1
PG, PS = projective_orders(4, 5)
assert PG.order() == 4 * PS.order()
f4 = F[4]
SL24 = sl(2, f4)
assert len(SL24) == 60
assert [z for z in SL24 if is_scalar(z)] == [ident(2)]  # s -> sZ is injective on SL_2(F_4)
assert projective_orders(2, 4)[0].order() == 60
f5 = F[5]
SL25, GL25 = sl(2, f5), gl(2, f5)
assert sorted(z for z in SL25 if all(commute(z, g, f5) for g in [elem(2, 1, 2, 1), elem(2, 2, 1, 1)])) == \
    sorted([scalar(1, 2), scalar(4, 2)])
gens25 = [elem(2, 1, 2, 1), elem(2, 2, 1, 1), diag([2, 1])]
assert len(closure(gens25, f5)) == 480
assert sorted(g for g in GL25 if all(commutator_is_scalar(g, h, f5) for h in gens25)) == \
    sorted(scalar(c, 2) for c in f5.units())  # PGL_2(F_5) has trivial centre
done("x.grp.linear.centres-and-projective-groups.03")


# --- x.grp.linear.centres-and-projective-groups.05 -------------------------------------------
assert [len(roots_of_one(4, F[q])) for q in (13, 9, 7, 8)] == [4, 4, 2, 1]
assert [gcd(4, q - 1) for q in (13, 9, 7, 8)] == [4, 4, 2, 1]
assert len(roots_of_one(4, F[9])) == 4
assert sorted(roots_of_one(4, F[13])) == [1, 5, 8, 12] and sorted(roots_of_one(4, F[7])) == [1, 6]
assert roots_of_one(4, F[8]) == [1]
f9 = F[9]
i_ = 3  # the element i of F_9 (digits 0, 1)
assert f9.mul[i_][i_] == f9.neg[1]
assert f9.neg[1] == 2 and f9.neg[i_] == f9.mul[2][i_]  # -1 = 2 and -i = 2i
assert sorted(roots_of_one(4, f9)) == sorted([1, 2, i_, f9.mul[2][i_]])
print("instances only: x.grp.linear.centres-and-projective-groups.05")


# --- x.grp.linear.centres-and-projective-groups.06 (instances) -------------------------------
for q in (2, 3, 4, 5):
    f = F[q]
    cent = [g for g in gl(2, f) if commute(g, elem(2, 1, 2, 1), f)]
    assert len(cent) == q * (q - 1)
    assert all(g[1][0] == 0 and g[0][0] == g[1][1] for g in cent)


def perm_matrix(w, n):
    """P_w e_j = e_(w(j)); w a tuple of images of 0..n-1."""
    return tuple(tuple(1 if w[j] == i else 0 for j in range(n)) for i in range(n))


for n, q, size in [(2, 2, 2), (2, 3, 4), (2, 4, 12), (2, 5, 16), (3, 2, 1), (3, 3, 6)]:
    f = F[q]
    swaps = [perm_matrix(tuple(range(k)) + (k + 1, k) + tuple(range(k + 2, n)), n) for k in range(n - 1)]
    cent = [g for g in gl(n, f) if all(commute(g, s, f) for s in swaps)]
    assert len(cent) == size
    J = tuple(tuple(1 for _ in range(n)) for _ in range(n))
    forms = set()
    for a_ in f.units():
        for b_ in range(q):
            m = tuple(tuple(f.add[a_ if i == j else 0][b_] for j in range(n)) for i in range(n))
            nb = 0
            for _ in range(n):
                nb = f.add[nb][b_]
            assert (det(m, f) != 0) == (f.add[a_][nb] != 0)
            if det(m, f) != 0:
                forms.add(m)
    assert forms == set(cent)
for n in range(2, 6):
    a_, b_ = symbols("a b")
    assert expand((a_ * eye(n) + b_ * ones(n, n)).det() - a_ ** (n - 1) * (a_ + n * b_)) == 0
print("instances only: x.grp.linear.centres-and-projective-groups.06")


# --- x.grp.linear.centres-and-projective-groups.07 -------------------------------------------
# (a) over F_3, diag(1, 2) commutes with T_2(F_3) and is not scalar; over F_2, E_12(1) commutes with T_2(F_2) = {I}
T2 = [diag([a_, b_]) for a_ in (1, 2) for b_ in (1, 2)]
assert all(commute(diag([1, 2]), d, f3) for d in T2) and not is_scalar(diag([1, 2]))
assert all(commute(u, d, f2) for d in [ident(2)])
# (b) over F_2 with n = 3, P_c commutes with T_3(F_2) = {I} and with itself and is not scalar
c3 = perm_matrix((1, 2, 0), 3)
assert [m for m in gl(3, f2) if all(m[i][j] == 0 for i in range(3) for j in range(3) if i != j)] == [ident(3)]
assert not is_scalar(c3)
# over F_3 and F_4 (n = 3), and over F_3 (n = 2), only scalars commute with T_n and P_c
for n, q in [(3, 3), (2, 3), (2, 4)]:
    f = F[q]
    Tn = [diag(list(ds)) for ds in product(f.units(), repeat=n)]
    pc = perm_matrix(tuple((k + 1) % n for k in range(n)), n)
    cent = [g for g in gl(n, f) if commute(g, pc, f) and all(commute(g, d, f) for d in Tn)]
    assert sorted(cent) == sorted(scalar(c, n) for c in f.units())
print("instances only: x.grp.linear.centres-and-projective-groups.07")


# --- x.grp.linear.centres-and-projective-groups.10 (instances) -------------------------------
def borel(n, f):
    return [m for m in gl(n, f) if all(m[i][j] == 0 for i in range(n) for j in range(i))]


B22 = borel(2, f2)
assert sorted(B22) == sorted([ident(2), elem(2, 1, 2, 1)])
B32 = borel(3, f2)
assert len(B32) == 8
ZB32 = [z for z in B32 if all(commute(z, g, f2) for g in B32)]
assert sorted(ZB32) == sorted([ident(3), elem(3, 1, 3, 1)])
for n, q in [(2, 3), (3, 3), (2, 4), (2, 5)]:
    f = F[q]
    B = borel(n, f)
    assert sorted(z for z in B if all(commute(z, g, f) for g in B)) == sorted(scalar(c, n) for c in f.units())
print("instances only: x.grp.linear.centres-and-projective-groups.10")


# --- x.grp.linear.centres-and-projective-groups.14 (instance) --------------------------------
PG, PS = projective_orders(2, 3)
assert PG.order() == 24 and PS.order() == 12
assert all(p.is_even for p in PS.elements)
print("instance only: x.grp.linear.centres-and-projective-groups.14")


# --- x.grp.linear.centres-and-projective-groups.15 (instances) -------------------------------
cases = [(n, q) for n in range(2, 7) for q in (2, 3, 4, 5, 7, 8, 9, 11) if n * q <= 12]
assert cases == [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2), (6, 2)]
assert [c for c in cases if gcd(c[0], c[1] - 1) > 1] == [(2, 3), (2, 5), (3, 4), (4, 3)]
assert [g for g in SL25 if mat_order(g, f5) == 2] == [scalar(4, 2)]
assert {mat_order(g, f3) for g in SL23} == {1, 2, 3, 4, 6}
y5 = ((0, 4), (1, 0))
assert det(y5, f5) == 1 and mmul(y5, y5, f5) == scalar(4, 2)
print("instances only: x.grp.linear.centres-and-projective-groups.15")


# --- x.grp.linear.centres-and-projective-groups.16 (instance) --------------------------------
# PGL_2(F_2) = GL_2(F_2) acts on the three non-zero vectors with odd permutations among its images
PG, PS = projective_orders(2, 2)
assert PG.order() == 6 and any(not p.is_even for p in PG.elements)
# (2, 3): the derived subgroup of PGL_2(F_3) is the image of SL_2(F_3), so (a) and (b) still hold there
PG3, PS3 = projective_orders(2, 3)
assert PG3.derived_subgroup().order() == 12 and PG3.derived_subgroup().is_subgroup(PS3)
# (1 2 3) = [(1 2), (1 3)] in S_4, on the points 0..3 standing for 1..4; right factor first
t12, t13 = Permutation([1, 0, 2, 3]), Permutation([2, 1, 0, 3])
rl = lambda x, y: y * x  # the product x y read right to left (first y, then x); sympy's y * x applies y first
comm = rl(rl(rl(t12, t13), t12), t13)  # t12 t13 t12 t13 read right to left
assert rl(t12, t13) == Permutation([2, 0, 1, 3])  # (1 3 2): 1 -> 3, 3 -> 2, 2 -> 1
assert comm == Permutation([1, 2, 0, 3])  # (1 2 3)
print("instance only: x.grp.linear.centres-and-projective-groups.16")
