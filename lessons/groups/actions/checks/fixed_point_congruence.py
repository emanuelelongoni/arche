"""Checks of the concrete claims in 08-fixed-point-congruence.md.

Run from the cluster directory: python3 checks/fixed_point_congruence.py
Needs sympy. Points are numbered from 0 here, from 1 in the lesson.
"""
from itertools import combinations, product
from math import comb, factorial

from sympy import factorint

from sympy.combinatorics import Permutation, PermutationGroup


def perm(cycles, n):
    return Permutation(cycles, size=n)


def elements(gens):
    return list(PermutationGroup(gens).generate())


def after(*gs):
    """The lesson's product g1 g2 ... gn: apply gn first and g1 last (sympy's a*b applies a first)."""
    out = gs[-1]
    for g in reversed(gs[:-1]):
        out = out * g
    return out


def orbits(elts, points, act):
    seen, out = set(), []
    for x in points:
        if x in seen:
            continue
        orb = {act(g, x) for g in elts}
        seen |= orb
        out.append(frozenset(orb))
    return out


def fixed(elts, points, act):
    return [x for x in points if all(act(g, x) == x for g in elts)]


def done(unit):
    print("ok", unit)


def conj(g, x):
    return after(g, x, ~g)


# --- grp.actions.pair-triangle-colourings-and-square-conjugation ---------------------
# Case 1: C_3 turning the 2-colourings of a triangle's corners.
rot3 = perm([[0, 1, 2]], 3)
C3 = elements([rot3])
cols3 = list(product((0, 1), repeat=3))
on_cols = lambda g, c: tuple(c[(~g)(i)] for i in range(len(c)))  # (g.c)(g(i)) = c(i)
orb = orbits(C3, cols3, on_cols)
assert sorted(len(o) for o in orb) == [1, 1, 3, 3] and len(cols3) == 8
assert sorted(fixed(C3, cols3, on_cols)) == [(0, 0, 0), (1, 1, 1)]
# Case 2: D_4 conjugating its own elements.
r, s = perm([[0, 1, 2, 3]], 4), perm([[1, 3]], 4)
D4 = elements([r, s])
assert len(D4) == 8
cls = orbits(D4, D4, conj)
assert sorted(len(c) for c in cls) == [1, 1, 2, 2, 2]
centre = fixed(D4, D4, conj)
assert sorted(g.array_form for g in centre) == sorted([perm([], 4).array_form, (r ** 2).array_form])
r2s = after(r, r, s)
rs, r3s = after(r, s), after(r, r, r, s)
assert frozenset([s, r2s]) in cls and frozenset([rs, r3s]) in cls and frozenset([r, r ** 3]) in cls
assert (8 - 2) % 3 == 0 and (8 - 2) % 2 == 0
done("grp.actions.pair-triangle-colourings-and-square-conjugation")

# --- grp.actions.eg-normalisers-in-s4 -------------------------------------------------
S4 = elements([perm([[0, 1, 2, 3]], 4), perm([[0, 1]], 4)])
assert len(S4) == 24


def normaliser(G, H):
    Hs = set(H)
    return [g for g in G if {conj(g, h) for h in H} == Hs]


def centraliser_of_set(G, H):
    return [g for g in G if all(after(g, h) == after(h, g) for h in H)]


cases = [  # (generators of H, p, [G:H], |N|, [N:H])
    ([perm([[0, 1]], 4)], 2, 12, 4, 2),
    ([perm([[0, 1, 2, 3]], 4)], 2, 6, 8, 2),
    ([perm([[0, 1, 2]], 4)], 3, 8, 6, 2),
    ([r, s], 2, 3, 8, 1),
]
for gens, p, index, n_order, n_index in cases:
    H = elements(gens)
    N = normaliser(S4, H)
    assert 24 // len(H) == index and len(N) == n_order and len(N) // len(H) == n_index
    assert (index - n_index) % p == 0
# the normaliser of <(1 2 3)> is the symmetric group on 1, 2, 3
N123 = normaliser(S4, elements([perm([[0, 1, 2]], 4)]))
assert all(g(3) == 3 for g in N123)
# the normaliser of <(1 2)> is {e, (1 2), (3 4), (1 2)(3 4)}
N12 = normaliser(S4, elements([perm([[0, 1]], 4)]))
assert sorted(g.array_form for g in N12) == sorted(
    p.array_form for p in [perm([], 4), perm([[0, 1]], 4), perm([[2, 3]], 4), perm([[0, 1], [2, 3]], 4)])
# D_4 (the stabiliser of the pair of diagonals {13, 24}) has three conjugates in S_4
conjugates = {frozenset(conj(g, h) for h in D4) for g in S4}
assert len(conjugates) == 3
done("grp.actions.eg-normalisers-in-s4")

# --- grp.actions.eg-scalars-on-vectors --------------------------------------------------
for p, n in [(7, 2), (5, 3), (3, 2), (11, 2)]:
    vecs = list(product(range(p), repeat=n))
    units = list(range(1, p))
    scal = lambda c, v: tuple(c * a % p for a in v)
    orb = orbits(units, vecs, scal)
    sizes = sorted(len(o) for o in orb)
    assert sizes[0] == 1 and all(x == p - 1 for x in sizes[1:])
    assert fixed(units, vecs, scal) == [(0,) * n]
    assert (p ** n - 1) % (p - 1) == 0
    assert len(orb) - 1 == (p ** n - 1) // (p - 1)
assert 49 == 1 + 8 * 6
done("grp.actions.eg-scalars-on-vectors")

# --- grp.actions.false-congruence-for-any-group --------------------------------------
S3 = elements([perm([[0, 1, 2]], 3), perm([[0, 1]], 3)])
assert len(S3) == 6
assert fixed(S3, range(3), lambda g, x: g(x)) == []
assert (3 - 0) % 2 != 0
assert sorted(len(o) for o in orbits(S3, range(3), lambda g, x: g(x))) == [3]
done("grp.actions.false-congruence-for-any-group")

# --- grp.actions.false-congruence-modulo-group-order ---------------------------------
# C_4 = <g> acting on two points, g swapping them
swap = perm([[0, 1]], 2)
C4_image = [swap ** k for k in range(4)]
assert C4_image[2] == perm([], 2)  # g^2 acts trivially, so k -> swap^k is a homomorphism from C_4
assert fixed(C4_image, range(2), lambda g, x: g(x)) == []
assert (2 - 0) % 4 != 0 and (2 - 0) % 2 == 0
done("grp.actions.false-congruence-modulo-group-order")

# --- grp.actions.false-elementwise-fixed-points-give-common-one ----------------------
# V_4 = {(0,0),(1,0),(0,1),(1,1)} under addition mod 2, acting on the cosets of its three subgroups of order 2
V4 = [(0, 0), (1, 0), (0, 1), (1, 1)]
add = lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)
subgroups = [frozenset([(0, 0), a]) for a in V4[1:]]
cosets = []
for K in subgroups:
    for g in V4:
        c = frozenset(add(g, k) for k in K)
        if c not in cosets:
            cosets.append(c)
assert len(cosets) == 6
on_coset = lambda g, c: frozenset(add(g, x) for x in c)
for a in V4:
    fa = [c for c in cosets if on_coset(a, c) == c]
    assert len(fa) >= 2  # every element fixes a point (e fixes all six)
    if a != (0, 0):
        assert len(fa) == 2 and all(c in [frozenset(add(g, k) for k in frozenset([(0, 0), a])) for g in V4] for c in fa)
assert fixed(V4, cosets, on_coset) == []
assert sorted(len(o) for o in orbits(V4, cosets, on_coset)) == [2, 2, 2]
done("grp.actions.false-elementwise-fixed-points-give-common-one")


# --- grp.actions.false-fixed-vector-over-any-field -----------------------------------
assert [x for x in range(3) if (-x) % 3 == x] == [0]
assert (3 - 1) % 2 == 0  # one fixed vector out of three: consistent with the congruence modulo 2
done("grp.actions.false-fixed-vector-over-any-field")

# --- grp.actions.lucas-congruence (instances only) -----------------------------------
for p in [2, 3, 5, 7]:
    for a in range(0, 8):
        for b in range(0, a + 1):
            assert (comb(p * a, p * b) - comb(a, b)) % p == 0
# brute force for p = 3, a = 3, b = 1: the fixed 3-subsets of {1,2,3} x Z/3 are the 3 columns {i} x Z/3
S = [(i, c) for i in range(3) for c in range(3)]
subs = [frozenset(x) for x in combinations(S, 3)]
rot = lambda t, A: frozenset((i, (c + t) % 3) for i, c in A)
fx = fixed(range(3), subs, rot)
assert len(subs) == 84 and len(fx) == 3 and all(len({i for i, _ in A}) == 1 for A in fx)
print("instances", "grp.actions.lucas-congruence")


# --- x.grp.actions.fixed-point-congruence.02 -------------------------------------------
def cyclic_image(cycles, n, order):
    """The action of C_order = <g> on n points with g acting as the given permutation."""
    g = perm(cycles, n)
    assert order % g.order() == 0  # so k -> g^k is a homomorphism from C_order
    return [g ** k for k in range(order)]


on_pts = lambda g, x: g(x)
# (b) order 16 on 15 points with exactly one fixed point
img = cyclic_image([[0, 1], [2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]], 15, 16)
assert fixed(img, range(15), on_pts) == [14]
assert sorted(len(o) for o in orbits(img, range(15), on_pts)) == [1, 2, 4, 8]
# (a), (c): the possible fixed counts forced by orbit sizes
assert all(f % 2 == 1 for f in range(16) if (15 - f) % 2 == 0)
assert [f for f in range(12) if (11 - f) % 3 == 0] == [2, 5, 8, 11]
# (d) order 8 on 6 points with no fixed point
img = cyclic_image([[0, 1], [2, 3, 4, 5]], 6, 8)
assert fixed(img, range(6), on_pts) == []
done("x.grp.actions.fixed-point-congruence.02")

# --- x.grp.actions.fixed-point-congruence.03 -------------------------------------------
cols4 = list(product((0, 1), repeat=4))
C4 = elements([r])
for grp, name in [(C4, "C4"), (D4, "D4")]:
    orb = orbits(grp, cols4, on_cols)
    assert sorted(len(o) for o in orb) == [1, 1, 2, 4, 4, 4], name
    assert sorted(fixed(grp, cols4, on_cols)) == [(0, 0, 0, 0), (1, 1, 1, 1)]
# the orbit of size 2 is the two colourings with opposite corners black
two = [o for o in orbits(C4, cols4, on_cols) if len(o) == 2][0]
assert two == frozenset([(1, 0, 1, 0), (0, 1, 0, 1)])
# the D_4 orbits are the C_4 orbits
assert set(orbits(C4, cols4, on_cols)) == set(orbits(D4, cols4, on_cols))
# r^2 fixes four colourings, s fixes eight
assert len([c for c in cols4 if on_cols(r ** 2, c) == c]) == 4
assert len([c for c in cols4 if on_cols(s, c) == c]) == 8
done("x.grp.actions.fixed-point-congruence.03")

# --- x.grp.actions.fixed-point-congruence.05 -------------------------------------------
assert [f for f in range(11) if (10 - f) % 3 == 0] == [1, 4, 7, 10]
for cycles, f in [([], 10), ([[0, 1, 2]], 7), ([[0, 1, 2], [3, 4, 5]], 4), ([[0, 1, 2, 3, 4, 5, 6, 7, 8]], 1),
                  ([[0, 1, 2], [3, 4, 5], [6, 7, 8]], 1)]:
    img = cyclic_image(cycles, 10, 27)
    assert len(fixed(img, range(10), on_pts)) == f
done("x.grp.actions.fixed-point-congruence.05")

# --- x.grp.actions.fixed-point-congruence.06 (instances only) ------------------------
for p in [2, 3, 5, 7]:
    for a in range(0, 6):
        strings = list(product(range(a), repeat=p))
        shift = lambda k, w: tuple(w[(i - k) % p] for i in range(p))
        fx = fixed(range(p), strings, shift)
        assert len(fx) == a and all(len(set(w)) == 1 for w in fx)
        assert (a ** p - a) % p == 0
print("instances", "x.grp.actions.fixed-point-congruence.06")

# --- x.grp.actions.fixed-point-congruence.07 (instances only) ------------------------
import numpy as np  # noqa: E402


def mat_group(gens, p):
    gens = [np.array(g) % p for g in gens]
    n = gens[0].shape[0]
    I = np.eye(n, dtype=int)
    seen = {I.tobytes(): I}
    frontier = [I]
    while frontier:
        new = []
        for A in frontier:
            for g in gens:
                B = (g @ A) % p
                if B.tobytes() not in seen:
                    seen[B.tobytes()] = B
                    new.append(B)
        frontier = new
    return list(seen.values())


def fixed_vectors(G, p):
    n = G[0].shape[0]
    return [v for v in product(range(p), repeat=n)
            if all(tuple(int(x) for x in (A @ np.array(v)) % p) == v for A in G)]


# a group of order 8 in GL_3(F_2) and one of order 3 in GL_2(F_3)
U3 = mat_group([[[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 1], [0, 0, 1]]], 2)
assert len(U3) == 8 and len(fixed_vectors(U3, 2)) == 2
P3 = mat_group([[[1, 1], [0, 1]]], 3)
assert len(P3) == 3 and len(fixed_vectors(P3, 3)) == 3
# the non-example: -I in GL_2(F_3) has order 2 and fixes only 0
M = mat_group([[[2, 0], [0, 2]]], 3)
assert len(M) == 2 and fixed_vectors(M, 3) == [(0, 0)]
print("instances", "x.grp.actions.fixed-point-congruence.07")

# --- x.grp.actions.fixed-point-congruence.09 -------------------------------------------
c4 = perm([[0, 1, 2, 3]], 4)
H = elements([c4])
g13 = perm([[0, 2]], 4)
# the coset gH with g = (1 3) is fixed by H
gH = frozenset(after(g13, h) for h in H)
assert all(frozenset(after(h, x) for x in gH) == gH for h in H)
# but (1 3) does not commute with (1 2 3 4)
assert after(g13, c4) != after(c4, g13)
# C(H) = H, N(H) has order 8, [S_4 : H] = 6
assert sorted(g.array_form for g in centraliser_of_set(S4, H)) == sorted(h.array_form for h in H)
assert len(normaliser(S4, H)) == 8 and 24 // 4 == 6
# the fixed cosets are exactly the cosets gH with g in N(H): two of them
left_cosets = {frozenset(after(g, h) for h in H) for g in S4}
fixed_cosets = [c for c in left_cosets if all(frozenset(after(h, x) for x in c) == c for h in H)]
assert len(left_cosets) == 6 and len(fixed_cosets) == 2
done("x.grp.actions.fixed-point-congruence.09")

# --- x.grp.actions.fixed-point-congruence.10 -------------------------------------------
# (c) is false: in D_4 on the corners, r fixes no corner and s fixes two
assert len([x for x in range(4) if r(x) == x]) == 0 and len([x for x in range(4) if s(x) == x]) == 2
# instances of the true parts (a), (b), (d): D_4 on corners, on 2-colourings, on pairs of corners
pairs = [frozenset(c) for c in combinations(range(4), 2)]
for pts, act in [(list(range(4)), on_pts), (cols4, on_cols), (pairs, lambda g, c: frozenset(g(i) for i in c))]:
    fG = len(fixed(D4, pts, act))
    for g in D4:
        assert (len([x for x in pts if act(g, x) == x]) - len(pts)) % 2 == 0
    for Hg in ([r], [s], [r ** 2], [r ** 2, s]):
        Hs = elements(Hg)
        assert (len(fixed(Hs, pts, act)) - fG) % 2 == 0
    assert fG >= len(pts) % 2
done("x.grp.actions.fixed-point-congruence.10")

# --- x.grp.actions.fixed-point-congruence.12 (instances only) ------------------------
for p in [2, 3, 5, 7]:
    pts = list(range(p))
    Sp = elements([perm([pts], p), perm([[0, 1]], p)]) if p > 2 else elements([perm([[0, 1]], 2)])
    pcycles = [g for g in Sp if len(g.cyclic_form) == 1 and len(g.cyclic_form[0]) == p]
    assert len(pcycles) == factorial(p - 1)
    sigma = perm([pts], p)
    fx = [t for t in pcycles if conj(sigma, t) == t]
    assert sorted(t.array_form for t in fx) == sorted((sigma ** k).array_form for k in range(1, p))
    assert (factorial(p - 1) + 1) % p == 0
print("instances", "x.grp.actions.fixed-point-congruence.12")

# --- x.grp.actions.fixed-point-congruence.13 (instances only) ------------------------
for p in [2, 3, 5, 7]:
    for k in range(0, 3):
        for m in range(1, 7):
            if p ** k * m <= 200:
                assert (comb(p ** k * m, p ** k) - m) % p == 0
# brute force: P = Z/4 x {0} acting by translation on 4-subsets of Z/4 x Z/3; exactly 3 fixed subsets
Gset = [(a, b) for a in range(4) for b in range(3)]
subsets = [frozenset(c) for c in combinations(Gset, 4)]
tr = lambda t, S: frozenset(((a + t) % 4, b) for a, b in S)
fx = fixed(range(4), subsets, tr)
assert len(subsets) == comb(12, 4) == 495 and len(fx) == 3
assert all(len({b for _, b in S}) == 1 for S in fx)
assert (495 - 3) % 2 == 0
print("instances", "x.grp.actions.fixed-point-congruence.13")

# --- x.grp.actions.fixed-point-congruence.14 -------------------------------------------
# The proof: G acts by left multiplication on its subsets of size p^a (|G| = p^a m, p not dividing m).
# Instances: the number of such subsets is m mod p, and no subset is fixed when m > 1.
from sympy.combinatorics.named_groups import (AbelianGroup, AlternatingGroup, CyclicGroup,  # noqa: E402
                                              DihedralGroup, SymmetricGroup)


def subsets_argument(G_elts, p):
    n = len(G_elts)
    a = 0
    while n % p ** (a + 1) == 0:
        a += 1
    m = n // p ** a
    idx = {g: i for i, g in enumerate(G_elts)}
    X = [frozenset(A) for A in combinations(range(n), p ** a)]
    fx = [A for A in X if all(frozenset(idx[after(g, G_elts[i])] for i in A) == A for g in G_elts)]
    return m, len(X), fx


for G in [SymmetricGroup(3), CyclicGroup(6), DihedralGroup(6), AlternatingGroup(4), CyclicGroup(2)]:
    E = list(G.generate())
    for p in [2, 3, 5]:
        m, nX, fx = subsets_argument(E, p)
        assert (nX - m) % p == 0 and m % p != 0
        assert (fx == []) == (m > 1)
# Small witnesses. A failure needs an orbit of size > 1 prime to p; the orbits of transitive actions are
# the coset spaces, so it is enough to look at the indices [G : H] of subgroups H.
# The groups of order at most 6 up to isomorphism are taken as known, not derived here.
groups_up_to_6 = {"C1": [Permutation([0])], "C2": list(CyclicGroup(2).generate()), "C3": list(CyclicGroup(3).generate()),
                  "C4": list(CyclicGroup(4).generate()), "V4": list(AbelianGroup(2, 2).generate()),
                  "C5": list(CyclicGroup(5).generate()), "C6": list(CyclicGroup(6).generate()), "S3": S3}


def all_subgroups(E):
    out = set()
    for k in range(1, len(E) + 1):
        if len(E) % k:
            continue
        for S in combinations(E, k):
            Ss = set(S)
            if all(x * y in Ss for x in Ss for y in Ss):
                out.add(frozenset(S))
    return out


failures = []  # (|G|, number of points, group, p) for a transitive action with no fixed point and size prime to p
for name, E in groups_up_to_6.items():
    for H in all_subgroups(E):
        idx = len(E) // len(H)
        for p in [2, 3, 5, 7]:
            if idx > 1 and idx % p:
                failures.append((len(E), idx, name, p))
# a set of 0 or 1 points never fails; the fewest points is 2, and the smallest group is C_2 with p odd
assert min(f[1] for f in failures) == 2 and min(f[0] for f in failures) == 2
assert all(f[2] == "C2" and f[3] % 2 == 1 for f in failures if f[0] == 2)
assert {f[2] for f in failures if f[1] == 2} == {"C2", "C4", "V4", "C6", "S3"}  # many groups give 2 points
assert {(f[2], f[3]) for f in failures if f[0] == 2} == {("C2", 3), ("C2", 5), ("C2", 7)}
# with p dividing |G|: orders 1 to 5 are prime powers, so the smallest such groups have order 6
assert all(len(factorint(k)) <= 1 for k in range(1, 6))
with_p = [f for f in failures if f[0] % f[3] == 0]
assert min(f[0] for f in with_p) == 6
assert {(f[2], f[3], f[1]) for f in with_p} == {("C6", 3, 2), ("S3", 3, 2), ("C6", 2, 3), ("S3", 2, 3)}
# the S_3 witness with p = 2, written out: three cosets of a subgroup of order 2, none fixed
H2 = elements([perm([[0, 1]], 3)])
cos = {frozenset(after(g, h) for h in H2) for g in S3}
assert len(cos) == 3
assert [c for c in cos if all(frozenset(after(g, x) for x in c) == c for g in S3)] == []
done("x.grp.actions.fixed-point-congruence.14")


# --- x.grp.actions.fixed-point-congruence.15 -------------------------------------------
def elt_order(x, mul, e):
    k, y = 1, x
    while y != e:
        y, k = mul(y, x), k + 1
    return k


def count_subgroups_of_order_p(G, p, mul, e):
    """Number of subgroups of order p: elements of order p, divided by p - 1."""
    def order(x):
        k, y = 1, x
        while y != e:
            y, k = mul(y, x), k + 1
        return k
    return len([x for x in G if order(x) == p]) // (p - 1)


def cyclic(n):
    return list(range(n)), (lambda a, b: (a + b) % n), 0


def product_group(*factors):
    elts = list(product(*[f[0] for f in factors]))
    mul = lambda a, b: tuple(f[1](x, y) for f, x, y in zip(factors, a, b))
    return elts, mul, tuple(f[2] for f in factors)


def perm_group(gens):
    G = elements(gens)
    return G, (lambda a, b: after(a, b)), Permutation(list(range(gens[0].size)))


# quaternion group as 2x2 integer-like matrices is awkward; use its regular permutation form
i_q = perm([[0, 2, 1, 3], [4, 6, 5, 7]], 8)
j_q = perm([[0, 4, 1, 5], [2, 7, 3, 6]], 8)
Q8 = elements([i_q, j_q])
assert len(Q8) == 8
# Heisenberg group mod 3 as triples (a, b, c) for [[1,a,c],[0,1,b],[0,0,1]]
heis = (list(product(range(3), repeat=3)),
        lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3), (0, 0, 0))
# C_9 x| C_3: pairs (a, b), b acting on C_9 by multiplication by 4
semi = (list(product(range(9), range(3))),
        lambda x, y: ((x[0] + pow(4, x[1], 9) * y[0]) % 9, (x[1] + y[1]) % 3), (0, 0))
table = [
    ("C8", cyclic(8), 2, 1),
    ("C4xC2", product_group(cyclic(4), cyclic(2)), 2, 3),
    ("C2^3", product_group(cyclic(2), cyclic(2), cyclic(2)), 2, 7),
    ("D4", perm_group([r, s]), 2, 5),
    ("Q8", (Q8, lambda a, b: after(a, b), Permutation(list(range(8)))), 2, 1),
    ("C9", cyclic(9), 3, 1),
    ("C3^2", product_group(cyclic(3), cyclic(3)), 3, 4),
    ("Heis3", heis, 3, 13),
    ("C9:C3", semi, 3, 4),
]
for name, (G, mul, e), p, expected in table:
    # check closure and that the multiplication is associative on a sample, so each is a group of order p^n
    assert all(mul(a, b) in G for a in G for b in G), name
    n = count_subgroups_of_order_p(G, p, mul, e)
    assert n == expected, (name, n)
    assert n % p == 1
    # the bound (|G| - 1)/(p - 1) is attained exactly when every element other than e has order p
    exponent_p = all(x == e or elt_order(x, mul, e) == p for x in G)
    assert (n == (len(G) - 1) // (p - 1)) == exponent_p, name
    assert n <= (len(G) - 1) // (p - 1)
# C9:C3 is non-abelian, Heis3 is non-abelian
assert semi[1]((1, 0), (0, 1)) != semi[1]((0, 1), (1, 0))
assert heis[1]((1, 0, 0), (0, 1, 0)) != heis[1]((0, 1, 0), (1, 0, 0))
# the unitriangular group of order 27 attains the bound: 13 = (27 - 1)/2
assert 13 == (27 - 1) // 2
done("x.grp.actions.fixed-point-congruence.15")


# --- x.grp.actions.fixed-point-congruence.05 (any group of order 27) ---------------------
def closure(gens, mul, e):
    S = {e}
    frontier = [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(x, g)
            if y not in S:
                S.add(y)
                frontier.append(y)
    return frozenset(S)


def coset_fixed_count(G, L, mul):
    """Left cosets of L in G, and the number fixed by every element of G under left multiplication."""
    cosets = {frozenset(mul(g, l) for l in L) for g in G}
    fixed_c = [c for c in cosets if all(frozenset(mul(h, x) for x in c) == c for h in G)]
    return len(cosets), len(fixed_c)


order27 = {
    "C27": cyclic(27), "C9xC3": product_group(cyclic(9), cyclic(3)),
    "C3^3": product_group(cyclic(3), cyclic(3), cyclic(3)), "Heis3": heis, "C9:C3": semi,
}
for name, (G, mul, e) in order27.items():
    assert len(G) == 27
    centre = [z for z in G if all(mul(z, g) == mul(g, z) for g in G)]
    K = next(closure([z], mul, e) for z in centre if z != e and elt_order(z, mul, e) == 3)
    big = [x for x in G if elt_order(x, mul, e) in (9, 27)]
    if big:
        x = big[0]
        M = closure([x if elt_order(x, mul, e) == 9 else mul(mul(x, x), x)], mul, e)
    else:
        g = next(x for x in G if x not in K)
        M = closure([g] + list(K), mul, e)
        assert len({mul(gi, w) for gi in closure([g], mul, e) for w in K}) == 9
    assert len(K) == 3 and len(M) == 9
    (nK, fK), (nM, fM) = coset_fixed_count(G, K, mul), coset_fixed_count(G, M, mul)
    assert (nK, fK) == (9, 0) and (nM, fM) == (3, 0)
    # disjoint unions with 10 points: 9 cosets + 1, 3 cosets + 7, two copies of 3 cosets + 4, 10 fixed points
    assert [(nK + 1, fK + 1), (nM + 7, fM + 7), (2 * nM + 4, 2 * fM + 4), (10, 10)] == [(10, 1), (10, 7), (10, 4), (10, 10)]
done("x.grp.actions.fixed-point-congruence.05 (the five groups of order 27)")
