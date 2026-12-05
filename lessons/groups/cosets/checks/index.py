"""Checks of the concrete claims in 03-index.md.

Run from the cluster directory: python3 checks/index.py
Needs sympy (pip install sympy). Points are numbered from 0 here, from 1 in the lesson.
"""
from itertools import combinations, product
from math import factorial, gcd

from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import AlternatingGroup, CyclicGroup, DihedralGroup, SymmetricGroup
from sympy.combinatorics.group_constructs import DirectProduct


def perm(cycles, n):
    """A permutation of 0..n-1 from 1-based cycles, as the lesson writes them."""
    return Permutation([[i - 1 for i in c] for c in cycles], size=n)


def after(*gs):
    """The lesson's product g1 g2 ... gn: apply gn first and g1 last.

    sympy's a * b applies a first, the opposite of the lesson's convention, so the factors are reversed.
    """
    out = gs[-1]
    for g in reversed(gs[:-1]):
        out = out * g
    return out


def elements(group):
    return frozenset(group.generate())


def gen(gens, n):
    return elements(PermutationGroup(list(gens) + [Permutation([], size=n)]))


def left_cosets(G, H):
    return {frozenset(after(g, h) for h in H) for g in G}


def right_cosets(G, H):
    return {frozenset(after(h, g) for h in H) for g in G}


def is_left_transversal(X, G, K):
    X = list(X)
    return all(sum(1 for x in X if x in c) == 1 for c in left_cosets(G, K)) and len(X) == len(left_cosets(G, K))


def subgroups(G, n):
    """All subgroups of a small group G (a set of permutations of degree n): closures of triples."""
    G = list(G)
    out = set()
    for a in G:
        for b in G:
            out.add(gen([a, b], n))
    for a, b, c in product(G, repeat=3):
        out.add(gen([a, b, c], n))
    return out


def maximal_subgroups(G, subs):
    proper = [M for M in subs if M != G]
    return [M for M in proper if not any(M < L for L in proper)]


def done(unit):
    print("ok", unit)


e4 = perm([], 4)
S4 = elements(SymmetricGroup(4))
A4 = frozenset(g for g in S4 if g.is_even)
V4 = frozenset({e4, perm([[1, 2], [3, 4]], 4), perm([[1, 3], [2, 4]], 4), perm([[1, 4], [2, 3]], 4)})
assert len(S4) == 24 and len(A4) == 12 and V4 <= A4 and gen(V4, 4) == V4

# --- grp.cosets.pair-two-towers-of-index-six --------------------------------------
# Case 1, in Z: the residues mod 6 of the evens are 0, 2, 4 and of the odds 1, 3, 5.
box = range(-60, 60)
classes6 = {r: {x for x in box if x % 6 == r} for r in range(6)}
evens, odds = {x for x in box if x % 2 == 0}, {x for x in box if x % 2 == 1}
assert evens == classes6[0] | classes6[2] | classes6[4] and odds == classes6[1] | classes6[3] | classes6[5]
# Case 2, in S_4: the left cosets of V_4 in A_4 and in the odd permutations
c123, c132, t12 = perm([[1, 2, 3]], 4), perm([[1, 3, 2]], 4), perm([[1, 2]], 4)
assert after(t12, c123) == perm([[2, 3]], 4) and after(t12, c132) == perm([[1, 3]], 4)
coset = lambda g, H: frozenset(after(g, h) for h in H)
assert left_cosets(A4, V4) == {V4, coset(c123, V4), coset(c132, V4)}
odd = S4 - A4
assert left_cosets(S4, A4) == {A4, odd} and coset(t12, A4) == odd
assert {c for c in left_cosets(S4, V4) if c <= odd} == {coset(t12, V4), coset(perm([[2, 3]], 4), V4),
                                                        coset(perm([[1, 3]], 4), V4)}
assert len(left_cosets(S4, V4)) == 6 == 2 * 3
done("grp.cosets.pair-two-towers-of-index-six")

# --- grp.cosets.index: left and right counts agree (instances) ---------------------
for H in subgroups(S4, 4):
    assert len(left_cosets(S4, H)) == len(right_cosets(S4, H)) == 24 // len(H)
    # inversion carries each left coset gH onto the right coset H g^-1
    for c in left_cosets(S4, H):
        inv = frozenset(x ** -1 for x in c)
        assert inv in right_cosets(S4, H)
done("grp.cosets.index (instances in S_4; the statement is proved in the text)")


# --- grp.cosets.eg-familiar-indices ---------------------------------------------
def matrices(p, n):
    for entries in product(range(p), repeat=n * n):
        yield tuple(tuple(entries[i * n:(i + 1) * n]) for i in range(n))


def det_mod(m, p):
    n = len(m)
    if n == 1:
        return m[0][0] % p
    return sum((-1) ** j * m[0][j] * det_mod(tuple(row[:j] + row[j + 1:] for row in m[1:]), p) for j in range(n)) % p


def mat_mul(a, b, p):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))


def mat_inv(a, p, group):
    ident = tuple(tuple(int(i == j) for j in range(len(a))) for i in range(len(a)))
    return next(b for b in group if mat_mul(a, b, p) == ident)


# [Z : nZ] = n: the residues 0, ..., n-1 meet each coset once
for n in range(1, 13):
    assert len({x % n for x in box}) == n
for p, n in ((2, 2), (3, 2), (5, 2), (7, 2), (2, 3), (3, 3)):
    GL = [m for m in matrices(p, n) if det_mod(m, p) != 0]
    SL = [m for m in GL if det_mod(m, p) == 1]
    assert len(GL) == (p - 1) * len(SL)
    if (p, n) == (3, 2):
        assert len(GL) == 48 and len(SL) == 24
    if n == 2 and p <= 3:
        # the left coset A SL is exactly the set of matrices with the determinant of A
        SLset = set(SL)
        for A in GL:
            assert {mat_mul(A, B, p) for B in SL} == {B for B in GL if det_mod(B, p) == det_mod(A, p)}
    # every non-zero value is a determinant: diag(d, 1, ..., 1)
    for d in range(1, p):
        D = tuple(tuple((d if i == 0 else 1) if i == j else 0 for j in range(n)) for i in range(n))
        assert det_mod(D, p) == d
done("grp.cosets.eg-familiar-indices (instances; the unit is not marked script)")

# --- grp.cosets.eg-lattice-index --------------------------------------------------
# L spanned by (2, 1) and (1, 3): (x, y) in L iff y = 3x mod 5; transversal (i, 0), 0 <= i < 4
L = {(2 * a + b, a + 3 * b) for a in range(-40, 41) for b in range(-40, 41)}
small = [(x, y) for x in range(-12, 13) for y in range(-12, 13)]
assert all(((x, y) in L) == ((y - 3 * x) % 5 == 0) for x, y in small)
assert sorted((-3 * i) % 5 for i in range(5)) == [0, 1, 2, 3, 4]
assert [(0 - 3 * i) % 5 for i in range(5)] == [0, 2, 4, 1, 3]   # residues of y - 3x on (i, 0)
assert (1 - 3 * 2) % 5 == 0 and (3 - 3 * 1) % 5 == 0            # both spanning vectors satisfy y = 3x mod 5
assert abs(2 * 3 - 1 * 1) == 5
done("grp.cosets.eg-lattice-index")

# --- grp.cosets.eg-transversals-v4-a4-s4 -------------------------------------------
S_ = [e4, t12]
T_ = [e4, c123, c132]
assert is_left_transversal(S_, S4, A4) and is_left_transversal(T_, A4, V4)
ST = [after(s, t) for s in S_ for t in T_]
assert len(set(ST)) == 6 and is_left_transversal(ST, S4, V4)
assert set(ST) == {g for g in S4 if g(3) == 3}            # the stabiliser of 4, a copy of S_3
assert set(ST) == {e4, c123, c132, t12, perm([[2, 3]], 4), perm([[1, 3]], 4)}
done("grp.cosets.eg-transversals-v4-a4-s4")

# --- grp.cosets.false-same-index-isomorphic ----------------------------------------
r, s = perm([[1, 2, 3, 4]], 4), perm([[2, 4]], 4)
D4 = gen([r, s], 4)
rot = gen([r], 4)
four = frozenset({e4, after(r, r), s, after(r, r, s)})
assert len(D4) == 8 and gen(four, 4) == four and after(r, r, s) == perm([[1, 3]], 4)
assert len(D4) // len(rot) == len(D4) // len(four) == 2
assert max(g.order() for g in rot) == 4 and max(g.order() for g in four) == 2


def order_profile(H):
    return sorted(g.order() for g in H)


def small_groups():
    """The groups of order less than 12, one of each isomorphism type, as permutation groups."""
    q8 = PermutationGroup([Permutation([[0, 1, 2, 3], [4, 5, 6, 7]]), Permutation([[0, 4, 2, 6], [1, 7, 3, 5]])])
    out = {}
    for n in range(1, 12):
        out[f"C{n}"] = CyclicGroup(n)
    out["V4"] = DirectProduct(CyclicGroup(2), CyclicGroup(2))
    out["S3"] = SymmetricGroup(3)
    out["C4xC2"] = DirectProduct(CyclicGroup(4), CyclicGroup(2))
    out["C2^3"] = DirectProduct(CyclicGroup(2), CyclicGroup(2), CyclicGroup(2))
    out["D4"] = DihedralGroup(4)
    out["Q8"] = q8
    out["C3xC3"] = DirectProduct(CyclicGroup(3), CyclicGroup(3))
    out["D5"] = DihedralGroup(5)
    return out


groups = small_groups()
assert len(groups) == 19
assert groups["Q8"].order() == 8 and not groups["Q8"].is_abelian
assert sorted(g.order() for g in groups["Q8"].generate()) == [1, 2, 4, 4, 4, 4, 4, 4]
subs_of = {}
for name, grp in groups.items():
    G = elements(grp)
    subs_of[name] = (G, subgroups(G, grp.degree))
# no group of order less than 8 has two non-isomorphic subgroups of the same index; for orders
# below 8 a group is determined by the orders of its elements, so equal profiles suffice
for name, (G, subs) in subs_of.items():
    if len(G) < 8:
        for H1, H2 in combinations(subs, 2):
            if len(H1) == len(H2):
                assert order_profile(H1) == order_profile(H2), name
done("grp.cosets.false-same-index-isomorphic")

# --- grp.cosets.false-maximal-has-prime-index --------------------------------------
subsA4 = subgroups(A4, 4)
P3 = gen([c123], 4)
assert len(P3) == 3 and len(A4) // len(P3) == 4
assert [M for M in subsA4 if P3 < M] == [A4]                 # nothing strictly between
assert not any(len(M) == 6 for M in subsA4)
assert P3 in maximal_subgroups(A4, subsA4)
for name, (G, subs) in subs_of.items():
    for M in maximal_subgroups(G, subs):
        idx = len(G) // len(M)
        assert idx in (2, 3, 5, 7, 11), (name, idx)
done("grp.cosets.false-maximal-has-prime-index")

# --- grp.cosets.false-tower-without-containment -----------------------------------
e3 = perm([], 3)
S3 = elements(SymmetricGroup(3))
H12, H13 = gen([perm([[1, 2]], 3)], 3), gen([perm([[1, 3]], 3)], 3)
assert len(left_cosets(S3, H13)) == 3
assert len(left_cosets(S3, H12)) * len(left_cosets(H12, H12 & H13)) == 3 * 2
assert H12 & H13 == {e3} and len(left_cosets(S3, H12 & H13)) == 6     # [G : H meet K] = 6
assert len(left_cosets(H13, H12 & H13)) == 2                          # [K : H meet K] = 2, the factor lost
done("grp.cosets.false-tower-without-containment")

# --- grp.cosets.false-index-power-lands ---------------------------------------------
g13 = perm([[1, 3]], 3)
assert len(left_cosets(S3, H12)) == 3 and after(g13, g13, g13) == g13 and g13 not in H12
assert after(g13, g13) == e3                                  # the least k with g^k in H is 2
done("grp.cosets.false-index-power-lands")


# --- exercises -----------------------------------------------------------------
def power(g, k):
    out = Permutation([], size=g.size)
    for _ in range(k):
        out = after(g, out)
    return out


# Exercise 1
c1234 = perm([[1, 2, 3, 4]], 4)
assert len(S4) // len(gen([c1234], 4)) == 6
assert sorted({x % 10 for x in box if x % 2 == 0}) == [0, 2, 4, 6, 8]
GL5 = [m for m in matrices(5, 2) if det_mod(m, 5) != 0]
assert len(GL5) // len([m for m in GL5 if det_mod(m, 5) == 1]) == 4
GL3 = [m for m in matrices(3, 2) if det_mod(m, 3) != 0]
U3 = [m for m in GL3 if m[0][0] == 1 and m[1][1] == 1 and m[1][0] == 0]
assert len(GL3) == 48 and len(U3) == 3 and len(GL3) // len(U3) == 16
done("x.grp.cosets.index.01")

# Exercise 2
assert 60 // 12 == 5
S5 = elements(SymmetricGroup(5))
S4in5 = frozenset(g for g in S5 if g(4) == 4)
A4in5 = frozenset(g for g in S4in5 if g.is_even)
assert len(left_cosets(S5, A4in5)) == 10 == len(left_cosets(S5, S4in5)) * len(left_cosets(S4in5, A4in5))
assert [d for d in range(1, 36) if 35 % d == 0] == [1, 5, 7, 35]
for d in (1, 5, 7, 35):                       # Z >= dZ >= 35Z with [Z : dZ] = d
    assert 35 % d == 0 and len({x % d for x in box}) == d
done("x.grp.cosets.index.02")

# Exercise 8: in S_4 the stabiliser of 4 is maximal of index 4; <(1 2 3 4)> is not maximal
subsS4 = subgroups(S4, 4)
stab4 = frozenset(g for g in S4 if g(3) == 3)
assert len(S4) // len(stab4) == 4 and [M for M in subsS4 if stab4 < M] == [S4]
C4 = gen([c1234], 4)
D4b = gen([c1234, perm([[1, 3]], 4)], 4)
assert len(D4b) == 8 and C4 < D4b < S4
assert sorted(len(S4) // len(M) for M in maximal_subgroups(S4, subsS4)) == [2, 3, 3, 3, 4, 4, 4, 4]
# the left coset sigma S is the set of permutations sending 4 where sigma does; four cosets
for sg in S4:
    assert coset(sg, stab4) == frozenset(g for g in S4 if g(3) == sg(3))
assert len(left_cosets(S4, stab4)) == 4
# for j != 4 and i in {1, 2, 3}, tau = (j i) (or e) lies in S and tau sigma sends 4 to i
for sg in S4 - stab4:
    j = sg(3)
    for i in range(3):
        tau = e4 if i == j else Permutation([[i, j]], size=4)
        assert tau in stab4 and after(tau, sg)(3) == i
done("x.grp.cosets.index.08")

# Exercise 9: D_6 on the vertices of a hexagon, r = (1 2 3 4 5 6), s = (2 6)(3 5)
r6, s6 = perm([[1, 2, 3, 4, 5, 6]], 6), perm([[2, 6], [3, 5]], 6)
e6 = perm([], 6)
D6 = gen([r6, s6], 6)
assert len(D6) == 12 and after(s6, r6, s6 ** -1) == r6 ** -1
R = lambda i: power(r6, i % 6)
K9 = frozenset({e6, s6})
H9 = gen([R(2), s6], 6)
assert H9 == {R(0), R(2), R(4), s6, after(R(2), s6), after(R(4), s6)}
S9 = [e6, after(R(1), s6)]
T9 = [e6, after(R(2), s6), R(4)]
assert is_left_transversal(S9, D6, H9) and is_left_transversal(T9, H9, K9)
assert after(R(1), s6, R(2), s6) == R(5) and after(R(1), s6, R(4)) == after(R(3), s6)
ST9 = [after(a, b) for a in S9 for b in T9]
assert set(ST9) == {e6, after(R(2), s6), R(4), after(R(1), s6), R(5), after(R(3), s6)}
assert is_left_transversal(ST9, D6, K9)
for i in range(6):                            # the left cosets of K are r^i K = {r^i, r^i s}
    assert frozenset({R(i), after(R(i), s6)}) in left_cosets(D6, K9)
done("x.grp.cosets.index.09")

# Exercise 12: index 2 in Z x Z (through (Z/2)^2) and in Q_8
Z2sq = list(product(range(2), repeat=2))
idx2 = [set(c) | {(0, 0)} for c in combinations(Z2sq[1:], 1)]
assert len(idx2) == 3 and all(((a[0] + b[0]) % 2, (a[1] + b[1]) % 2) in X for X in idx2 for a in X for b in X)
for v in [(1, 0), (0, 1), (1, 1)]:            # H = 2Z^2 + {0, v}: closed under addition in a box
    H = {(x, y) for x in range(-8, 9) for y in range(-8, 9)
         if (x % 2, y % 2) in {(0, 0), v}}
    assert all(((a[0] + b[0]) % 2, (a[1] + b[1]) % 2) in {(0, 0), v} for a in H for b in H)
G8, subs8 = subs_of["Q8"]
index_two_q8 = [M for M in subs8 if len(M) == 4]
assert len(index_two_q8) == 3 and all(max(g.order() for g in M) == 4 for M in index_two_q8)
squares = {after(g, g) for g in G8}
assert len(squares) == 2 and all(squares <= M for M in index_two_q8)
done("x.grp.cosets.index.12")

# Exercise 13: S_4, H the stabiliser of 4
for cyc, k_least, in_H in (([[1, 2, 4]], 3, False), ([[1, 2], [3, 4]], 2, True), ([[1, 2, 3, 4]], 4, True)):
    g = perm(cyc, 4)
    ks = [k for k in range(1, 25) if power(g, k) in stab4]
    assert ks[0] == k_least and (power(g, 4) in stab4) == in_H
    assert len({frozenset(after(power(g, j), h) for h in stab4) for j in range(24)}) == k_least
done("x.grp.cosets.index.13")

# Exercise 15: products ts need not be a left transversal
H15 = gen([perm([[1, 2]], 3)], 3)
S15 = [e3, perm([[1, 3]], 3), perm([[1, 3, 2]], 3)]
T15 = [e3, perm([[1, 2]], 3)]
assert is_left_transversal(S15, S3, H15) and is_left_transversal(T15, H15, frozenset({e3}))
assert after(perm([[1, 2]], 3), perm([[1, 3]], 3)) == perm([[1, 3, 2]], 3)
assert after(perm([[1, 2]], 3), perm([[1, 3, 2]], 3)) == perm([[1, 3]], 3)
TS15 = [after(t, s_) for t in T15 for s_ in S15]
assert len(set(TS15)) == 4 and not is_left_transversal(TS15, S3, frozenset({e3}))
assert not all(sum(1 for x in S15 if x in c) == 1 for c in right_cosets(S3, H15))
# part (b) in instances: for K trivial, TS = HS is all of G without repeats iff S is a right transversal
for S_try in product(*[sorted(c, key=lambda p: p.array_form) for c in left_cosets(S3, H15)]):
    hs = [after(h, x) for h in H15 for x in S_try]
    right = all(sum(1 for x in S_try if x in c) == 1 for c in right_cosets(S3, H15))
    assert (len(set(hs)) == 6) == right
done("x.grp.cosets.index.15")


# Exercise 16 (instances only): R = R_X u R_X^-1 and <R_X> = H
def schreier_sets(X, T, Hset):
    def bar(g):
        return next(t for t in T if after(t ** -1, g) in Hset)
    RX = {after(bar(after(x, t)) ** -1, x, t) for x in X for t in T}
    Y = list(X) + [x ** -1 for x in X]
    R_ = {after(bar(after(y, t)) ** -1, y, t) for y in Y for t in T}
    return RX, R_


X16 = [perm([[1, 2]], 4), c1234]
T16 = [e4] + [next(g for g in S4 if g(3) == j) for j in range(3)]
RX16, R16 = schreier_sets(X16, T16, stab4)
assert R16 == RX16 | {x ** -1 for x in RX16} and gen(RX16, 4) == stab4 == gen(R16, 4)
assert len(RX16) <= len(T16) * len(X16)
# G = Z, X = {1}, H = 2Z, T = {0, 1}, additively
bar_z = lambda g: g % 2
RX_z = {-bar_z(1 + t) + 1 + t for t in (0, 1)}
R_z = {-bar_z(y + t) + y + t for y in (1, -1) for t in (0, 1)}
assert R_z == {-2, 0, 2} and RX_z == {0, 2}
done("x.grp.cosets.index.16 (instances only)")

# Exercise 17: subgroups of index 2 in (Z/2)^n number 2^n - 1; index p in (Z/p)^n: (p^n - 1)/(p - 1)
def count_index_subgroups(p, n):
    vecs = list(product(range(p), repeat=n))
    # kernels of non-zero functionals, counted once per kernel
    kernels = {frozenset(v for v in vecs if sum(x * y for x, y in zip(a, v)) % p == 0) for a in vecs if any(a)}
    assert all(len(k) == p ** (n - 1) for k in kernels)
    # every subgroup of index p is such a kernel: check by brute force for the smallest cases
    if p ** n <= 16:
        subs = set()
        for gens in combinations(vecs, n - 1):
            span = {tuple([0] * n)}
            frontier = list(span)
            while frontier:
                x = frontier.pop()
                for g_ in gens:
                    y = tuple((u + w) % p for u, w in zip(x, g_))
                    if y not in span:
                        span.add(y)
                        frontier.append(y)
            if len(span) == p ** (n - 1):
                subs.add(frozenset(span))
        assert subs == kernels
    return len(kernels)


assert [count_index_subgroups(2, n) for n in (1, 2, 3, 4)] == [1, 3, 7, 15]
assert count_index_subgroups(3, 2) == 4 == (3 ** 2 - 1) // (3 - 1)
done("x.grp.cosets.index.17")


# Exercise 18 (instances only): the index of the lattice spanned by (a, b), (c, d) is |ad - bc|
def lattice_index(a, b, c, d):
    D = abs(a * d - b * c)
    pts = [(x, y) for x in range(D) for y in range(D)]

    def in_lattice(x, y):          # solve m (a, b) + n (c, d) = (x, y) by Cramer's rule
        det = a * d - b * c
        m_num, n_num = x * d - y * c, a * y - b * x
        return m_num % det == 0 and n_num % det == 0

    reps = []
    for p_ in pts:
        if not any(in_lattice(p_[0] - q[0], p_[1] - q[1]) for q in reps):
            reps.append(p_)
    return len(reps), D


for vecs4 in ((2, 1, 1, 3), (3, 0, 0, 4), (4, 6, 2, 5), (1, 2, 3, 4), (5, 3, 2, 7), (6, 4, 4, 6)):
    got, D = lattice_index(*vecs4)
    assert got == D, (vecs4, got, D)
done("x.grp.cosets.index.18 (instances only)")

# Arithmetic in the text: n! and lcm(1, ..., n) are multiples of every k <= n
for n in range(1, 10):
    l_ = 1
    for k in range(1, n + 1):
        l_ = l_ * k // gcd(l_, k)
    assert all(factorial(n) % k == 0 and l_ % k == 0 for k in range(1, n + 1))
done("grp.cosets.power-lands-in-finite-index (arithmetic)")
