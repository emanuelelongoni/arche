"""Checks of the concrete claims in 01-direct-product.md.

Run from the cluster directory: python3 checks/direct_product.py
Plain Python. A finite group is a pair (elements, multiply). Permutations are tuples of
images of 0, 1, ..., n-1 (points are numbered from 0 here, from 1 in the lesson) and
compose right to left, as in the lesson: (p q)(i) = p(q(i)).
"""
from fractions import Fraction
from itertools import product as cartesian
from math import gcd, lcm


def done(unit):
    print("ok", unit)


# --- small groups ------------------------------------------------------------------

def cyclic(n):
    """Z/n under addition."""
    return list(range(n)), lambda a, b: (a + b) % n


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(q)))


def perm_from_cycles(cycles, n):
    """1-based cycles, as written in the lesson, to a 0-based tuple."""
    img = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            img[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def generate(gens, mul, identity):
    elts, frontier = {identity}, [identity]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in elts:
                    elts.add(y)
                    new.append(y)
        frontier = new
    return sorted(elts)


def perm_group(gens, n):
    return generate(gens, compose, tuple(range(n))), compose


def sym(n):
    return perm_group([perm_from_cycles([[1, 2]], n), perm_from_cycles([list(range(1, n + 1))], n)], n)


def alt(n):
    G, mul = sym(n)
    return [p for p in G if parity(p) == 0], mul


def parity(p):
    seen, s = set(), 0
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            s += length - 1
    return s % 2


def dihedral(n):
    """D_n, of order 2n, as permutations of the vertices 0..n-1 of a regular n-gon."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return perm_group([r, s], n)


def quaternion():
    """Q_8 as pairs (sign, unit) with units 1, i, j, k."""
    table = {("1", x): (1, x) for x in "1ijk"}
    table.update({(x, "1"): (1, x) for x in "1ijk"})
    table.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
                  ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
                  ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})

    def mul(a, b):
        s, u = table[(a[1], b[1])]
        return (a[0] * b[0] * s, u)
    return [(s, u) for s in (1, -1) for u in "1ijk"], mul


def direct(*groups):
    """External direct product of finitely many groups (elements, multiply)."""
    elts = list(cartesian(*[g[0] for g in groups]))
    muls = [g[1] for g in groups]
    return elts, lambda a, b: tuple(m(x, y) for m, x, y in zip(muls, a, b))


def identity(G):
    elts, mul = G
    return next(e for e in elts if all(mul(e, x) == x for x in elts))


def order(G, x):
    elts, mul = G
    e, y, k = identity(G), x, 1
    while y != e:
        y, k = mul(x, y), k + 1
    return k


def order_counts(G):
    counts = {}
    for x in G[0]:
        k = order(G, x)
        counts[k] = counts.get(k, 0) + 1
    return dict(sorted(counts.items()))


def is_abelian(G):
    elts, mul = G
    return all(mul(a, b) == mul(b, a) for a in elts for b in elts)


def inverse(G, x):
    elts, mul = G
    e = identity(G)
    return next(y for y in elts if mul(x, y) == e)


def centre(G):
    elts, mul = G
    return sorted(z for z in elts if all(mul(z, x) == mul(x, z) for x in elts))


def classes(G):
    elts, mul = G
    left, out = set(elts), []
    for x in elts:
        if x in left:
            cl = {mul(mul(g, x), inverse(G, g)) for g in elts}
            left -= cl
            out.append(frozenset(cl))
    return out


def subgroups(G, max_gens=3):
    elts, mul = G
    e = identity(G)
    found = set()
    for k in range(0, max_gens + 1):
        for gens in cartesian(elts, repeat=k):
            found.add(frozenset(generate(list(gens), mul, e)))
    return found


def is_normal(G, N):
    elts, mul = G
    return all(mul(mul(g, n), inverse(G, g)) in N for g in elts for n in N)


def is_hom(A, B, f):
    return all(f[A[1](x, y)] == B[1](f[x], f[y]) for x in A[0] for y in A[0])


def splits_as_product(G):
    """Pairs (N, M) of non-trivial normal subgroups with multiplication N x M -> G an isomorphism."""
    elts, mul = G
    e = identity(G)
    normal = [N for N in subgroups(G) if 1 < len(N) < len(elts) and is_normal(G, N)]
    out = []
    for N in normal:
        for M in normal:
            if len(N) * len(M) != len(elts) or N & M != {e}:
                continue
            NM = (sorted(N), mul)
            MM = (sorted(M), mul)
            P = direct(NM, MM)
            f = {(n, m): mul(n, m) for n, m in P[0]}
            if len(set(f.values())) == len(elts) and is_hom(P, G, f):
                out.append((N, M))
    return out


C2, C3, C4, C6, C8 = cyclic(2), cyclic(3), cyclic(4), cyclic(6), cyclic(8)
S3, S4, A4 = sym(3), sym(4), alt(4)
D4, D6 = dihedral(4), dihedral(6)
Q8 = quaternion()
assert len(S3[0]) == 6 and len(S4[0]) == 24 and len(A4[0]) == 12
assert len(D4[0]) == 8 and len(D6[0]) == 12 and len(Q8[0]) == 8

# --- grp.products.pair-klein-and-six ------------------------------------------------
V = direct(C2, C2)
assert sorted(V[0]) == [(0, 0), (0, 1), (1, 0), (1, 1)]
assert all(V[1](x, x) == (0, 0) for x in V[0])
assert order_counts(V) == {1: 1, 2: 3}
assert V[1]((1, 0), (0, 1)) == (1, 1) and V[1]((1, 0), (1, 1)) == (0, 1) and V[1]((0, 1), (1, 1)) == (1, 0)
W = direct(C2, C3)
add = W[1]
assert {x: order(W, x) for x in W[0]} == {(0, 0): 1, (1, 0): 2, (0, 1): 3, (0, 2): 3, (1, 1): 6, (1, 2): 6}
order6 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
table = {  # the rows of the additive table in the lesson
    (0, 1): [(0, 1), (0, 2), (0, 0), (1, 1), (1, 2), (1, 0)],
    (0, 2): [(0, 2), (0, 0), (0, 1), (1, 2), (1, 0), (1, 1)],
    (1, 0): [(1, 0), (1, 1), (1, 2), (0, 0), (0, 1), (0, 2)],
    (1, 1): [(1, 1), (1, 2), (1, 0), (0, 1), (0, 2), (0, 0)],
    (1, 2): [(1, 2), (1, 0), (1, 1), (0, 2), (0, 0), (0, 1)],
}
assert [add((0, 0), y) for y in order6] == order6
for x, row in table.items():
    assert [add(x, y) for y in order6] == row
assert add((1, 2), (1, 2)) == (0, 1)
assert add((1, 0), (0, 2)) == (1, 2)
multiples, y = [], (0, 0)
for k in range(1, 7):
    y = add(y, (1, 1))
    multiples.append(y)
assert multiples == [(1, 1), (0, 2), (1, 0), (0, 1), (1, 2), (0, 0)]
assert multiples[2] == (1, 0)  # 3(1, 1) = (1, 0)
done("grp.products.pair-klein-and-six")

# --- grp.products.eg-mixed-operations -----------------------------------------------
def mixed(x, y):
    return (x[0] + y[0], x[1] * y[1], (x[2] * y[2]) % 10)


u = (3, Fraction(2), 3)
v = (-5, Fraction(1, 4), 7)
assert mixed(u, v) == (-2, Fraction(1, 2), 1)
assert mixed(u, (-3, Fraction(1, 2), 7)) == (0, Fraction(1), 1)  # inverse of u
units10 = [a for a in range(10) if gcd(a, 10) == 1]
assert units10 == [1, 3, 7, 9]
w, k = (0, Fraction(-1), 3), 1
p = w
while p != (0, Fraction(1), 1):
    p, k = mixed(p, w), k + 1
assert k == 4
assert [pow(3, j, 10) for j in range(1, 5)] == [3, 9, 7, 1]
done("grp.products.eg-mixed-operations")

# --- grp.products.false-order-is-product-of-orders ------------------------------------
assert order(V, (1, 1)) == 2 and order(C2, 1) * order(C2, 1) == 4
done("grp.products.false-order-is-product-of-orders")

# --- grp.products.false-product-of-cyclic-is-cyclic ------------------------------------
assert max(order(V, x) for x in V[0]) == 2
done("grp.products.false-product-of-cyclic-is-cyclic")

# --- grp.products.false-subgroups-are-products -----------------------------------------
diag = {(0, 0), (1, 1)}
assert frozenset(diag) in subgroups(V)
rectangles = {frozenset(cartesian(A, B)) for A in subgroups(C2) for B in subgroups(C2)}
assert frozenset(diag) not in rectangles
done("grp.products.false-subgroups-are-products")

# --- grp.products.false-factor-unique-as-subgroup --------------------------------------
L1, L2 = [(0, 0), (0, 1)], [(0, 0), (1, 1)]
for L in (L1, L2):
    P = direct(C2, (L, V[1]))
    f = {(g, l): V[1]((g, 0), l) for g, l in P[0]}
    assert len(set(f.values())) == 4 and is_hom(P, V, f)
assert L1 != L2


def factor_partners(G, H):
    """Subgroups L of G x H with (g, l) -> (g, e) l an isomorphism G x L -> G x H."""
    P = direct(G, H)
    eH = identity(H)
    out = []
    for L in subgroups(P, max_gens=2):
        Q = direct(G, (sorted(L), P[1]))
        f = {(g, l): P[1]((g, eH), l) for g, l in Q[0]}
        if len(Q[0]) == len(P[0]) and len(set(f.values())) == len(P[0]) and is_hom(Q, P, f):
            out.append(L)
    return out


# the partners are the graphs of homomorphisms H -> Z(G): 2 for (C2, C2), 1 for (S3, C2), 2 for (C2, S3)
assert len(factor_partners(C2, C2)) == 2
assert len(factor_partners(S3, C2)) == 1
assert len(factor_partners(C2, S3)) == 2
done("grp.products.false-factor-unique-as-subgroup")

# --- grp.products.false-product-of-fields-is-a-field -----------------------------------
fmul = lambda a, b: ((a[0] * b[0]) % 2, (a[1] * b[1]) % 2)
assert fmul((1, 0), (0, 1)) == (0, 0)
assert all(fmul((1, 0), y) != (1, 1) for y in cartesian(range(2), range(2)))
done("grp.products.false-product-of-fields-is-a-field")

# --- grp.products.eg-abelian-groups-of-order-8 -----------------------------------------
assert order_counts(C8) == {1: 1, 2: 1, 4: 2, 8: 4}
assert order_counts(direct(C4, C2)) == {1: 1, 2: 3, 4: 4}
assert order_counts(direct(C2, C2, C2)) == {1: 1, 2: 7}
done("grp.products.eg-abelian-groups-of-order-8")

# --- grp.products.eg-s3-times-c2-is-d6 --------------------------------------------------
# D_6 on the hexagon's vertices 0..5. Long diagonal i joins vertices i and i+3 (i = 0, 1, 2);
# triangle t is the set of vertices of parity t.
X = direct(S3, C2)
f = {}
for g in D6[0]:
    on_diagonals = tuple(g[i] % 3 for i in range(3))
    swaps_triangles = g[0] % 2
    f[g] = (on_diagonals, swaps_triangles)
# every symmetry is i -> +-i + c (mod 6); it keeps diagonals and keeps or swaps the parity classes by c
assert sorted(D6[0]) == sorted(tuple((sgn * i + c) % 6 for i in range(6)) for sgn in (1, -1) for c in range(6))
for g in D6[0]:
    c = g[0]
    assert all((g[i + 3] - g[i]) % 6 == 3 for i in range(3))
    assert all((g[i] - i - c) % 2 == 0 for i in range(6))  # parity moves by c
assert all(len(set(d)) == 3 for d, _ in f.values())
assert is_hom(D6, X, f)
assert len(set(f.values())) == 12
r6 = tuple((i + 1) % 6 for i in range(6))
half_turn = compose(r6, compose(r6, r6))
assert f[half_turn] == ((0, 1, 2), 1)  # the half turn fixes every diagonal and swaps the triangles
assert centre(X) == [((0, 1, 2), 0), ((0, 1, 2), 1)]
assert sorted(len(c) for c in classes(X)) == [1, 1, 2, 2, 3, 3]
assert sorted(len(c) for c in classes(D6)) == [1, 1, 2, 2, 3, 3]
done("grp.products.eg-s3-times-c2-is-d6")

# --- grp.products.eg-s3-indecomposable --------------------------------------------------
assert not is_abelian(S3) and is_abelian(direct(C2, C3))
assert splits_as_product(S3) == []
P = lambda cyc, n=3: perm_from_cycles(cyc, n)
assert compose(P([[1, 2]]), P([[1, 3]])) == P([[1, 3, 2]])
assert compose(P([[1, 3]]), P([[1, 2]])) == P([[1, 2, 3]])
done("grp.products.eg-s3-indecomposable")

# --- grp.products.eg-classes-of-s3-squared ----------------------------------------------
SS = direct(S3, S3)
sizes = sorted(len(c) for c in classes(SS))
assert len(sizes) == 9
assert sizes == sorted(a * b for a in (1, 2, 3) for b in (1, 2, 3)) == [1, 2, 2, 3, 3, 4, 6, 6, 9]
assert sum(sizes) == 36
assert all(frozenset(cartesian(A, B)) in classes(SS) for A in classes(S3) for B in classes(S3))
done("grp.products.eg-classes-of-s3-squared")

# --- grp.products.centre-of-product (instances only; the theorem is general) ------------
for G, H in [(S3, C2), (D4, C2), (S3, S3), (Q8, C3)]:
    P = direct(G, H)
    assert centre(P) == sorted(cartesian(centre(G), centre(H)))
print("instances", "grp.products.centre-of-product")

# --- x.grp.products.direct-product.01 ---------------------------------------------------
Z12_18 = direct(cyclic(12), cyclic(18))
assert order(Z12_18, (8, 3)) == 6
assert order(Z12_18, (3, 4)) == 36
assert order(Z12_18, (6, 9)) == 2
assert max(order(Z12_18, x) for x in Z12_18[0]) == 36 == lcm(12, 18)
S3C4 = direct(S3, C4)
c3 = perm_from_cycles([[1, 2, 3]], 3)
t12 = perm_from_cycles([[1, 2]], 3)
assert order(S3C4, (c3, 1)) == 12
assert order(S3C4, (t12, 2)) == 2
assert max(order(S3C4, x) for x in S3C4[0]) == 12
S4S3 = direct(S4, S3)
c4 = perm_from_cycles([[1, 2, 3, 4]], 4)
dbl = perm_from_cycles([[1, 2], [3, 4]], 4)
assert order(S4S3, (c4, c3)) == 12
assert order(S4S3, (dbl, t12)) == 2
assert sorted({order(S4, x) for x in S4[0]}) == [1, 2, 3, 4]
assert sorted({order(S3, x) for x in S3[0]}) == [1, 2, 3]
assert max(order(S4S3, x) for x in S4S3[0]) == 12
done("x.grp.products.direct-product.01")

# --- x.grp.products.direct-product.03 ---------------------------------------------------
assert order_counts(direct(C4, C4)) == {1: 1, 2: 3, 4: 12}
assert order_counts(direct(C4, C2, C2)) == {1: 1, 2: 7, 4: 8}
assert order_counts(direct(C6, C6)) == {1: 1, 2: 3, 3: 8, 6: 24}
done("x.grp.products.direct-product.03")

# --- x.grp.products.direct-product.04 ---------------------------------------------------
assert max(order(V, x) for x in V[0]) == 2  # (a): C2 x C2 is not cyclic
assert order(W, (1, 1)) == 6 and order(C2, 1) == 2 and order(C3, 1) == 3  # (b)
for a in range(1, 13):  # (d): lcm(i, j) = 4 with i, j dividing 4 forces 4 in {i, j}
    for b in range(1, 13):
        if lcm(a, b) == 4:
            assert 4 in (a, b)
# (c) and (d) are general claims; the loop above is an instance check, so the unit is not marked script
print("witnesses (a), (b); instances (d)", "x.grp.products.direct-product.04")

# --- x.grp.products.direct-product.06 ---------------------------------------------------
D4C2 = direct(D4, C2)
assert len(D4C2[0]) == 16
Z = centre(D4C2)
assert len(Z) == 4 and all(D4C2[1](z, z) == identity(D4C2) for z in Z)
assert sorted(len(c) for c in classes(D4)) == [1, 1, 2, 2, 2]
r4, s4 = tuple((i + 1) % 4 for i in range(4)), tuple((-i) % 4 for i in range(4))
e4 = tuple(range(4))
rp = [e4, r4, compose(r4, r4), compose(r4, compose(r4, r4))]  # r^0, ..., r^3
assert compose(compose(s4, r4), s4) == rp[3]  # s r s^-1 = r^-1
named = [{rp[0]}, {rp[2]}, {rp[1], rp[3]}, {s4, compose(rp[2], s4)}, {compose(rp[1], s4), compose(rp[3], s4)}]
assert sorted(map(sorted, named)) == sorted(map(sorted, classes(D4)))
assert set(centre(D4)) == {rp[0], rp[2]}
assert sorted(len(c) for c in classes(D4C2)) == [1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
done("x.grp.products.direct-product.06")

# --- x.grp.products.direct-product.07 (the finite part) ----------------------------------
homs = []
for img in W[0]:
    f = {k: (0, 0) for k in range(6)}
    y = (0, 0)
    for k in range(6):
        f[k] = y
        y = add(y, img)
    if is_hom(C6, W, f):
        homs.append(img)
assert len(homs) == 6
bijective = [img for img in homs if order(W, img) == 6]  # image of size 6: injective and onto
assert sorted(bijective) == [(1, 1), (1, 2)]
done("x.grp.products.direct-product.07")

# --- x.grp.products.direct-product.08 ---------------------------------------------------
verdicts = {name: bool(splits_as_product(G)) for name, G in
            [("D4", D4), ("Q8", Q8), ("S3", S3), ("A4", A4), ("D6", D6), ("C12", cyclic(12))]}
assert verdicts == {"D4": False, "Q8": False, "S3": False, "A4": False, "D6": True, "C12": True}
assert centre(A4) == [tuple(range(4))]
c123, d1234 = perm_from_cycles([[1, 2, 3]], 4), perm_from_cycles([[1, 2], [3, 4]], 4)
assert compose(c123, d1234) == perm_from_cycles([[1, 3, 4]], 4)
assert compose(d1234, c123) == perm_from_cycles([[2, 4, 3]], 4)
inv = lambda q: tuple(sorted(range(len(q)), key=lambda i: q[i]))
assert compose(compose(c123, d1234), inv(c123)) == perm_from_cycles([[2, 3], [1, 4]], 4)
for a, b, c in [(1, 2, 3), (1, 2, 4), (2, 3, 4), (1, 3, 4)]:  # (a b)(c d) conjugates (a b c) to (b a d)
    d = ({1, 2, 3, 4} - {a, b, c}).pop()
    t = perm_from_cycles([[a, b], [c, d]], 4)
    assert compose(compose(t, perm_from_cycles([[a, b, c]], 4)), inv(t)) == perm_from_cycles([[b, a, d]], 4)
D4g = D4
r_, s_ = tuple((i + 1) % 4 for i in range(4)), tuple((-i) % 4 for i in range(4))
assert compose(r_, s_) == compose(s_, inv(r_)) != compose(s_, r_)
i_, j_ = (1, "i"), (1, "j")
assert Q8[1](i_, j_) == (1, "k") and Q8[1](j_, i_) == (-1, "k")
assert order(direct(C3, C4), (1, 1)) == 12
done("x.grp.products.direct-product.08")

# --- x.grp.products.direct-product.13 ---------------------------------------------------
assert is_normal(V, diag) and frozenset(diag) not in rectangles
done("x.grp.products.direct-product.13")

# --- instances of general claims (these do not earn the mark script) --------------------
# Exercise 14: involutions multiply as (a + 1)(b + 1) - 1; x^d = e counts multiply.
def solutions(G, d):
    elts, mul = G
    e = identity(G)
    out = 0
    for x in elts:
        y = e
        for _ in range(d):
            y = mul(x, y)
        out += y == e
    return out


for G, H in [(S3, S3), (D4, C2), (Q8, S3), (C4, C6)]:
    a = order_counts(G).get(2, 0)
    b = order_counts(H).get(2, 0)
    assert order_counts(direct(G, H)).get(2, 0) == (a + 1) * (b + 1) - 1
    for d in range(1, 13):
        assert solutions(direct(G, H), d) == solutions(G, d) * solutions(H, d)
assert order_counts(direct(S3, S3))[2] == 15
for p in (2, 3, 5, 7):
    assert order_counts(direct(cyclic(p), cyclic(p))) == {1: 1, p: p * p - 1}
# Exercise 9: the diagonal of G x G is normal iff G is abelian.
for G in (C4, V, S3, D4, Q8):
    P = direct(G, G)
    D = {(g, g) for g in G[0]}
    assert is_normal(P, D) == is_abelian(G)
# Exercise 17: the largest order in C_m x C_n is lcm(m, n).
for m in range(1, 9):
    for n in range(1, 9):
        P = direct(cyclic(m), cyclic(n))
        assert max(order(P, x) for x in P[0]) == lcm(m, n)
print("instances", "x.grp.products.direct-product.09, .14, .17")
