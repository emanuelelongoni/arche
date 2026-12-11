"""Checks of the concrete claims in 05-poincare.md.

Run from the cluster directory: python3 checks/poincare.py
Plain Python. Permutations are tuples p with p[i] the image of i, on points numbered
from 0 here and from 1 in the lesson; they compose right to left, as in the lesson:
mul(p, q) applies q first. Indices in Z and Z x Z are computed in a finite quotient
Z/N (or Z/M x Z/N) by a subgroup contained in every subgroup concerned; by the
correspondence of subgroups containing that subgroup, indices there equal indices upstairs.
"""
from itertools import product
from math import gcd, lcm, factorial


def done(unit):
    print("ok", unit)


# --- permutations ----------------------------------------------------------------
def mul(*ps):
    """The product p1 p2 ... pk, applying pk first."""
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[i] for i in out)
    return out


def P(text, n):
    """Parse a product of cycles written 1-based, e.g. '(1 2)(3 4)', into a permutation of n points.
    Cycles are disjoint in every use here; the parse multiplies them right to left anyway."""
    result = tuple(range(n))
    text = text.strip()
    if text in ("", "e"):
        return result
    for chunk in reversed(text.replace(")", ")|").split("|")):
        chunk = chunk.strip()
        if not chunk:
            continue
        pts = [int(x) - 1 for x in chunk.strip("()").split()]
        c = list(range(n))
        for i, x in enumerate(pts):
            c[x] = pts[(i + 1) % len(pts)]
        result = mul(tuple(c), result)
    return result


def closure(gens, op, e):
    S = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = op(g, x)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return frozenset(S)


def subgroups(G, op, e):
    subs = {closure([g], op, e) for g in G}
    changed = True
    while changed:
        changed = False
        current = list(subs)
        for A in current:
            for B in current:
                C = closure(list(A | B), op, e)
                if C not in subs:
                    subs.add(C)
                    changed = True
    return subs


def prodset(A, B, op):
    return frozenset(op(a, b) for a in A for b in B)


def left_cosets(G, H, op):
    return {frozenset(op(g, h) for h in H) for g in G}


def index(G, H, op):
    n = len(left_cosets(G, H, op))
    assert n * len(H) == len(G)
    return n


def perm_group(gens_text, n):
    gens = [P(t, n) for t in gens_text]
    return closure(gens, mul, tuple(range(n)))


def parity(p):
    seen, sign = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        if length % 2 == 0:
            sign = -sign
    return sign


# standard groups used below
S3 = perm_group(["(1 2)", "(1 2 3)"], 3)
S4 = perm_group(["(1 2)", "(1 2 3 4)"], 4)
A4 = frozenset(p for p in S4 if parity(p) == 1)
D4 = perm_group(["(1 2 3 4)", "(2 4)"], 4)
D6 = perm_group(["(1 2 3 4 5 6)", "(2 6)(3 5)"], 6)
V4 = frozenset(P(t, 4) for t in ["e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"])
Q8 = perm_group(["(1 2 3 4)(5 6 7 8)", "(1 5 3 7)(2 8 4 6)"], 8)
C2cubed = perm_group(["(1 2)", "(3 4)", "(5 6)"], 6)
assert len(S3) == 6 and len(S4) == 24 and len(A4) == 12 and len(D4) == 8 and len(D6) == 12
assert closure(list(V4), mul, P("e", 4)) == V4
assert len(Q8) == 8 and len(C2cubed) == 8
assert len([g for g in Q8 if mul(g, g) == P("e", 8) and g != P("e", 8)]) == 1  # one involution
assert any(mul(a, b) != mul(b, a) for a in Q8 for b in Q8)                         # not abelian
E3, E4 = P("e", 3), P("e", 4)

# --- grp.cosets.pair-4z-6z-and-3z-4z -------------------------------------------------
case1 = [(r % 4, r % 6) for r in range(12)]
assert case1 == [(0, 0), (1, 1), (2, 2), (3, 3), (0, 4), (1, 5), (2, 0), (3, 1), (0, 2), (1, 3), (2, 4), (3, 5)]
assert len(set(case1)) == 12
assert set(case1) == {(a, b) for a in range(4) for b in range(6) if (a - b) % 2 == 0}
assert (0, 1) not in case1
assert all(x % 12 == 0 for x in range(-300, 301) if x % 4 == 0 and x % 6 == 0)
case2 = [(r % 3, r % 4) for r in range(12)]
assert case2 == [(0, 0), (1, 1), (2, 2), (0, 3), (1, 0), (2, 1), (0, 2), (1, 3), (2, 0), (0, 1), (1, 2), (2, 3)]
assert set(case2) == set(product(range(3), range(4)))
assert gcd(4, 6) == 2 and gcd(3, 4) == 1
done("grp.cosets.pair-4z-6z-and-3z-4z")


# --- integers: subgroups mZ inside Z/N --------------------------------------------------
def zsub(m, N):
    """The image of mZ in Z/N (m divides N)."""
    return frozenset(x for x in range(N) if x % m == 0)


def zadd(a, b, N):
    return lambda x, y: (x + y) % N


# --- grp.cosets.eg-lcm-and-gcd-in-z ----------------------------------------------------
for m in range(1, 31):
    for n in range(1, 31):
        N = m * n
        G = frozenset(range(N))
        op = lambda x, y, N=N: (x + y) % N
        H, K = zsub(m, N), zsub(n, N)
        I = H & K
        assert I == zsub(lcm(m, n), N)
        assert index(G, I, op) == lcm(m, n) <= m * n
        assert (lcm(m, n) == m * n) == (gcd(m, n) == 1)
        S = prodset(H, K, op)
        assert S == zsub(gcd(m, n), N)
        assert (S == G) == (gcd(m, n) == 1)
        assert m * n == lcm(m, n) * gcd(m, n)
assert 4 * 6 == 24 == 12 * 2
done("grp.cosets.eg-lcm-and-gcd-in-z (m, n <= 30)")

# --- grp.cosets.eg-s4-dihedral-meets-others ----------------------------------------------
D_list = ["e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)", "(1 3)", "(2 4)", "(1 2)(3 4)", "(1 4)(2 3)"]
D = perm_group(["(1 2 3 4)", "(1 3)"], 4)
assert D == frozenset(P(t, 4) for t in D_list)
assert index(S4, D, mul) == 3
assert D & A4 == V4 and index(S4, V4, mul) == 6 == 3 * 2
T = frozenset(p for p in S4 if p[3] == 3)
assert len(T) == 6 and index(S4, T, mul) == 4
assert D & T == frozenset([E4, P("(1 3)", 4)]) and index(S4, D & T, mul) == 12 == 3 * 4
assert prodset(D, A4, mul) == S4 and prodset(D, T, mul) == S4
done("grp.cosets.eg-s4-dihedral-meets-others")

# --- grp.cosets.eg-simultaneous-congruences ------------------------------------------------
rng = range(-500, 501)
assert {x for x in rng if x % 4 == 1 and x % 6 == 3} == {x for x in rng if x % 12 == 9}
assert 9 == 1 + 8 == 3 + 6
assert not [x for x in rng if x % 4 == 1 and x % 6 == 2]
done("grp.cosets.eg-simultaneous-congruences")

# --- grp.cosets.false-index-of-intersection-is-product --------------------------------------
G = frozenset(range(24))
op24 = lambda x, y: (x + y) % 24
assert index(G, zsub(2, 24), op24) == 2 and index(G, zsub(2, 24) & zsub(2, 24), op24) == 2 < 4
assert index(G, zsub(4, 24) & zsub(6, 24), op24) == 12 < 24
assert prodset(zsub(2, 24), zsub(2, 24), op24) != G
done("grp.cosets.false-index-of-intersection-is-product")

# --- S_3 witnesses: grp.cosets.false-index-of-intersection-is-lcm, -divides-product, Exercise 7 ---
H3, K3 = frozenset([E3, P("(1 2)", 3)]), frozenset([E3, P("(1 3)", 3)])
assert H3 & K3 == frozenset([E3]) and index(S3, H3 & K3, mul) == 6
assert index(S3, H3, mul) == 3 == index(S3, K3, mul) and lcm(3, 3) == 3
HK3 = prodset(H3, K3, mul)
assert HK3 == frozenset([E3, P("(1 2)", 3), P("(1 3)", 3), mul(P("(1 2)", 3), P("(1 3)", 3))])
assert len(HK3) == 4 and 6 % 4 != 0
assert len({frozenset(mul(x, k) for k in K3) for x in HK3}) == 2 and 3 % 2 != 0
assert 9 % 6 != 0
a, b = P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)
Ha, Kb = frozenset([E4, a]), frozenset([E4, b])
assert prodset(Ha, Kb, mul) == V4 and index(V4, Ha & Kb, mul) == 4 != lcm(2, 2)
assert index(V4, prodset(Ha, Kb, mul), mul) == 1 != gcd(2, 2)
done("grp.cosets.false-index-of-intersection-is-lcm")
done("grp.cosets.false-index-of-intersection-divides-product")

# --- grp.cosets.false-infinite-intersection-finite-index (finite range only) -------------------
assert [x for x in range(-1000, 1001) if all(x % n == 0 for n in range(1, 2002))] == [0]
assert all(x % (abs(x) + 1) != 0 for x in range(-1000, 1001) if x != 0)
done("grp.cosets.false-infinite-intersection-finite-index (on [-1000, 1000])")

# --- grp.cosets.false-converse-of-coprime-indices ---------------------------------------------
assert prodset(Ha, Kb, mul) == V4 and index(V4, Ha, mul) == 2 == index(V4, Kb, mul)
assert len(Ha) * len(Kb) == len(V4) and Ha & Kb == frozenset([E4])
done("grp.cosets.false-converse-of-coprime-indices")

# --- grp.cosets.false-pairwise-products-give-three-subgroup-divisibility -----------------------
def dmul(x, y):
    return (mul(x[0], y[0]), mul(x[1], y[1]))


S3xS3 = frozenset(product(S3, S3))
t12, t13 = P("(1 2)", 3), P("(1 3)", 3)
A = frozenset((s, t) for s in S3 for t in (E3, t12))
B = frozenset((s, s) for s in S3)
C = frozenset((s, t) for s in (E3, t13) for t in S3)
EE = (E3, E3)
assert len(S3xS3) == 36 and (len(A), len(B), len(C)) == (12, 6, 12)
for X in (A, B, C):
    assert closure(list(X), dmul, EE) == X
assert [index(S3xS3, X, dmul) for X in (A, B, C)] == [3, 6, 3]
assert A & B == frozenset([EE, (t12, t12)])
assert B & C == frozenset([EE, (t13, t13)])
assert A & C == frozenset(product((E3, t13), (E3, t12))) and len(A & C) == 4
assert prodset(A, B, dmul) == S3xS3 and prodset(B, C, dmul) == S3xS3 and prodset(C, A, dmul) == S3xS3
assert prodset(B, A, dmul) == S3xS3 and prodset(C, B, dmul) == S3xS3 and prodset(A, C, dmul) == S3xS3
assert (12 * 6 // 2, 6 * 12 // 2, 12 * 12 // 4) == (36, 36, 36)
assert A & B & C == frozenset([EE]) and 54 % 36 != 0 and 3 * 6 * 3 == 54
ABC = prodset(A & B, C, dmul)
assert len(ABC) == 24 and 36 % 24 != 0
done("grp.cosets.false-pairwise-products-give-three-subgroup-divisibility")

# --- small groups: tests of the theorems (instances only) ---------------------------------------
SMALL = {"S3": (S3, E3), "D4": (D4, E4), "Q8": (Q8, P("e", 8)), "C2^3": (C2cubed, P("e", 6)),
         "A4": (A4, E4), "D6": (D6, P("e", 6)), "S4": (S4, E4)}
SUBS = {name: subgroups(G, mul, e) for name, (G, e) in SMALL.items()}
assert len(SUBS["S3"]) == 6 and len(SUBS["S4"]) == 30 and len(SUBS["Q8"]) == 6 and len(SUBS["D4"]) == 10

for name, (G, e) in SMALL.items():
    subs = list(SUBS[name])
    subset = set(subs)
    o = len(G)
    idx = {H: o // len(H) for H in subs}
    prods = {}
    for H in subs:
        for K in subs:
            prods[(H, K)] = prodset(H, K, mul)
    for H in subs:
        for K in subs:
            I = H & K
            HK = prods[(H, K)]
            # index-of-intersection: [H : H n K] = number of cosets of K inside HK, <= [G:K]
            cosK_in_HK = {frozenset(mul(x, k) for k in K) for x in HK}
            assert len(H) // len(I) == len(cosK_in_HK) <= idx[K]
            assert (len(H) // len(I) == idx[K]) == (HK == G)
            # poincare, equality, lcm, divisibility, coprime
            assert idx[I] <= idx[H] * idx[K]
            assert idx[I] % lcm(idx[H], idx[K]) == 0
            assert (idx[I] == idx[H] * idx[K]) == (HK == G) == (prods[(K, H)] == G)
            if HK in subset:
                assert idx[H] * idx[K] == idx[I] * idx[HK]
            if gcd(idx[H], idx[K]) == 1:
                assert idx[I] == idx[H] * idx[K] and HK == G
            # intersection-lower-bound, the finite form of Poincare (Exercise 4(b))
            assert len(H) * len(K) <= o * len(I)
    # intersection-of-cosets, Part 3, for every pair of subgroups, every x and five choices of y
    for H in subs:
        for K in subs:
            I = H & K
            for x in G:
                for y in (e, *sorted(G)[:4]):
                    meet = frozenset(mul(x, h) for h in H) & frozenset(mul(y, k) for k in K)
                    xinv = next(z for z in G if mul(z, x) == e)
                    assert bool(meet) == (mul(xinv, y) in prods[(H, K)])
                    if meet:
                        c = next(iter(meet))
                        assert meet == frozenset(mul(c, i) for i in I)
    # three subgroups: bound, the criterion of Exercise 11, the identity of Exercise 12, the tuple map
    for A_ in subs:
        for B_ in subs:
            D_ = A_ & B_
            for C_ in subs:
                I = D_ & C_
                lhs, rhs = idx[I], idx[A_] * idx[B_] * idx[C_]
                assert lhs <= rhs
                DC = prodset(D_, C_, mul)
                assert (lhs == rhs) == (prods[(A_, B_)] == G and DC == G)
                image = {(frozenset(mul(g, a) for a in A_), frozenset(mul(g, b) for b in B_),
                          frozenset(mul(g, c) for c in C_)) for g in G}
                assert len(image) == lhs
                assert (lhs == rhs) == (len(image) == rhs)
                if prods[(A_, B_)] in subset and DC in subset:
                    assert rhs == lhs * idx[prods[(A_, B_)]] * idx[DC]
                if prods[(A_, B_)] in subset and prods[(B_, C_)] in subset and prods[(A_, C_)] in subset:
                    assert rhs % lhs == 0  # no witness of the false statement in these groups
    print("ok instances of the Statements and of Exercises 11 and 12 in", name)

# --- x.grp.cosets.poincare.01 ---------------------------------------------------------------
assert lcm(6, 10) == 30 and 30 < 60 and gcd(6, 10) == 2
assert lcm(6, 35) == 210 == 6 * 35 and gcd(6, 35) == 1
assert (30 // 10, 30 // 6) == (3, 5) and gcd(3, 5) == 1 and 30 // 15 == 2
n15 = 15
r = tuple((i + 1) % n15 for i in range(n15))
s = tuple((-i) % n15 for i in range(n15))
D15 = closure([r, s], mul, tuple(range(n15)))
assert len(D15) == 30
r3, r5 = mul(r, r, r), mul(r, r, r, r, r)
Hd, Kd = closure([r3, s], mul, tuple(range(n15))), closure([r5, s], mul, tuple(range(n15)))
assert len(Hd) == 10 and len(Kd) == 6 and Hd & Kd == frozenset([tuple(range(n15)), s])
assert prodset(Hd, Kd, mul) == D15
done("x.grp.cosets.poincare.01")

# --- x.grp.cosets.poincare.02 ---------------------------------------------------------------
R = perm_group(["(1 2 3 4)"], 4)
Dp = perm_group(["(1 2 4 3)", "(1 4)"], 4)
assert R == frozenset(P(t, 4) for t in ["e", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)"])
assert Dp == frozenset(P(t, 4) for t in ["e", "(1 2 4 3)", "(1 4)(2 3)", "(1 3 4 2)", "(1 4)", "(2 3)",
                                         "(1 2)(3 4)", "(1 3)(2 4)"])
rows = [
    (A4, T, (2, 4), frozenset(P(t, 4) for t in ["e", "(1 2 3)", "(1 3 2)"]), 8, 8, True),
    (R, T, (6, 4), frozenset([E4]), 24, 24, True),
    (D, Dp, (3, 3), V4, 6, 9, False),
    (R, A4, (6, 2), frozenset([E4, P("(1 3)(2 4)", 4)]), 12, 12, True),
]
for X, Y, ind, inter, i_inter, prod_ind, whole in rows:
    assert (index(S4, X, mul), index(S4, Y, mul)) == ind
    assert X & Y == inter and index(S4, inter, mul) == i_inter and ind[0] * ind[1] == prod_ind
    assert (prodset(X, Y, mul) == S4) == whole
assert len(prodset(D, Dp, mul)) == 16 == 8 * 8 // 4 and 9 % 6 != 0 and gcd(6, 2) == 2
done("x.grp.cosets.poincare.02")

# --- x.grp.cosets.poincare.03 (in Z^2 / 2Z^2, which every subgroup here contains) ----------------
Z2 = frozenset(product(range(2), range(2)))
add2 = lambda u, v: ((u[0] + v[0]) % 2, (u[1] + v[1]) % 2)
Hz = frozenset(v for v in Z2 if v[0] % 2 == 0)
Kz = frozenset(v for v in Z2 if v[1] % 2 == 0)
Lz = frozenset(v for v in Z2 if (v[0] + v[1]) % 2 == 0)
Ez = frozenset([(0, 0)])  # the image of E = 2Z x 2Z
assert [index(Z2, X, add2) for X in (Hz, Kz, Lz)] == [2, 2, 2]
assert Hz & Kz == Ez and Hz & Lz == Ez and Kz & Lz == Ez and index(Z2, Ez, add2) == 4
assert Hz & Kz & Lz == Ez and 4 < 8
assert prodset(Ez, Lz, add2) == Lz and (1, 0) not in Lz
for X, Y in ((Hz, Kz), (Hz, Lz), (Kz, Lz)):
    assert prodset(X, Y, add2) == Z2
assert (1 + 0, 1 - 1) == (1, 0) and (1 + 1) % 2 == 0 and 0 % 2 == 0  # (1, 0) = (1, 1) + (0, -1), with (1, 1) in L and (0, -1) in H
# the three expressions x, y, x + y take odd values at (1, 0), (0, 1), (1, 0) respectively
assert 1 % 2 == 1 and (0, 1)[1] % 2 == 1 and (1 + 0) % 2 == 1
assert (1, 0) not in Hz and (0, 1) not in Kz and (1, 0) not in Lz
# the same subgroups upstairs, tested on a box of Z^2
box = list(product(range(-6, 7), repeat=2))
inH = lambda v: v[0] % 2 == 0
inK = lambda v: v[1] % 2 == 0
inL = lambda v: (v[0] + v[1]) % 2 == 0
assert all((inH(v) and inK(v)) == (inH(v) and inL(v)) == (inK(v) and inL(v)) == (v[0] % 2 == 0 and v[1] % 2 == 0)
           for v in box)
done("x.grp.cosets.poincare.03")

# --- x.grp.cosets.poincare.04 ---------------------------------------------------------------
assert lcm(4, 6) == 12 and 2 * 12 == 24
Z46 = frozenset(product(range(4), range(6)))  # Z^2 / (4Z x 6Z)
add46 = lambda u, v: ((u[0] + v[0]) % 4, (u[1] + v[1]) % 6)
H46 = frozenset(v for v in Z46 if v[0] == 0)  # image of 4Z x Z
K46 = frozenset(v for v in Z46 if v[1] == 0)  # image of Z x 6Z
assert index(Z46, H46, add46) == 4 and index(Z46, K46, add46) == 6 and index(Z46, H46 & K46, add46) == 24
done("x.grp.cosets.poincare.04 (the values in (d); (a) and (b) are tested on the small groups above)")

# --- x.grp.cosets.poincare.05 ---------------------------------------------------------------
Z33 = frozenset(product(range(3), range(3)))
add33 = lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)
H33 = frozenset(v for v in Z33 if v[1] == 0)
K33 = frozenset(v for v in Z33 if v[0] == 0)
assert index(Z33, H33, add33) == 3 == index(Z33, K33, add33) and index(Z33, H33 & K33, add33) == 9
assert index(V4, Ha, mul) == 2 == index(V4, Kb, mul) and index(V4, Ha & Kb, mul) == 4
assert index(S3, H3, mul) == 3 == index(S3, K3, mul) and index(S3, H3 & K3, mul) == 6
for name, (G, e) in SMALL.items():
    subs = SUBS[name]
    o = len(G)
    for H in subs:
        for K in subs:
            t = (o // len(H), o // len(K), o // len(H & K))
            assert t not in {(2, 3, 3), (3, 2, 3), (2, 4, 6), (4, 2, 6)}
            assert not (t == (3, 3, 3) and H != K)
done("x.grp.cosets.poincare.05 (witnesses; the impossible lines also tested on the small groups)")

# --- x.grp.cosets.poincare.07 ---------------------------------------------------------------
assert index(S3, H3 & K3, mul) == 6 and 9 % 6 != 0 and len(HK3) == 4 and HK3 not in SUBS["S3"]
done("x.grp.cosets.poincare.07")

# --- x.grp.cosets.poincare.09 ---------------------------------------------------------------
rng = range(-1000, 1001)
assert gcd(9, 12) == 3 and lcm(9, 12) == 36
assert [x % 9 for x in (5, 17, 29)] == [5, 8, 2]
assert {x for x in rng if x % 9 == 2 and x % 12 == 5} == {x for x in rng if x % 36 == 29}
assert not [x for x in rng if x % 9 == 1 and x % 12 == 5]
good_b = [b for b in range(12) if any(x % 9 == 2 and x % 12 == b for x in range(36))]
assert good_b == [2, 5, 8, 11]
hit = {(x % 9, x % 12) for x in range(36)}
assert len(hit) == 36 == 9 * 4 and 9 * 12 == 108 and 108 // 36 == 3 == gcd(9, 12)
done("x.grp.cosets.poincare.09")

# --- x.grp.cosets.poincare.13 ---------------------------------------------------------------
c = P("(1 4)(2 3)", 4)
Cc = frozenset([E4, c])
assert c == mul(a, b)
for X, Y in ((Ha, Kb), (Kb, Cc), (Ha, Cc)):
    assert prodset(X, Y, mul) == V4
assert Ha & Kb & Cc == frozenset([E4]) and index(V4, frozenset([E4]), mul) == 4 < 8
aC = frozenset(mul(a, x) for x in Cc)
assert aC == frozenset([a, b])
assert not (Ha & Kb & aC)
assert prodset(Ha & Kb, Cc, mul) == Cc != V4
assert prodset(Ha, Cc, mul) & prodset(Kb, Cc, mul) == V4
e8 = P("e", 8)
order4 = [H for H in SUBS["Q8"] if len(H) == 4]
assert len(order4) == 3
X1, X2, X3 = order4
for X, Y in ((X1, X2), (X2, X3), (X1, X3)):
    assert len(prodset(X, Y, mul)) == 8 == 4 * 4 // 2
center = X1 & X2 & X3
assert len(center) == 2 and index(Q8, center, mul) == 4 < 8
for p_ in range(1, 31):
    for q_ in range(1, 31):
        for r_ in range(1, 31):
            assert gcd(lcm(p_, q_), r_) == lcm(gcd(p_, r_), gcd(q_, r_))
            if gcd(p_, q_) == gcd(q_, r_) == gcd(p_, r_) == 1:
                assert gcd(p_ * q_, r_) == 1 and lcm(p_, q_) == p_ * q_
            pairwise = gcd(p_, q_) == gcd(q_, r_) == gcd(p_, r_) == 1
            # 13(c): the condition (A + B = Z and (A cap B) + C = Z) holds iff a, b, c are pairwise coprime
            assert (gcd(p_, q_) == 1 and gcd(lcm(p_, q_), r_) == 1) == pairwise
            # and it is equivalent to the equality [Z : A cap B cap C] = abc
            assert (lcm(lcm(p_, q_), r_) == p_ * q_ * r_) == pairwise
# 13, "what else": a group of order 1, 2 or 3 (cyclic, of prime order or trivial) has fewer than three proper subgroups
for n_ in (1, 2, 3):
    Zn = frozenset(range(n_))
    proper = [X for X in subgroups(Zn, lambda u, v, n_=n_: (u + v) % n_, 0) if X != Zn]
    assert len(proper) < 3
done("x.grp.cosets.poincare.13 (V_4, Q_8, and the identities for a, b, c <= 30)")

# --- x.grp.cosets.poincare.16 (instance: Z^2, n <= 4) -----------------------------------------
def count_index_n_in_z2(n):
    """Subgroups of index n in Z^2 contain nZ^2, so they correspond to subgroups of order n in (Z/n)^2."""
    Gn = frozenset(product(range(n), range(n)))
    addn = lambda u, v, n=n: ((u[0] + v[0]) % n, (u[1] + v[1]) % n)
    return len([H for H in subgroups(Gn, addn, (0, 0)) if len(H) == n])


counts = [count_index_n_in_z2(n) for n in (1, 2, 3, 4)]
assert counts == [1, 3, 4, 7]
assert all(c_ <= factorial(n) ** 2 for c_, n in zip(counts, (1, 2, 3, 4)))
print("ok instance of x.grp.cosets.poincare.16 in Z x Z (does not earn the mark script)")
