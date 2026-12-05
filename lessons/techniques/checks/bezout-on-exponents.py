"""Checks of the concrete claims in lessons/techniques/bezout-on-exponents.md.

Run from the repository root:
    python3 lessons/techniques/checks/bezout-on-exponents.py

Conventions. A permutation of 1..n is stored as a tuple p on 0..n-1 with p[i] the image
of i, and pmul(p, q) is "p after q": the lesson's product pq, composed right to left.
A finite group is a triple (elements, mul, identity). Claims are tested by direct
computation in concrete groups, not by the arguments of the lesson.
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# --- arithmetic -------------------------------------------------------------------------
def egcd(a, b):
    """Return (g, u, v) with u a + v b = g = gcd(a, b)."""
    if b == 0:
        return (abs(a), 1 if a >= 0 else -1, 0)
    g, u, v = egcd(b, a % b)
    return (g, v, u - (a // b) * v)


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


# --- permutations -----------------------------------------------------------------------
def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def gpow(x, k, mul, e, inv):
    if k < 0:
        x, k = inv(x), -k
    r = e
    for _ in range(k):
        r = mul(r, x)
    return r


def closure(gens, mul, e):
    seen, todo = {e}, [e]
    while todo:
        g = todo.pop()
        for x in gens:
            h = mul(g, x)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def order(x, mul, e):
    k, y = 1, x
    while y != e:
        y = mul(y, x)
        k += 1
    return k


def sym(n):
    e = tuple(range(n))
    return (list(permutations(range(n))), pmul, e, pinv)


def permgroup(n, *gens):
    e = tuple(range(n))
    return (sorted(closure(gens, pmul, e)), pmul, e, pinv)


def ppow(x, k):
    return gpow(x, k, pmul, tuple(range(len(x))), pinv)


def porder(x):
    return order(x, pmul, tuple(range(len(x))))


def is_hom(G, f, mulH):
    els, mul = G[0], G[1]
    return all(f(mul(x, y)) == mulH(f(x), f(y)) for x in els for y in els)


S3 = sym(3)
A4 = permgroup(4, perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4)))
D4 = permgroup(4, perm(4, (1, 2, 3, 4)), perm(4, (1, 3)))
D5 = permgroup(5, perm(5, (1, 2, 3, 4, 5)), perm(5, (2, 5), (3, 4)))
assert len(A4[0]) == 12 and len(D4[0]) == 8 and len(D5[0]) == 10


# Q_8 as 2x2 complex matrices (entries 0, +-1, +-i are exact)
def mmul2(a, b):
    return ((a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]))


I2 = ((1 + 0j, 0j), (0j, 1 + 0j))
Q8els = sorted(closure([((1j, 0j), (0j, -1j)), ((0j, 1 + 0j), (-1 + 0j, 0j))], mmul2, I2), key=str)
assert len(Q8els) == 8
Q8 = (Q8els, mmul2, I2, None)


# affine maps x -> a x + b of Z/5, stored as (a, b); (a,b)(c,d) = (ac, ad + b)
def amul(g, h):
    return ((g[0] * h[0]) % 5, (g[0] * h[1] + g[1]) % 5)


def ainv(g):
    a_inv = pow(g[0], -1, 5)
    return (a_inv, (-a_inv * g[1]) % 5)


F20 = ([(a, b) for a in range(1, 5) for b in range(5)], amul, (1, 0), ainv)


# --- Problem 1 ----------------------------------------------------------------------------
assert 13 * 7 == 3 * 30 + 1
assert pow(3, 3, 31) == 27 and pow(3, 6, 31) == 16 and pow(3, 12, 31) == 8 and pow(3, 13, 31) == 24
assert [x for x in range(1, 31) if pow(x, 7, 31) == 3] == [24]
done("Problem 1")

# --- Problem 2 ----------------------------------------------------------------------------
sigma = perm(6, (1, 2, 3, 4, 5, 6))
x, y = ppow(sigma, 3), ppow(sigma, 4)
assert x == perm(6, (1, 4), (2, 5), (3, 6)) and y == perm(6, (1, 5, 3), (2, 6, 4))
assert pmul(x, y) == sigma and pmul(x, y) == pmul(y, x) and porder(x) == 2 and porder(y) == 3
pairs = []
for xx in permutations(range(6)):
    yy = pmul(pinv(xx), sigma)
    if pmul(yy, xx) == sigma and porder(xx) == 2 and porder(yy) == 3:
        pairs.append((xx, yy))
assert pairs == [(x, y)]
done("Problem 2")

# --- Problem 3 ----------------------------------------------------------------------------
assert ((9 % 4, 9 % 9) == (1, 0)) and ((28 % 4, 28 % 9) == (0, 1)) and 1 == 9 - 2 * 4 and -8 + 36 == 28
assert min(k for k in range(1, 100) if (k % 4, k % 9) == (0, 0)) == 36
done("Problem 3")

# --- worked instances ---------------------------------------------------------------------
# powers with the same powers: in Z/n, |k| = n / gcd(n, k), and k generates iff gcd = 1
for n in range(1, 41):
    for k in range(-n, 2 * n + 1):
        ordk = n // gcd(n, k % n) if k % n else 1
        assert min(t for t in range(1, n + 1) if (t * k) % n == 0) == ordk
        if gcd(k, n) == 1:
            g, a, b = egcd(k, n)
            assert (a * k) % n == 1 % n
            assert {(j * k) % n for j in range(n)} == set(range(n))
assert 5 * 5 == 2 * 12 + 1 and gcd(12, 8) == 4 == 12 - 8
assert (-8) % 12 == 4 and (2 * 4) % 12 == 8
assert 12 // gcd(12, 8) == 3 and 12 // gcd(12, 4) == 3
done("tech.bezout-on-exponents.eg-a-power-with-the-same-powers")

a = perm(13, (1, 2, 3, 4))
b = perm(13, (5, 6, 7, 8, 9, 10, 11, 12, 13))
ab = pmul(a, b)
assert pmul(a, b) == pmul(b, a) and ppow(ab, 9) == a and ppow(ab, -8) == b and porder(ab) == 36
for m in range(1, 9):
    for n in range(1, 9):
        els = list(product(range(m), range(n)))
        add = lambda p, q: ((p[0] + q[0]) % m, (p[1] + q[1]) % n)
        o = lambda p: order(p, add, (0, 0))
        for p in els:
            for q in els:
                if gcd(o(p), o(q)) == 1:
                    s = add(p, q)
                    assert o(s) == o(p) * o(q)
                    mult = [((t * s[0]) % m, (t * s[1]) % n) for t in range(o(s))]
                    assert p in mult and q in mult
done("tech.bezout-on-exponents.eg-factors-are-powers-of-the-product")

for m in range(1, 31):
    for n in range(1, 31):
        if gcd(m, n) != 1:
            continue
        _, u, v = egcd(m, n)
        assert u * m + v * n == 1
        assert ((v * n) % m, (v * n) % n) == (1 % m, 0) and ((u * m) % m, (u * m) % n) == (0, 1 % n)
        for xx in range(m * n):
            aa, bb = xx % m, xx % n
            assert (aa * v * n + bb * u * m) % (m * n) == xx
assert 3 * 5 - 2 * 7 == 1 and (-14) % 35 == 21 and (21 * 2 + 15 * 3) == 87 and 87 % 35 == 17
assert 17 % 5 == 2 and 17 % 7 == 3
done("tech.bezout-on-exponents.eg-inverting-the-remainder-map")

U21 = [k for k in range(1, 21) if gcd(k, 21) == 1]
assert len(U21) == 12
assert [k for k in U21 if pow(k, 4, 21) == 1] == [1, 8, 13, 20]
assert [k for k in U21 if pow(k, 3, 21) == 1] == [1, 4, 16]
assert pow(2, 4, 21) == 16 and (8 * 8) % 21 == 1 and pow(2, -3, 21) == 8 and (8 * 16) % 21 == 2
for N in range(1, 61):
    U = [k for k in range(1, N + 1) if gcd(k, N) == 1] if N > 1 else [0]
    mod = N if N > 1 else 1
    size = len(U)
    for m in range(1, size + 1):
        if size % m or gcd(m, size // m) != 1:
            continue
        n = size // m
        _, u, v = egcd(m, n)
        Am = {x for x in U if pow(x, m, mod) == 1 % mod}
        An = {x for x in U if pow(x, n, mod) == 1 % mod}
        assert Am & An == {1 % mod} and len(Am) * len(An) == size
        for xx in U:
            c1, c2 = pow(xx, v * n, mod), pow(xx, u * m, mod)
            assert c1 in Am and c2 in An and (c1 * c2) % mod == xx % mod
done("tech.bezout-on-exponents.eg-splitting-an-abelian-group")

# dividing by the index: the group of affine maps of Z/5, A = translations, m = 4
A = [(1, bb) for bb in range(5)]
cosets = {al: [(al, bb) for bb in range(5)] for al in range(1, 5)}
for g in F20[0]:
    for t in A:
        assert amul(g, t)[0] == g[0] and amul(t, g)[0] == g[0]  # A normal, cosets indexed by a


def bar(S, T):
    r = (1, 0)
    for al in range(1, 5):
        r = amul(r, amul(S[al], ainv(T[al])))
    return r


transversals = [dict(zip(range(1, 5), [(al, bb) for al, bb in zip(range(1, 5), c)]))
                for c in product(range(5), repeat=4)]
assert len(transversals) == 625
for T in transversals[::37]:
    for S in transversals:
        st = bar(S, T)
        assert st in A
        for aa in A:
            aS = {al: amul(aa, S[al]) for al in S}
            assert all(aS[al][0] == al for al in aS)
            assert bar(aS, T) == amul(gpow(aa, 4, amul, (1, 0), ainv), st)
assert (4 * 4) % 5 == 1
for bb in A:
    sols = [aa for aa in A if gpow(aa, 4, amul, (1, 0), ainv) == bb]
    assert sols == [gpow(bb, 4, amul, (1, 0), ainv)] == [ainv(bb)]
done("tech.bezout-on-exponents.eg-dividing-by-the-index")


# a power map that is a transfer: D_5 x C_3 and C_5 x S_3
def prod_group(G, n):
    els = [(g, c) for g in G[0] for c in range(n)]
    mul = lambda p, q: (G[1](p[0], q[0]), (p[1] + q[1]) % n)
    return (els, mul, (G[2], 0))


for G, n, r in ((D5, 3, 10), (S3, 5, 6)):
    P = prod_group(G, n)
    els, mul, e = P
    centre = [z for z in els if all(mul(z, g) == mul(g, z) for g in els)]
    assert sorted(centre) == sorted((G[2], c) for c in range(n))
    assert len(els) // len(centre) == r and gcd(r, n) == 1
    tau = lambda g: gpow(g, r, mul, e, None)
    assert all(tau(g) in centre for g in els)
    assert all(tau(mul(g, h)) == mul(tau(g), tau(h)) for g in els for h in els)
    assert sorted(tau(z) for z in centre) == sorted(centre)
    K = [g for g in els if tau(g) == e]
    assert sorted(K) == sorted((g, 0) for g in G[0]) and len(K) == r
done("tech.bezout-on-exponents.eg-a-power-map-that-is-a-transfer")

# --- false statements ---------------------------------------------------------------------
els, mul, e, inv = S3
for xx in els:
    assert ppow(xx, 5) == pinv(xx)
assert sorted(ppow(xx, 5) for xx in els) == sorted(els)
x, y = perm(3, (1, 2)), perm(3, (1, 3))
assert pmul(x, y) == perm(3, (1, 3, 2)) and ppow(pmul(x, y), 5) == perm(3, (1, 2, 3))
assert pmul(ppow(x, 5), ppow(y, 5)) == perm(3, (1, 3, 2))
assert all(k % 6 in (1, 5) for k in range(-30, 31) if gcd(k, 6) == 1)
assert all(ppow(xx, 7) == xx for xx in els)
G2 = {xx for xx in els if ppow(xx, 2) == e}  # the pointer: G[2] and G^3 in S_3 are not subgroups
G3 = {ppow(xx, 3) for xx in els}
assert G2 == G3 == {e, perm(3, (1, 2)), perm(3, (1, 3)), perm(3, (2, 3))}
assert pmul(perm(3, (1, 2)), perm(3, (1, 3))) not in G2
for n in range(1, 6):  # cyclic groups: the power map is a homomorphism
    assert all(((xx + yy) * 5) % n == (xx * 5 + yy * 5) % n for xx in range(n) for yy in range(n))
done("tech.bezout-on-exponents.false-power-map-is-an-automorphism")

a, b = perm(3, (1, 2)), perm(3, (1, 2, 3))
ab = pmul(a, b)
assert ab == perm(3, (2, 3)) and porder(ab) == 2 and porder(a) == 2 and porder(b) == 3
assert b not in {ppow(ab, k) for k in range(2)}
assert 2 * 2 - 3 == 1 and ppow(ab, -3) == perm(3, (2, 3)) != a
done("tech.bezout-on-exponents.false-factors-without-commuting")

H = {e, perm(3, (1, 2))}
g = perm(3, (1, 3))
assert ppow(g, 2) in H and g not in H and ppow(g, 3) == g and ppow(g, 3) not in H
assert len(els) // len(H) == 3 and gcd(2, 3) == 1
A3 = {e, perm(3, (1, 2, 3)), perm(3, (1, 3, 2))}
for gg in els:  # the normal case: index 2, odd m
    for m in range(1, 10, 2):
        if ppow(gg, m) in A3:
            assert gg in A3
done("tech.bezout-on-exponents.false-coprime-to-the-index-of-a-subgroup")

# --- near techniques ----------------------------------------------------------------------
for n in range(1, 61):  # g^12 = g^18 = e forces g^6 = e, in a cyclic group of order n
    for j in range(n):
        if (12 * j) % n == 0 and (18 * j) % n == 0:
            assert (6 * j) % n == 0
assert (2 * 5) % 9 == 1
rho = lambda p: ((5 * (p[0] + p[1])) % 3, (5 * (p[0] + p[1])) % 3)
A9 = list(product(range(3), range(3)))
assert all(rho(p) == ((2 * (p[0] + p[1])) % 3,) * 2 for p in A9)
assert all(rho(((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)) == ((rho(p)[0] + rho(q)[0]) % 3,) * 2
           for p in A9 for q in A9)
assert sorted(set(rho(p) for p in A9)) == [(c, c) for c in range(3)]
assert all(rho((c, c)) == (c, c) for c in range(3))
assert 2 * 5 - 9 == 1
for (m1, m2), want in (((45, 1), 8), ((3, 15), 32)):  # the abelian groups of order 45
    add = lambda p, q, m1=m1, m2=m2: ((p[0] + q[0]) % m1, (p[1] + q[1]) % m2)
    mulk = lambda p, k, m1=m1, m2=m2: ((k * p[0]) % m1, (k * p[1]) % m2)
    els = list(product(range(m1), range(m2)))
    o = {p: order(p, add, (0, 0)) for p in els}
    A9_ = [p for p in els if mulk(p, 9) == (0, 0)]
    A5_ = [p for p in els if mulk(p, 5) == (0, 0)]
    assert len(A9_) == 9 and len(A5_) == 5
    for p in els:  # x = x^10 x^(-9), components in A[9] and A[5], order the product of orders
        c3, c5 = mulk(p, 10), mulk(p, -9)
        assert c3 in A9_ and c5 in A5_ and add(c3, c5) == p and o[p] == o[c3] * o[c5]
    assert sum(1 for p in A5_ if o[p] == 5) == 4
    assert {p for p in els if o[p] == 3} <= set(A9_)
    n3, n15 = sum(1 for p in els if o[p] == 3), sum(1 for p in els if o[p] == 15)
    assert n15 == 4 * n3 == want
assert porder(perm(6, (1, 2, 3, 4), (5, 6))) == 4
c4, c2 = perm(6, (1, 2, 3, 4)), perm(6, (5, 6))
assert {ppow(c4, k) for k in range(4)} & {ppow(c2, k) for k in range(2)} == {tuple(range(6))}
print("ok Near techniques (numerical claims)")

# --- exercises ----------------------------------------------------------------------------
assert min(k for k in range(1, 21) if (14 * k) % 20 == 0) == 10  # |g^14| in a cyclic group of order 20
assert all(((14 * k) % 20 == 0) == ((7 * k) % 10 == 0) == (k % 10 == 0) for k in range(-40, 41))
# (b): the powers x = g^j with x^6 = g^4, and the route through y = x^2
assert [j for j in range(20) if (6 * j) % 20 == 4] == [4, 14]
assert 3 * 7 == 21 == 2 * 10 + 1 and gcd(6, 20) == 2
assert [i for i in range(20) if i % 2 == 0 and (3 * i) % 20 == 4] == [8] and 28 % 20 == 8
assert [j for j in range(20) if (2 * j) % 20 == 8] == [4, 14]
assert (6 * 4) % 20 == 4 and 6 * 14 == 84 == 4 * 20 + 4
done("x.tech.bezout-on-exponents.01")

assert porder(perm(7, (1, 2, 3, 4), (5, 6, 7))) == 12
assert all(porder(p) != 12 for p in permutations(range(6)))
done("x.tech.bezout-on-exponents.02")

for G in (sym(4), sym(5)):
    els = G[0]
    cubes = {xx: ppow(xx, 3) for xx in els}
    fifths = {xx: ppow(xx, 5) for xx in els}
    for xx in els:
        for yy in els:
            if cubes[xx] == cubes[yy] and fifths[xx] == fifths[yy]:
                assert xx == yy
assert 2 * 3 - 5 == 1
assert (2 * 0) % 2 == (2 * 1) % 2 and (4 * 0) % 2 == (4 * 1) % 2
done("x.tech.bezout-on-exponents.04")

assert sum(1 for xx in range(18) if (12 * xx) % 18 == 0) == 6
assert [xx for xx in range(18) if (12 * xx) % 18 == 0] == [0, 3, 6, 9, 12, 15]
assert sum(1 for xx in range(35) if (12 * xx) % 35 == 0) == 1 and gcd(12, 35) == 1
assert 3 * 12 - 35 == 1
done("x.tech.bezout-on-exponents.05")

assert min(k for k in range(1, 37) if pow(2, k, 37) == 1) == 36
assert sorted(d for d in range(1, 36) if 36 % d == 0) == [1, 2, 3, 4, 6, 9, 12, 18]
assert all(12 % d == 0 or 18 % d == 0 for d in (1, 2, 3, 4, 6, 9, 12, 18))
assert pow(2, 5, 37) == 37 - 5 and pow(2, 10, 37) == 25 and pow(2, 8, 37) == 37 - 3
assert pow(2, 12, 37) == 26 and 100 % 37 == 26 and pow(2, 18, 37) == 36 and (-75) % 37 == 36
assert [xx for xx in range(37) if pow(xx, 3, 37) == 2] == []
assert len({pow(xx, 3, 37) for xx in range(1, 37)}) == 12
assert {pow(xx, 3, 37) for xx in range(1, 37)} == {y for y in range(1, 37) if pow(y, 12, 37) == 1}
done("x.tech.bezout-on-exponents.06")

assert [d for d in (1, 5) if d % 7 == 1] == [1] and [d for d in (1, 7) if d % 5 == 1] == [1]
print("ok x.tech.bezout-on-exponents.07 (Sylow arithmetic only)")

sigma = perm(8, (1, 2, 3, 4, 5), (6, 7, 8))
assert porder(sigma) == 15 and 2 * 8 == 16
assert ppow(sigma, 8) == perm(8, (1, 4, 2, 5, 3), (6, 8, 7)) and ppow(ppow(sigma, 8), 2) == sigma
assert not any(ppow(t, 3) == sigma for t in permutations(range(8)))
done("x.tech.bezout-on-exponents.08")

for mods in ((9,), (3, 3), (15,), (5, 5), (3, 3, 3), (21,), (3, 5, 7)):
    els = list(product(*[range(q) for q in mods]))
    total = tuple(sum(p[i] for p in els) % q for i, q in enumerate(mods))
    assert total == (0,) * len(mods)
    doubles = {tuple((2 * p[i]) % q for i, q in enumerate(mods)) for p in els}
    assert len(doubles) == len(els)
done("x.tech.bezout-on-exponents.09")

# Exercise 10 (b): invariant subspaces of F_3^3 under the cyclic shift
vecs = list(product(range(3), repeat=3))
shift = lambda v: (v[2], v[0], v[1])


def span(gens):
    out = {(0, 0, 0)}
    for coeffs in product(range(3), repeat=len(gens)):
        out.add(tuple(sum(c * g[i] for c, g in zip(coeffs, gens)) % 3 for i in range(3)))
    return frozenset(out)


# every subspace of F_3^3 is spanned by at most 3 vectors
subspaces = {span([u, w, z]) for u in vecs for w in vecs for z in vecs}
assert len(subspaces) == 1 + 13 + 13 + 1
invariant = {U for U in subspaces if all(shift(v) in U for v in U)}
L = span([(1, 1, 1)])
W0 = frozenset(v for v in vecs if sum(v) % 3 == 0)
assert invariant == {span([]), L, W0, frozenset(vecs)}
assert L <= W0 and not any(len(U) == 9 and U & L == {(0, 0, 0)} for U in invariant)
D = lambda v: tuple((c - d) % 3 for c, d in zip(shift(v), v))  # D = t - 1 over F_3
for v in vecs:
    s = sum(v) % 3
    assert D(D(v)) == (s, s, s)
# Exercise 10 (a), over Q
pi = lambda v: tuple(Fraction(sum(v), 3) for _ in range(3))
for v in ((1, 0, 0), (2, -1, 5), (0, 3, 7), (1, 1, 1)):
    v = tuple(Fraction(c) for c in v)
    assert pi(shift(v)) == shift(pi(v)) and pi(pi(v)) == pi(v)
    assert sum(c - d for c, d in zip(v, pi(v))) == 0
assert pi((Fraction(4),) * 3) == (Fraction(4),) * 3
done("x.tech.bezout-on-exponents.10")


def subgroups_are_products(G, n):
    P = prod_group(G, n)
    els, mul, e = P
    for g in els:
        for h in els:
            S = closure([g, h], mul, e)
            A_ = {s[0] for s in S}
            B_ = {s[1] for s in S}
            assert S == {(x_, y_) for x_ in A_ for y_ in B_}


subgroups_are_products(S3, 5)
C4 = (list(range(4)), lambda p, q: (p + q) % 4, 0, None)
subgroups_are_products(C4, 9)
diag = {(0, 0), (1, 1)}
assert {p[0] for p in diag} == {0, 1} == {p[1] for p in diag} and len(diag) == 2
done("x.tech.bezout-on-exponents.11")

assert [xx for xx in range(6) if (2 * xx) % 6 == 2] == [1, 4]
assert 2 * 2 - 3 == 1 and (2 * 2) % 6 == 4  # g^a = (h^2)^2 = h^4
assert (3 * 1) % 6 != 0  # h^3 != e
assert [xx for xx in range(2) if (2 * xx) % 2 == 0] == [0, 1]
done("x.tech.bezout-on-exponents.12")


def check_normal_hall(G, N):
    els, mul, e, _ = G
    n, m = len(N), len(els) // len(N)
    assert gcd(n, m) == 1
    assert all(mul(mul(g, x_), G[3](g)) in N for g in els for x_ in N)
    assert set(N) == {g for g in els if gpow(g, n, mul, e, None) == e}


check_normal_hall(S3, [g for g in S3[0] if porder(g) in (1, 3)])
check_normal_hall(A4, [g for g in A4[0] if porder(g) in (1, 2)])
check_normal_hall(D5, [g for g in D5[0] if porder(g) in (1, 5)])
check_normal_hall(F20, A)
done("x.tech.bezout-on-exponents.13")

# Exercise 14: two instances of its hypotheses (not the order of the lines)
sign = lambda p: (-1) ** sum(1 for i in range(len(p)) for j in range(i) if p[j] > p[i])
t12 = perm(3, (1, 2))
V = lambda g: t12 if sign(g) == -1 else S3[2]
assert is_hom(S3, V, pmul) and all(V(x_) == ppow(x_, 3) for x_ in (S3[2], t12))
assert sorted(g for g in S3[0] if V(g) == S3[2]) == sorted(A3)
P3 = [A4[2], perm(4, (1, 2, 3)), perm(4, (1, 3, 2))]
V4 = [g for g in A4[0] if porder(g) in (1, 2)]


def V_A4(g):
    found = [p for p in P3 if pmul(pinv(p), g) in V4]
    assert len(found) == 1
    return found[0]


assert is_hom(A4, V_A4, pmul) and all(V_A4(x_) == ppow(x_, 4) for x_ in P3)
assert sorted(g for g in A4[0] if V_A4(g) == A4[2]) == sorted(V4)
assert porder(t12) == 2 and 3 % 2 != 0
print("ok x.tech.bezout-on-exponents.14 (instances of the hypotheses only)")

bij, phis = [], {}
for n in range(1, 31):
    U = [k for k in range(n) if gcd(k, n) == 1] if n > 1 else [0]
    phis[n] = len(U)
    assert phis[n] == phi(n)
    if len({pow(x_, 3, n) if n > 1 else 0 for x_ in U}) == len(U):
        bij.append(n)
assert bij == [n for n in range(1, 31) if phis[n] % 3 != 0]
assert bij == [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 15, 16, 17, 20, 22, 23, 24, 25, 29, 30]
bad = [n for n in range(1, 31) if n not in bij]
assert bad == [7, 9, 13, 14, 18, 19, 21, 26, 27, 28]
assert [phis[n] for n in bad] == [6, 6, 12, 6, 6, 18, 12, 12, 18, 12]
assert all((phi(n) % 3 != 0) == (n % 9 != 0 and all(p % 3 != 1 for p in range(2, n + 1)
                                                      if n % p == 0 and all(p % q for q in range(2, p))))
           for n in range(1, 200))
assert [n for n in range(1, 200) if phi(n) % 2 == 1] == [1, 2]
done("x.tech.bezout-on-exponents.15")


# Exercise 16: the unitriangular group over F_3, and failures of the cube law
def m3(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))


I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
Heis = [((1, x_, z), (0, 1, y_), (0, 0, 1)) for x_ in range(3) for y_ in range(3) for z in range(3)]
assert len(Heis) == 27 and closure(Heis, m3, I3) == set(Heis)
cube = lambda g: m3(m3(g, g), g)
assert all(cube(g) == I3 for g in Heis)
assert all(cube(m3(g, h)) == m3(cube(g), cube(h)) for g in Heis for h in Heis)
E12 = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
E23 = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
assert m3(E12, E23) != m3(E23, E12)
for G in (S3, D4, D5, A4, Q8):
    els, mul, e = G[0], G[1], G[2]
    c = lambda g: mul(mul(g, g), g)
    assert any(c(mul(g, h)) != mul(c(g), c(h)) for g in els for h in els)
assert 3 * 3 + 8 * (-1) == 1  # e.g. |G| = 8: every z is (z^3)^3
done("x.tech.bezout-on-exponents.16")

print("all checks passed")
