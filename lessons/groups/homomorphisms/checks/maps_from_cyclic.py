"""Checks of the concrete claims in 03-maps-from-cyclic.md.

Run from the cluster directory: python3 checks/maps_from_cyclic.py
Plain Python. Permutations are tuples of images of 0..n-1 (points are numbered from 1 in the
lesson, from 0 here) and compose right to left, as in the lesson: (s t)(i) = s(t(i)).
Q_8 is the set of eight 2 x 2 complex matrices of the lesson; its entries are 0, 1, -1, i, -i,
so complex arithmetic on them is exact.
"""
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------- small groups as (elements, mul, e)

def perm_group(n, elts=None):
    elts = elts if elts is not None else [tuple(p) for p in permutations(range(n))]
    mul = lambda s, t: tuple(s[t[i]] for i in range(n))
    return elts, mul, tuple(range(n))


def cyc(n, *cycles):
    """The permutation of {0..n-1} with the given cycles, written 1-based as in the lesson."""
    img = list(range(n))
    for c in cycles:
        c = [x - 1 for x in c]
        for i, x in enumerate(c):
            img[x] = c[(i + 1) % len(c)]
    return tuple(img)


def cyclic(n):
    """C_n as Z/n: the element k stands for a^k."""
    return list(range(n)), (lambda x, y: (x + y) % n), 0


def power(x, k, mul, e):
    out = e
    for _ in range(k):
        out = mul(out, x)
    return out


def order(x, mul, e):
    k, y = 1, x
    while y != e:
        y, k = mul(y, x), k + 1
    return k


def is_hom(f, G, H):
    (ge, gm, _), (_, hm, _) = G, H
    return all(f[gm(x, y)] == hm(f[x], f[y]) for x in ge for y in ge)


def all_homs(G, H):
    """Every homomorphism G -> H, by brute force over all maps (only for small groups)."""
    ge, he = G[0], H[0]
    out = []
    for values in product(he, repeat=len(ge)):
        f = dict(zip(ge, values))
        if is_hom(f, G, H):
            out.append(f)
    return out


def homs_from_cyclic(n, H):
    """The maps a^k -> h^k (0 <= k < n) that are homomorphisms C_n -> H, keyed by h."""
    he, hm, e = H
    out = {}
    for h in he:
        rule = [(k % n, power(h, k, hm, e)) for k in range(n + 1)]   # the rule a^k -> h^k, k = 0..n
        f = dict(rule)
        if all(f[x] == v for x, v in rule) and is_hom(f, cyclic(n), H):   # consistent, then a homomorphism
            out[h] = f
    return out


def solutions(n, H):
    he, hm, e = H
    return [x for x in he if power(x, n, hm, e) == e]


def direct(G, H):
    (ge, gm, g0), (he, hm, h0) = G, H
    return [(x, y) for x in ge for y in he], (lambda p, q: (gm(p[0], q[0]), hm(p[1], q[1]))), (g0, h0)


def classes(G):
    ge, gm, e = G
    inv = {x: next(y for y in ge if gm(x, y) == e) for x in ge}
    return {frozenset(gm(gm(g, x), inv[g]) for g in ge) for x in ge}


def commuting_pairs(G):
    ge, gm, _ = G
    return [(x, y) for x in ge for y in ge if gm(x, y) == gm(y, x)]


# ---------------------------------------------------------------- the groups used

S3 = perm_group(3)
S4 = perm_group(4)
A4 = perm_group(4, [p for p in S4[0] if sum(1 for i in range(4) for j in range(i) if p[j] > p[i]) % 2 == 0])
assert len(S3[0]) == 6 and len(S4[0]) == 24 and len(A4[0]) == 12

j = 1j
def mm(X, Y):
    return tuple(tuple(sum(X[r][k] * Y[k][c] for k in range(2)) for c in range(2)) for r in range(2))
def neg(X):
    return tuple(tuple(-x for x in row) for row in X)
def key(X):
    return tuple((complex(x).real, complex(x).imag) for row in X for x in row)

I = ((1, 0), (0, 1))
A = ((j, 0), (0, -j))
B = ((0, 1), (-1, 0))
C = ((0, j), (j, 0))
Q8_mats = [I, neg(I), A, neg(A), B, neg(B), C, neg(C)]
# work with hashable keys
Q8 = [key(X) for X in Q8_mats]
from_key = {key(X): X for X in Q8_mats}
q8mul = lambda x, y: key(mm(from_key[x], from_key[y]))
Q8G = (Q8, q8mul, key(I))
assert len(set(Q8)) == 8 and all(q8mul(x, y) in Q8 for x in Q8 for y in Q8)

V4 = direct(cyclic(2), cyclic(2))


# ---------------------------------------------------------------- grp.homs.pair-z-and-c4-into-s3
e3 = S3[2]
for s in S3[0]:
    def zpow(n, s=s):
        return power(s, n % order(s, S3[1], e3), S3[1], e3)
    for m in range(-12, 13):
        for n in range(-12, 13):
            assert zpow(m + n) == S3[1](zpow(m), zpow(n))
r = cyc(3, (1, 2, 3))
img = {power(r, n % 3, S3[1], e3) for n in range(-12, 13)}
assert img == {e3, cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))}
assert [n for n in range(-12, 13) if power(r, n % 3, S3[1], e3) == e3] == [n for n in range(-12, 13) if n % 3 == 0]
h4 = all_homs(cyclic(4), S3)
assert len(h4) == 4
assert sorted(f[1] for f in h4) == sorted(x for x in S3[0] if order(x, S3[1], e3) in (1, 2))
t12 = cyc(3, (1, 2))
assert any(f == {0: e3, 1: t12, 2: e3, 3: t12} for f in h4)
assert all(power(x, 4, S3[1], e3) == x for x in S3[0] if order(x, S3[1], e3) == 3)
print("ok grp.homs.pair-z-and-c4-into-s3 (Case 1 on a finite range of integers only)")

# ---------------------------------------------------------------- grp.homs.eg-one-element-many-exponents
# C_6 = <a>, C_4 = <c>; a^2 = a^8 = a^14 = a^-4
assert all(k % 6 == 2 for k in (2, 8, 14, -4))
assert {(2 * k) % 4 for k in (2, 8, 14, -4)} == {0}          # h = c^2: every exponent gives e
assert (1 * 2) % 4 == 2 and (1 * 8) % 4 == 0                  # h = c: two values for a^2
done("grp.homs.eg-one-element-many-exponents")

# ---------------------------------------------------------------- grp.homs.eg-c4-into-q8
mI = neg(I)
assert mm(A, A) == mI and mm(B, B) == mI and mm(C, C) == mI
assert mm(A, B) == C and mm(B, C) == A and mm(C, A) == B
assert mm(B, A) == neg(C) and mm(C, B) == neg(A) and mm(A, C) == neg(B)
orders = sorted(order(x, q8mul, key(I)) for x in Q8)
assert orders == [1, 2, 4, 4, 4, 4, 4, 4]
assert len(solutions(4, Q8G)) == 8
hq = homs_from_cyclic(4, Q8G)
assert len(hq) == 8
inj = [h for h, f in hq.items() if len(set(f.values())) == 4]
assert len(inj) == 6
assert [from_key[hq[key(B)][k]] for k in range(4)] == [I, B, mI, neg(B)]
images = {frozenset(f.values()) for h, f in hq.items() if h in inj}
assert len(images) == 3
assert images == {frozenset(key(power_m) for power_m in (I, X, mI, neg(X))) for X in (A, B, C)}
assert all(sum(1 for h in inj if frozenset(hq[h].values()) == im) == 2 for im in images)
assert len(all_homs(cyclic(2), Q8G)) == 2
assert sorted(solutions(2, Q8G)) == sorted([key(I), key(mI)])
done("grp.homs.eg-c4-into-q8")

# ---------------------------------------------------------------- grp.homs.eg-v4-into-q8
hv = all_homs(V4, Q8G)
assert len(hv) == 4
assert all(len(set(f.values())) <= 2 and set(f.values()) <= {key(I), key(mI)} for f in hv)
u, w, uw, e_v = (1, 0), (0, 1), (1, 1), (0, 0)
special = [f for f in hv if f[u] == key(mI) and f[w] == key(mI)]
assert len(special) == 1
f = special[0]
assert f[e_v] == key(I) and f[uw] == key(I)
assert {x for x in V4[0] if f[x] == key(I)} == {e_v, uw}
assert set(f.values()) == {key(I), key(mI)}
assert sum(1 for x in V4[0] if order(x, V4[1], e_v) == 2) == 3 and orders.count(2) == 1
done("grp.homs.eg-v4-into-q8")

# ---------------------------------------------------------------- grp.homs.eg-endomorphisms-of-c6
C6 = cyclic(6)
ends = all_homs(C6, C6)
assert len(ends) == 6
table = {0: ({0}, set(range(6))), 1: (set(range(6)), {0}), 2: ({0, 2, 4}, {0, 3}),
         3: ({0, 3}, {0, 2, 4}), 4: ({0, 2, 4}, {0, 3}), 5: (set(range(6)), {0})}
for k, (im, ker) in table.items():
    pk = {x: (k * x) % 6 for x in range(6)}
    assert pk in ends
    assert set(pk.values()) == im and {x for x in range(6) if pk[x] == 0} == ker
assert [k for k in range(6) if len({(k * x) % 6 for x in range(6)}) == 6] == [1, 5]
comp = lambda k, l: {x: (k * ((l * x) % 6)) % 6 for x in range(6)}
p = lambda k: {x: (k * x) % 6 for x in range(6)}
assert comp(5, 5) == p(1) and comp(2, 3) == p(0) and comp(4, 4) == p(4)
done("grp.homs.eg-endomorphisms-of-c6")

# ---------------------------------------------------------------- grp.homs.homs-between-cyclic (instances)
for m in range(1, 13):
    for n in range(1, 13):
        d = gcd(m, n)
        hs = homs_from_cyclic(m, cyclic(n))
        assert len(hs) == d and sorted(hs) == [jj * n // d for jj in range(d)]
for m, n in ((2, 4), (4, 6), (6, 4), (3, 5)):
    assert len(all_homs(cyclic(m), cyclic(n))) == gcd(m, n)
print("ok grp.homs.homs-between-cyclic (instances only, m, n <= 12)")

# ---------------------------------------------------------------- grp.homs.homs-between-cyclic.proof-unique-subgroup (the comparison)
# in C_2 x C_2 with m = 2 the solutions of x^2 = e are all four elements, and there are three subgroups of order 2
assert len(solutions(2, V4)) == 4
assert len({frozenset({V4[2], x}) for x in V4[0] if x != V4[2]}) == 3
print("ok grp.homs.homs-between-cyclic.proof-unique-subgroup (the C_2 x C_2 instance in the comparison)")

# ---------------------------------------------------------------- grp.homs.false-hom-extends-from-subgroup (instances)
from fractions import Fraction
half = lambda n: Fraction(n, 2)                       # Z -> Q, n -> n/2
assert all(half(m + n) == half(m) + half(n) for m in range(-20, 21) for n in range(-20, 21))
assert all(half(2 * k) == k for k in range(-20, 21))   # it restricts to theta(2k) = k
assert not any(2 * F1 == 1 for F1 in range(-50, 51))   # no integer F(1) with 2F(1) = 1, on a range
print("ok grp.homs.false-hom-extends-from-subgroup (instances only)")

# ---------------------------------------------------------------- grp.homs.false-generator-image-arbitrary
assert (1 * 2) % 3 != 0                      # a^2 = e would go to c^2 != e
assert len(homs_from_cyclic(2, cyclic(3))) == 1 and 1 not in homs_from_cyclic(2, cyclic(3))
assert all_homs(cyclic(1), cyclic(2)) == [{0: 0}]
done("grp.homs.false-generator-image-arbitrary")

# ---------------------------------------------------------------- grp.homs.false-two-generators-free-choice
x, y = cyc(3, (1, 2)), cyc(3, (1, 3))
assert order(x, S3[1], e3) == 2 and order(y, S3[1], e3) == 2
xy = S3[1](x, y)
assert xy == cyc(3, (1, 3, 2)) and order(xy, S3[1], e3) == 3
assert S3[1](y, x) == cyc(3, (1, 2, 3)) and xy != S3[1](y, x)
assert not any(f[u] == x and f[w] == y for f in all_homs(V4, S3))
assert order(key(A), q8mul, key(I)) == 4 and mm(A, A) == mI
done("grp.homs.false-two-generators-free-choice")

# ---------------------------------------------------------------- grp.homs.false-hom-count-symmetric
assert len(all_homs(cyclic(2), S3)) == 4 and len(all_homs(S3, cyclic(2))) == 2
small = {"C1": cyclic(1), "C2": cyclic(2), "C3": cyclic(3), "C4": cyclic(4), "C5": cyclic(5), "V4": V4}
for g1 in small.values():
    for g2 in small.values():
        assert len(all_homs(g1, g2)) == len(all_homs(g2, g1))
# the two homomorphisms S_3 -> C_2 are the trivial one and the sign
sign = lambda p: sum(1 for i in range(3) for jj in range(i) if p[jj] > p[i]) % 2
assert sorted(tuple(sorted(f.items())) for f in all_homs(S3, cyclic(2))) == sorted(
    [tuple(sorted((p, 0) for p in S3[0])), tuple(sorted((p, sign(p)) for p in S3[0]))])
done("grp.homs.false-hom-count-symmetric")

# ---------------------------------------------------------------- grp.homs.false-maps-agreeing-on-generators
C3 = cyclic(3)
ident = {0: 0, 1: 1, 2: 2}
tmap = {0: 0, 1: 1, 2: 0}
assert is_hom(ident, C3, C3) and not is_hom(tmap, C3, C3)
assert {k for k in range(3) if ident[k] == tmap[k]} == {0, 1}
assert tmap[(1 + 1) % 3] == 0 and (tmap[1] + tmap[1]) % 3 == 2
done("grp.homs.false-maps-agreeing-on-generators")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.01
h64 = all_homs(cyclic(6), cyclic(4))
assert sorted(f[1] for f in h64) == [0, 2]
f = next(f for f in h64 if f[1] == 2)
assert set(f.values()) == {0, 2} and {k for k in range(6) if f[k] == 0} == {0, 2, 4}
h46 = all_homs(cyclic(4), cyclic(6))
assert sorted(f[1] for f in h46) == [0, 3]
f = next(f for f in h46 if f[1] == 3)
assert set(f.values()) == {0, 3} and {k for k in range(4) if f[k] == 0} == {0, 2}
done("x.grp.homs.maps-from-cyclic.01")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.04
e4 = S4[2]
def cycle_shape(p):
    seen, shape = set(), []
    for i in range(4):
        if i not in seen:
            k, jj = 0, i
            while jj not in seen:
                seen.add(jj); jj = p[jj]; k += 1
            shape.append(k)
    return tuple(sorted(shape, reverse=True))
shapes = {}
for p in S4[0]:
    shapes.setdefault(cycle_shape(p), []).append(p)
assert {s: len(v) for s, v in shapes.items()} == {(1, 1, 1, 1): 1, (2, 1, 1): 6, (2, 2): 3, (3, 1): 8, (4,): 6}
assert all(order(p, S4[1], e4) == {(1, 1, 1, 1): 1, (2, 1, 1): 2, (2, 2): 2, (3, 1): 3, (4,): 4}[s]
           for s, v in shapes.items() for p in v)
h = homs_from_cyclic(4, S4)
assert len(h) == 16 == len(solutions(4, S4))
assert sum(1 for f in h.values() if len(set(f.values())) == 4) == 6
assert len({frozenset(f.values()) for f in h.values()}) == 13
done("x.grp.homs.maps-from-cyclic.04")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.05
assert 0 % 2 == 2 % 2 and (1 * 0) % 3 != (1 * 2) % 3        # a^0 = a^2 in C_2, c^0 != c^2 in C_3
assert not homs_from_cyclic(2, cyclic(3)).get(1)
done("x.grp.homs.maps-from-cyclic.05")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.06
Z12 = cyclic(12)
for H in (S3, cyclic(4), cyclic(6), Q8G):
    hs = list(homs_from_cyclic(12, H).values())
    for f1 in hs:
        for f2 in hs:
            if f1[3] == f2[3] and f1[4] == f2[4]:
                assert f1 == f2
assert (4 - 3) % 12 == 1
f_triv = lambda n: 0
g_red = lambda n: n % 2
assert f_triv(6) == g_red(6) and f_triv(10) == g_red(10) and f_triv(1) != g_red(1)
assert gcd(6, 10) == 2
assert all(g_red(m + n) == (g_red(m) + g_red(n)) % 2 for m in range(-20, 21) for n in range(-20, 21))
print("ok x.grp.homs.maps-from-cyclic.06 (instances only: (a) for four targets)")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.07
theta = lambda k2: (k2 // 2) % 2                     # theta(2k) = k + 2Z
assert all(theta(a2 + b2) == (theta(a2) + theta(b2)) % 2 for a2 in range(-20, 21, 2) for b2 in range(-20, 21, 2))
assert all((F1 + F1) % 2 == 0 for F1 in (0, 1)) and theta(2) == 1
C4, C2 = cyclic(4), cyclic(2)
assert all(f[2] == 0 for f in all_homs(C4, C2))        # every F: C_4 -> C_2 kills c^2
theta_b = {0: 0, 2: 1}
assert all(theta_b[(x + y) % 4] == (theta_b[x] + theta_b[y]) % 2 for x in (0, 2) for y in (0, 2))
done("x.grp.homs.maps-from-cyclic.07")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.08
h = homs_from_cyclic(12, cyclic(18))
assert sorted(h) == [0, 3, 6, 9, 12, 15]
assert not any(len(set(f.values())) == 12 for f in h.values())
assert not any(order(x, cyclic(18)[1], 0) == 12 for x in range(18))
imsize = {t: len(set(f.values())) for t, f in h.items()}
assert imsize == {0: 1, 3: 6, 6: 3, 9: 2, 12: 3, 15: 6}
assert all(imsize[t] == 18 // gcd(18, t) for t in imsize)
by_image = {}
for f in h.values():
    by_image[frozenset(f.values())] = by_image.get(frozenset(f.values()), 0) + 1
assert sorted((len(s), c) for s, c in by_image.items()) == [(1, 1), (2, 1), (3, 2), (6, 2)]
done("x.grp.homs.maps-from-cyclic.08")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.09
g = lambda p: S3[1](S3[1](t12, p), t12)                    # conjugation by (1 2)
inv3 = lambda p: next(q for q in S3[0] if S3[1](p, q) == e3)
assert all(g(S3[1](p, q)) == S3[1](g(p), g(q)) for p in S3[0] for q in S3[0])
k = lambda p: S3[1](p, inv3(g(p)))
t13 = cyc(3, (1, 3))
assert k(t12) == e3
assert g(t13) == cyc(3, (2, 3)) and k(t13) == S3[1](t13, cyc(3, (2, 3))) == cyc(3, (1, 3, 2))
assert S3[1](t12, t13) == cyc(3, (1, 3, 2)) and g(cyc(3, (1, 3, 2))) == cyc(3, (1, 2, 3))
assert k(S3[1](t12, t13)) == cyc(3, (1, 2, 3)) != S3[1](k(t12), k(t13))
done("x.grp.homs.maps-from-cyclic.09")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.10
assert sorted(order(p, A4[1], e4) for p in A4[0]) == [1] + [2] * 3 + [3] * 8
for n, total, injective in ((2, 4, 3), (3, 9, 8), (6, 12, 0)):
    h = homs_from_cyclic(n, A4)
    assert len(h) == total == len(solutions(n, A4))
    assert sum(1 for f in h.values() if len(set(f.values())) == n) == injective
done("x.grp.homs.maps-from-cyclic.10")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.11 (instances)
for G in (S3, A4, Q8G, V4, cyclic(10)):
    size = len(G[0])
    for n in range(1, 25):
        assert len(solutions(n, G)) == len(solutions(gcd(n, size), G))
        if gcd(n, size) == 1:
            assert len(homs_from_cyclic(n, G)) == 1
print("ok x.grp.homs.maps-from-cyclic.11 (instances only)")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.12
counts = [len(homs_from_cyclic(n, S3)) for n in range(1, 13)]
assert counts == [1, 4, 3, 4, 1, 6, 1, 4, 3, 4, 1, 6]
assert all(counts[n - 1] == 1 + 3 * (n % 2 == 0) + 2 * (n % 3 == 0) for n in range(1, 13))
assert all(counts[n - 1] == {1: 1, 2: 4, 3: 3, 6: 6}[gcd(n, 6)] for n in range(1, 13))
assert [n for n in range(1, 13) if counts[n - 1] == 6] == [6, 12]
assert all(c % gcd(n, 6) == 0 for n, c in zip(range(1, 13), counts))
assert [len(solutions(n, Q8G)) for n in (1, 2, 4)] == [1, 2, 8]
assert [len(solutions(n, A4)) for n in (1, 2, 3, 6)] == [1, 4, 9, 12]
for G in (Q8G, A4, S4):
    for n in range(1, 25):
        assert len(solutions(n, G)) % gcd(n, len(G[0])) == 0
assert 6 % 4 != 0
print("ok x.grp.homs.maps-from-cyclic.12 (instances only: the tables, not the general formulas)")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.13
for m in range(1, 10):
    for n in range(1, 10):
        T = sorted(homs_from_cyclic(m, cyclic(n)))
        assert all((x + y) % n in T for x in T for y in T)          # closed: a subgroup of C_n
        d = gcd(m, n)
        assert len(T) == d and any(len({(k * x) % n for k in range(d)}) == d for x in T)   # cyclic of order d
phi = {0: e3, 1: t12}
psi = {0: e3, 1: t13}
prod_map = {x: S3[1](phi[x], psi[x]) for x in (0, 1)}
assert is_hom(phi, cyclic(2), S3) and is_hom(psi, cyclic(2), S3)
assert prod_map[1] == cyc(3, (1, 3, 2)) and not is_hom(prod_map, cyclic(2), S3)
print("ok x.grp.homs.maps-from-cyclic.13 (instances only: (b) for m, n <= 9, and the witness of (c))")

# ---------------------------------------------------------------- x.grp.homs.maps-from-cyclic.15
for G, k_G, total in ((S3, 3, 18), (Q8G, 5, 40), (A4, 4, 48)):
    assert len(classes(G)) == k_G
    assert len(commuting_pairs(G)) == len(G[0]) * k_G == total
assert sorted(len(c) for c in classes(Q8G)) == [1, 1, 2, 2, 2]
assert sorted(len(c) for c in classes(A4)) == [1, 3, 4, 4]
# Hom(Z^2, G) <-> commuting pairs, checked on the finite quotient Z/6 x Z/6 for S_3 (exponent 6)
Z66 = direct(cyclic(6), cyclic(6))
cnt = 0
for (x, y) in product(S3[0], repeat=2):
    f = {(m, n): S3[1](power(x, m, S3[1], e3), power(y, n, S3[1], e3)) for (m, n) in Z66[0]}
    cnt += is_hom(f, Z66, S3)
assert cnt == 18
triples = [(x, y, z) for x in S3[0] for y in S3[0] for z in S3[0]
           if S3[1](x, y) == S3[1](y, x) and S3[1](x, z) == S3[1](z, x) and S3[1](y, z) == S3[1](z, y)]
assert len(triples) == 48 == 6 * (3 + 2 + 3)
print("ok x.grp.homs.maps-from-cyclic.15 (instances only: (c), (d) for S_3, and Z/6 x Z/6 for Z^2)")
