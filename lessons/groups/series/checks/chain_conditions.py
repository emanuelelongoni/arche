"""Checks of the concrete claims in 10-chain-conditions.md.

Run from the cluster directory: python3 checks/chain_conditions.py
Plain Python, no libraries beyond the standard one. The lesson is about infinite groups, which a
script cannot hold: every check below is either a concrete finite claim of the lesson, or a test
of a general claim in a finite window or a finite group, and the comments say which.
A permutation of 0..n-1 is a tuple p with p[i] the image of i; mul(a, b) applies b first.
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import gcd


def done(unit):
    print("checked", unit)


# --- permutations -------------------------------------------------------------------

def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    out = [0] * len(a)
    for i, x in enumerate(a):
        out[x] = i
    return tuple(out)


def cyc(n, *cycles):
    """Permutation of 0..n-1 with the given cycles, written with labels 1..n."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def generate(gens, n):
    e = tuple(range(n))
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return frozenset(seen)


def is_even(p):
    p = list(p)
    sign = 0
    seen = [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                length += 1
            sign += length - 1
    return sign % 2 == 0


def subgroups(G, n):
    """All subgroups of the finite permutation group G (a frozenset), by closing under joins."""
    e = tuple(range(n))
    subs = {frozenset([e])}
    cyclic = {generate([g], n) for g in G}
    subs |= cyclic
    changed = True
    while changed:
        changed = False
        for H in list(subs):
            for C in cyclic:
                if not C <= H:
                    J = generate(list(H) + list(C), n)
                    if J not in subs:
                        subs.add(J)
                        changed = True
    return subs


def is_normal(H, G):
    return all(mul(mul(g, h), inv(g)) in H for g in G for h in H)


def setprod(H, N):
    return frozenset(mul(h, x) for h in H for x in N)


# --- the pair (window test; unit is marked none) ---------------------------------------
# P is modelled by the cyclic group (1/2^10)Z/Z: fractions a/2^10 in [0, 1).
N10 = 2 ** 10
window = [Fr(a, N10) for a in range(N10)]


def order_mod1(x):
    k = 1
    y = x % 1
    while y != 0:
        y = (y + x) % 1
        k += 1
    return k


for n in range(0, 7):
    for a in range(1, 2 ** n, 2):
        assert order_mod1(Fr(a, 2 ** n)) == 2 ** n
for k in range(0, 9):
    ker = {x for x in window if (2 ** k * x) % 1 == 0}
    layer = {Fr(a, 2 ** k) for a in range(2 ** k)}
    assert ker == layer and len(ker) == 2 ** k
# doubling is onto on the part of the window with denominator at most 2^9, not injective
assert {(2 * x) % 1 for x in window} == {Fr(a, 2 ** 9) for a in range(2 ** 9)}
assert (2 * Fr(1, 2)) % 1 == 0
# images 2^k Z strictly descend in a window of integers
for k in range(0, 8):
    A = {x for x in range(-600, 601) if x % 2 ** k == 0}
    B = {x for x in range(-600, 601) if x % 2 ** (k + 1) == 0}
    assert B < A and 2 ** k in A - B
done("grp.series.pair-doubling-on-z-and-on-the-prufer-group (window only)")


# --- x.grp.series.chain-conditions.02 ---------------------------------------------------

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def longest_divisor_chain(n):
    """Greatest number of terms of n = n_1 > n_2 > ... with each a proper divisor of the last."""
    best = 1
    for d in divisors(n):
        if d != n:
            best = max(best, 1 + longest_divisor_chain(d))
    return best


assert len(divisors(360)) == 24
assert longest_divisor_chain(360) == 7
L5 = [Fr(a, 32) for a in range(32)]
subs_L5 = set()
for x in L5:
    subs_L5.add(frozenset((k * x) % 1 for k in range(32)))
assert len(subs_L5) == 6          # L5 is cyclic, so every subgroup is cyclic
assert sorted(len(H) for H in subs_L5) == [1, 2, 4, 8, 16, 32]
assert all(A <= B or B <= A for A in subs_L5 for B in subs_L5)   # a chain: longest descent has 6 terms
assert len({x for x in window if (8 * x) % 1 == 0}) == 8
assert len({x % 8 for x in range(-80, 80)}) == 8                   # index of 8Z in Z
done("x.grp.series.chain-conditions.02")


# --- x.grp.series.chain-conditions.07 and Step 0 of the closure theorem ------------------
e4 = tuple(range(4))
a_, b_ = cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))
V4 = generate([a_, b_], 4)
Ha, Kb, Nab = generate([a_], 4), generate([b_], 4), generate([mul(a_, b_)], 4)
assert Ha & Nab == Kb & Nab == frozenset([e4])
assert setprod(Ha, Nab) == setprod(Kb, Nab) == V4
assert Ha != Kb
assert Kb & setprod(Ha, Nab) == Kb and setprod(Ha, Kb & Nab) == Ha
done("x.grp.series.chain-conditions.07")

r, s = cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))
D4 = generate([r, s], 4)
A4 = generate([cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))], 4)
S4 = generate([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))], 4)
for G in (D4, A4, S4):
    subs = subgroups(G, 4)
    normals = [N for N in subs if is_normal(N, G)]
    for N in normals:
        for H in subs:
            for K in subs:
                if H <= K and H & N == K & N and setprod(H, N) == setprod(K, N):
                    assert H == K
assert len(subgroups(D4, 4)) == 10 and len(subgroups(A4, 4)) == 10 and len(subgroups(S4, 4)) == 30
done("grp.series.chain-conditions-closure, Step 0 (instances only: D4, A4, S4)")


# --- x.grp.series.chain-conditions.08 ---------------------------------------------------
assert len(D4) == 8
Hs = generate([s], 4)
r2 = mul(r, r)
Mid = generate([r2, s], 4)
assert len(Hs) == 2 and len(Mid) == 4
assert is_normal(Hs, Mid) and is_normal(Mid, D4) and not is_normal(Hs, D4)
assert mul(mul(r, s), inv(r)) == mul(r2, s) and mul(r2, s) not in Hs
done("x.grp.series.chain-conditions.08")


# --- the group of maps x -> 2^k x + r ---------------------------------------------------
# An element [k, r] is the pair (k, r) with r a Fraction with denominator a power of 2.

def comp(f, g):
    """f o g for f = [k, r], g = [l, s]: the lesson's rule [k + l, 2^k s + r]."""
    (k, r), (l, s_) = f, g
    return (k + l, Fr(2) ** k * s_ + r)


def inverse(f):
    k, r = f
    return (-k, -(Fr(2) ** (-k)) * r)


def apply(f, x):
    k, r = f
    return Fr(2) ** k * x + r


def power(f, n):
    out = (0, Fr(0))
    g = f if n >= 0 else inverse(f)
    for _ in range(abs(n)):
        out = comp(g, out)
    return out


a, b = (1, Fr(0)), (0, Fr(1))
ident = (0, Fr(0))
sample = [(k, Fr(c, 2 ** n)) for k in (-2, -1, 0, 1, 3) for c in (-5, 0, 1, 7) for n in (0, 1, 3)]
points = [Fr(0), Fr(1), Fr(-3, 7), Fr(5, 2)]
for f in sample:
    assert comp(f, inverse(f)) == ident == comp(inverse(f), f)
    for g in sample:
        for x in points:                       # the composition rule agrees with composing maps
            assert apply(comp(f, g), x) == apply(f, apply(g, x))
    for sv in (Fr(1), Fr(3, 4), Fr(-5, 8)):    # conjugation rule (point 3)
        assert comp(comp(f, (0, sv)), inverse(f)) == (0, Fr(2) ** f[0] * sv)
for k in range(-5, 6):                         # a^k b a^-k is translation by 2^k (point 1)
    assert comp(comp(power(a, k), b), power(a, -k)) == (0, Fr(2) ** k)
# point 4, window test: for m odd, the dyadic rationals c/2^n lying in m.Z[1/2] are those with m | c
for m in range(1, 16, 2):
    for n in range(0, 7):
        for c in range(-60, 61):
            x = Fr(c, 2 ** n)
            in_mR = (x / m).denominator & ((x / m).denominator - 1) == 0   # denominator a power of 2
            assert in_mR == (c % m == 0)
    for n_ in range(1, 16, 2):                 # mR inside nR iff n | m, tested on the generator m
        gen_in = (Fr(m, n_).denominator & (Fr(m, n_).denominator - 1)) == 0
        assert gen_in == (m % n_ == 0)
done("grp.series.eg-two-generator-group-of-maps-of-q (rules on samples; point 4 in a window)")


# --- x.grp.series.chain-conditions.12 ---------------------------------------------------
assert comp(comp(inverse(a), b), a) == (0, Fr(1, 2))
assert comp(comp(comp(b, a), inverse(b)), inverse(a)) == (0, Fr(-1))
ab = comp(a, b)
assert ab == (1, Fr(2)) and power(ab, 2) == (2, Fr(6)) and power(ab, 3) == (3, Fr(14))
for x in points:
    assert apply(power(ab, 3), x) == 8 * x + 14
assert divisors(45) == [1, 3, 5, 9, 15, 45] and all(d % 2 == 1 for d in divisors(45))
assert longest_divisor_chain(45) == 4
# index of 45R in R: reduce c/2^n to the residue c * (2^n)^-1 mod 45; the map is well defined on
# R/45R, and it takes exactly 45 values, each already on integers
residues = set()
for n in range(0, 8):
    u = pow(2 ** n, -1, 45)
    for c in range(-200, 201):
        res = (c * u) % 45
        residues.add(res)
        diff = Fr(c, 2 ** n) - res                # c/2^n - res lies in 45R
        q = diff / 45
        assert q.denominator & (q.denominator - 1) == 0
assert residues == set(range(45))
for c in range(0, 45):                            # distinct integers 0..44 are distinct mod 45R
    for c2 in range(c + 1, 45):
        q = Fr(c2 - c, 45)
        assert q.denominator & (q.denominator - 1) != 0
done("x.grp.series.chain-conditions.12")


# --- FAlt(N): the elements t_k and the shift (finite windows) ----------------------------
n16 = 16
ts = [cyc(n16, (4 * k - 3, 4 * k - 2), (4 * k - 1, 4 * k)) for k in range(1, 5)]
assert all(is_even(t) and mul(t, t) == tuple(range(n16)) for t in ts)
assert all(mul(x, y) == mul(y, x) for x in ts for y in ts)
for k in range(1, 5):
    assert len(generate(ts[:k], n16)) == 2 ** k
    if k < 4:                                    # t_k is not in <t_{k+1}, ...> (within the window)
        assert ts[k - 1] not in generate(ts[k:], n16)
done("grp.series.eg-chain-conditions-in-the-finitary-alternating-group (window t_1..t_4)")


def shift(p):
    """sigma on {1..n} goes to the permutation of {1..n+1} fixing 1 with (n+1) -> sigma(n)+1."""
    return (0,) + tuple(x + 1 for x in p)


A5 = frozenset(p for p in permutations(range(5)) if is_even(p))
A6 = frozenset(p for p in permutations(range(6)) if is_even(p))
img = {shift(p) for p in A5}
assert len(A5) == 60 and len(img) == 60 and img <= A6
assert all(shift(mul(p, q)) == mul(shift(p), shift(q)) for p in list(A5)[:20] for q in A5)
assert img == {p for p in A6 if p[0] == 0}
assert cyc(6, (1, 2, 3)) in A6 and cyc(6, (1, 2, 3)) not in img
done("grp.series.false-injective-endomorphism-is-surjective-under-min-sn (A5 into A6 only)")


# --- endomorphisms of finite groups (instances only) -------------------------------------

def endomorphisms(G, gens, n):
    """All homomorphisms G -> G, found by trying images of the generators."""
    G = list(G)
    e = tuple(range(n))
    # express each element as a word in the generators by breadth-first search
    word = {e: ()}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for i, g in enumerate(gens):
                y = mul(g, x)
                if y not in word:
                    word[y] = (i,) + word[x]
                    new.append(y)
        frontier = new
    out = []
    for images in product(G, repeat=len(gens)):
        f = {}
        for x in G:
            y = e
            for i in reversed(word[x]):
                y = mul(images[i], y)
            f[x] = y
        if all(f[mul(x, y)] == mul(f[x], f[y]) for x in G for y in G):
            out.append(f)
    return out


C12 = generate([cyc(12, tuple(range(1, 13)))], 12)
S3 = generate([cyc(3, (1, 2, 3)), cyc(3, (1, 2))], 3)
counts = []
for G, gens, n in ((C12, [cyc(12, tuple(range(1, 13)))], 12), (V4, [a_, b_], 4),
                   (S3, [cyc(3, (1, 2, 3)), cyc(3, (1, 2))], 3)):
    e = tuple(range(n))
    ends = endomorphisms(G, gens, n)
    counts.append(len(ends))
    for f in ends:
        injective = len(set(f.values())) == len(G)
        surjective = set(f.values()) == set(G)
        assert injective == surjective
        fk = {x: x for x in G}
        prev_ker, prev_im = None, None
        for _ in range(5):
            ker = frozenset(x for x in G if fk[x] == e)
            im = frozenset(fk.values())
            if prev_ker is not None:
                assert prev_ker <= ker and im <= prev_im
            prev_ker, prev_im = ker, im
            fk = {x: f[fk[x]] for x in G}
assert counts == [12, 16, 10]
done("grp.series.endomorphisms-under-chain-conditions (finite instances only: C12, V4, S3)")


# --- x.grp.series.chain-conditions.15 (instances) ----------------------------------------
for n in range(1, 61):
    ds = divisors(n)
    # subgroup of order d of Z/n is generated by n/d; H_d <= H_d' iff d | d'
    H = {d: frozenset((k * (n // d)) % n for k in range(d)) for d in ds}
    assert len(set(H.values())) == len(ds)
    all_subs = {frozenset((k * x) % n for k in range(n)) for x in range(n)}
    assert all_subs == set(H.values())
    for d in ds:
        for d2 in ds:
            assert (H[d] <= H[d2]) == (d2 % d == 0)
            assert (H[d] <= H[d2]) == (H[n // d2] <= H[n // d])     # d -> n/d reverses inclusion
N = 360
cyc_subs = {frozenset((k * Fr(x, N)) % 1 for k in range(N)) for x in range(N)}
assert sorted(len(F) for F in cyc_subs) == divisors(N)             # one subgroup of each order
for F in cyc_subs:
    m = len(F)
    assert F == frozenset(Fr(a_i, m) for a_i in range(m))           # F_m = <1/m> = {x : m x = 0}
done("x.grp.series.chain-conditions.15 (a) for n <= 60, (b) inside (1/360)Z/Z")


# --- x.grp.series.chain-conditions.16, finite analogue only ------------------------------
def invariant_subspaces_generated(n):
    """Spans of orbits of single even-weight vectors of F_2^n under A_n, as sets of bitmasks."""
    An = [p for p in permutations(range(n)) if is_even(p)]
    gens3 = [p for p in An if sum(1 for i in range(n) if p[i] != i) == 3]   # 3-cycles generate A_n

    def act(p, v):
        w = 0
        for i in range(n):
            if v >> i & 1:
                w |= 1 << p[i]
        return w

    even = [v for v in range(1 << n) if bin(v).count("1") % 2 == 0]
    found = set()
    for v in even:
        if v == 0:
            continue
        span = {0}
        orbit = {v}
        frontier = [v]
        while frontier:
            new = []
            for x in frontier:
                for p in gens3:
                    y = act(p, x)
                    if y not in orbit:
                        orbit.add(y)
                        new.append(y)
            frontier = new
        for x in orbit:
            if x not in span:
                span |= {y ^ x for y in span}
        found.add(frozenset(span))
    return found, frozenset(even)


for n in (5, 6, 7):
    found, E = invariant_subspaces_generated(n)
    ones = (1 << n) - 1
    if n % 2 == 1:
        assert found == {E}
    else:
        assert found == {E, frozenset([0, ones])}
done("x.grp.series.chain-conditions.16 (finite analogue only: n = 5, 6, 7)")

print("all checks passed")
