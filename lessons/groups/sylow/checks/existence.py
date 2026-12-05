"""Checks of the concrete claims in 02-existence.md.

Run from the cluster directory: python3 checks/existence.py
Plain Python; no sympy is needed. Points are numbered from 0 here, from 1 in the lesson.

Every group is a set of permutations, each stored as a tuple (its array form), and the
product is built here so that it agrees with the lesson: (ab)(i) = a(b(i)), apply b first.
Subsets of a group are frozensets; a group translates a subset S to gS = {gs : s in S}.
Subgroups are found by brute force: join cyclic subgroups until nothing new appears.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd


def done(unit, what="ok"):
    print(what, unit)


# --- permutations ---------------------------------------------------------------------
def mul(a, b):
    """The lesson's product ab: apply b first, then a."""
    return tuple(a[i] for i in b)


def inv(a):
    out = [0] * len(a)
    for i, ai in enumerate(a):
        out[ai] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def cyc(n, *cycles):
    """The permutation of 1..n with the given cycles (points numbered from 1)."""
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def closure(gens, n):
    e = ident(n)
    seen, frontier = {e}, [e]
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


def order(g):
    e, x, k = ident(len(g)), g, 1
    while x != e:
        x, k = mul(g, x), k + 1
    return k


def subgroups(G, n):
    cyclics = {closure([g], n) for g in G}
    subs, frontier = set(cyclics), set(cyclics)
    while frontier:
        new = set()
        for H in frontier:
            for C in cyclics:
                if not C <= H:
                    K = closure(list(H | C), n)
                    if K not in subs:
                        new.add(K)
        subs |= new
        frontier = new
    return subs


def conj(g, H):
    return frozenset(mul(mul(g, h), inv(g)) for h in H)


def is_normal(H, G):
    return all(conj(g, H) == H for g in G)


def translate(g, S):
    return frozenset(mul(g, s) for s in S)


def left_cosets(G, K):
    return {frozenset(mul(g, k) for k in K) for g in G}


def subset_orbits(G, k):
    """Orbits of G on its k-subsets under left translation: list of (orbit, stabiliser)."""
    seen, out = set(), []
    for S in combinations(sorted(G), k):
        S = frozenset(S)
        if S in seen:
            continue
        orbit = {translate(g, S) for g in G}
        seen |= orbit
        stab = frozenset(g for g in G if translate(g, S) == S)
        out.append((orbit, stab))
    return out


def size_census(orbs):
    return Counter((len(o), len(st)) for o, st in orbs)


def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def is_prime(x):
    return x > 1 and all(x % d for d in range(2, int(x ** 0.5) + 1))


def is_prime_power(x):
    return x > 1 and any(is_prime(p) and x == p ** vp(x, p) for p in range(2, x + 1))


# --- the groups used --------------------------------------------------------------------
S3 = closure([cyc(3, (1, 2)), cyc(3, (1, 2, 3))], 3)
A3 = closure([cyc(3, (1, 2, 3))], 3)
C6 = closure([cyc(6, (1, 2, 3, 4, 5, 6))], 6)
a6 = cyc(6, (1, 2, 3, 4, 5, 6))
A4 = closure([cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))], 4)
V4in4 = closure([cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))], 4)
S4 = closure([cyc(4, (1, 2)), cyc(4, (1, 2, 3, 4))], 4)
D4 = closure([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))], 4)           # symmetries of a square
r6, s6 = cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))
D6 = closure([r6, s6], 6)                                         # order 12
C2cubed = closure([cyc(6, (1, 2)), cyc(6, (3, 4)), cyc(6, (5, 6))], 6)
assert (len(S3), len(C6), len(A4), len(S4), len(D4), len(D6), len(C2cubed)) == (6, 6, 12, 24, 8, 12, 8)

T12, T13, T23 = cyc(3, (1, 2)), cyc(3, (1, 3)), cyc(3, (2, 3))
C123, C132 = cyc(3, (1, 2, 3)), cyc(3, (1, 3, 2))
e3 = ident(3)

# --- groups of order at most 5 are abelian (by enumerating every group table) --------------
def group_tables(n):
    """All multiplication tables on 0..n-1 with identity 0 that define a group."""
    tables = []
    t = [[None] * n for _ in range(n)]
    for i in range(n):
        t[0][i] = i
        t[i][0] = i
    cells = [(i, j) for i in range(1, n) for j in range(1, n)]

    def ok(i, j, v):
        return all(t[i][k] != v for k in range(n) if k != j) and all(t[k][j] != v for k in range(n) if k != i)

    def fill(c):
        if c == len(cells):
            if all(t[t[a][b]][x] == t[a][t[b][x]] for a in range(n) for b in range(n) for x in range(n)):
                tables.append([row[:] for row in t])
            return
        i, j = cells[c]
        for v in range(n):
            if ok(i, j, v):
                t[i][j] = v
                fill(c + 1)
                t[i][j] = None

    fill(0)
    return tables


for n in range(1, 6):
    tabs = group_tables(n)
    assert tabs, n
    assert all(tb[a][b] == tb[b][a] for tb in tabs for a in range(n) for b in range(n)), n
SMALL_ABELIAN = True   # every group of order 1, 2, 3, 4 or 5 is abelian

# --- pair --------------------------------------------------------------------------------
u = "grp.sylow.pair-subsets-of-s3-and-c6"
assert comb(6, 3) == 20 and comb(6, 2) == 15
orbs = subset_orbits(S3, 3)
assert size_census(orbs) == Counter({(6, 1): 3, (2, 3): 1}), u
small = [(o, st) for o, st in orbs if len(o) == 2][0]
assert small[1] == A3 and small[0] == {A3, frozenset([T12, T13, T23])}, u
assert 20 % 3 == 2 and 20 == 2 + 3 * 6, u
# a 3-subset fixed by a transposition is impossible; one fixed by a 3-cycle is a right coset of A3
for S in combinations(sorted(S3), 3):
    S = frozenset(S)
    assert all(translate(t, S) != S for t in (T12, T13, T23)), u
    if translate(C123, S) == S:
        assert S in (A3, frozenset([T12, T13, T23])), u
orbs = subset_orbits(C6, 2)
assert size_census(orbs) == Counter({(6, 1): 2, (3, 2): 1}), u
a3 = mul(a6, mul(a6, a6))
Z2 = frozenset([ident(6), a3])
small = [(o, st) for o, st in orbs if len(o) == 3][0]
assert small[1] == Z2 and small[0] == left_cosets(C6, Z2), u
assert 15 % 2 == 1 and 15 == 3 + 2 * 6, u
done(u)

# --- the lemma on the stabiliser of a subset, on all small subsets (instances only) ------
u = "grp.sylow.stabiliser-of-a-subset"
for G, n in ((S3, 3), (A4, 4), (C6, 6)):
    for k in range(1, 5):
        for orbit, H in subset_orbits(G, k):
            S = next(iter(orbit))
            H = frozenset(g for g in G if translate(g, S) == S)
            assert k % len(H) == 0, u
            for s in S:
                assert frozenset(mul(h, s) for h in H) <= S, u
            if len(H) == k:
                s = next(iter(S))
                K = conj(inv(s), H)
                assert S == frozenset(mul(h, s) for h in H) == frozenset(mul(s, x) for x in K), u
                assert orbit == left_cosets(G, K), u
                assert [T for T in orbit if ident(n) in T] == [K], u
done(u, "instances")

# --- the binomial congruence (instances only) ----------------------------------------------
u = "grp.sylow.binomial-congruence"
for p in (2, 3, 5, 7):
    for n in range(0, 4):
        for m in range(1, 16):
            for k in range(0, n + 1):
                N = p ** n * m
                assert (comb(N, p ** k) - p ** (n - k) * m) % p ** (n - k + 1) == 0, (u, p, n, m, k)
                if m % p:
                    assert vp(comb(N, p ** k), p) == n - k, u
# the same congruence read off the orbits of a cyclic group, for a few orders
for N, p in ((6, 2), (6, 3), (12, 2), (8, 2), (9, 3), (10, 5)):
    n = vp(N, p)
    m = N // p ** n
    C = closure([tuple((i + 1) % N for i in range(N))], N)
    for k in range(0, n + 1):
        orbs = subset_orbits(C, p ** k)
        good = [o for o, st in orbs if len(st) == p ** k]
        assert len(good) == 1 and len(good[0]) == p ** (n - k) * m, u
        assert all(len(o) % p ** (n - k + 1) == 0 for o, st in orbs if len(st) < p ** k), u
done(u, "instances")

u = "grp.sylow.binomial-congruence.proof-freshman-power"
def polypow_mod(base, e, p):
    out = [1]
    for _ in range(e):
        new = [0] * (len(out) + len(base) - 1)
        for i, x in enumerate(out):
            for j, y in enumerate(base):
                new[i + j] = (new[i + j] + x * y) % p
        out = new
    return out
for p in (2, 3, 5):
    assert all(comb(p, i) % p == 0 for i in range(1, p)), u
    for n in range(0, 3):
        for m in range(1, 5):
            q = p ** n
            left = polypow_mod([1, 1], q * m, p)
            right = polypow_mod([1] + [0] * (q - 1) + [1], m, p)
            right += [0] * (len(left) - len(right))
            assert left == right and left[q] == m % p, u
done(u, "instances")

# --- worked examples ----------------------------------------------------------------------
u = "grp.sylow.eg-subsets-of-s4"
assert comb(24, 3) == 2024 and 2024 % 3 == 2 and 8 % 3 == 2
orbs = subset_orbits(S4, 3)
assert size_census(orbs) == Counter({(24, 1): 83, (8, 3): 4}), u
subs3 = [H for H in subgroups(S4, 4) if len(H) == 3]
assert len(subs3) == 4, u
good = [o for o, st in orbs if len(st) == 3]
assert sorted(map(len, good)) == [8] * 4, u
for o in good:
    inside = [T for T in o if ident(4) in T]
    assert len(inside) == 1 and inside[0] in subs3 and o == left_cosets(S4, inside[0]), u
assert {[T for T in o if ident(4) in T][0] for o in good} == set(subs3), u
assert 4 * 8 + 83 * 24 == 2024, u
# each subgroup of order 3 has 8 right cosets; the 32 right cosets are the 32 left cosets of the four
def right_cosets(G, K):
    return {frozenset(mul(k, g) for k in K) for g in G}
allright = set().union(*(right_cosets(S4, K) for K in subs3))
assert all(len(right_cosets(S4, K)) == 8 for K in subs3) and len(allright) == 32, u
assert allright == set().union(*(left_cosets(S4, K) for K in subs3)), u
# the right coset Hs lies in the orbit of left cosets of s^-1 H s; two right cosets of H per orbit
for Hh in subs3:
    for s_ in S4:
        Hs = frozenset(mul(h, s_) for h in Hh)
        K = conj(inv(s_), Hh)                                   # s^-1 H s
        assert Hs == frozenset(mul(s_, k) for k in K) and Hs in left_cosets(S4, K), u
        assert [o for o in good if Hs in o] == [o for o in good if K in o], u
    rc = right_cosets(S4, Hh)
    assert sorted(len(rc & o) for o in good) == [2, 2, 2, 2], u
done(u)

u = "grp.sylow.eg-class-equation-steps"
def classes(G):
    seen, out = set(), []
    for x in sorted(G):
        if x in seen:
            continue
        cl = frozenset(mul(mul(g, x), inv(g)) for g in G)
        seen |= cl
        out.append(cl)
    return out
def centraliser(G, x):
    return frozenset(g for g in G if mul(g, x) == mul(x, g))
assert sorted(map(len, classes(A4))) == [1, 3, 4, 4], u
dt, c3 = cyc(4, (1, 2), (3, 4)), cyc(4, (1, 2, 3))
assert len([cl for cl in classes(A4) if dt in cl][0]) == 3 and centraliser(A4, dt) == V4in4, u
assert len([cl for cl in classes(A4) if c3 in cl][0]) == 4 and centraliser(A4, c3) == closure([c3], 4), u
assert 12 // 3 == 4 and 12 // 4 == 3
# D4 x C3 on the points 1..4 and 5..7
r, s, c = cyc(7, (1, 2, 3, 4)), cyc(7, (1, 3)), cyc(7, (5, 6, 7))
G = closure([r, s, c], 7)
D4part = closure([r, s], 7)
assert len(G) == 24, u
Z = frozenset(z for z in G if all(mul(z, g) == mul(g, z) for g in G))
r2 = mul(r, r)
assert Z == closure([r2, c], 7) and len(Z) == 6, u
cls = classes(G)
assert len(cls) == 15 and sorted(len(cl) for cl in cls if len(cl) > 1) == [2] * 9, u
assert all(len(cl) == 1 for cl in cls if next(iter(cl)) in Z) and sum(1 for cl in cls if len(cl) == 1) == 6, u
Zr = closure([r2], 7)
cosets = left_cosets(G, Zr)
assert len(cosets) == 12, u
# the quotient is abelian; its elements of 2-power order form a subgroup of order 4
def coset_of(g):
    return frozenset(mul(g, z) for z in Zr)
def coset_mul(A, B):
    return coset_of(mul(next(iter(A)), next(iter(B))))
assert all(coset_mul(A, B) == coset_mul(B, A) for A in cosets for B in cosets), u
def coset_order(A):
    k, X = 1, A
    while X != Zr:
        X, k = coset_mul(A, X), k + 1
    return k
two = [A for A in cosets if coset_order(A) in (1, 2, 4)]
assert len(two) == 4, u
assert frozenset().union(*two) == D4part and len(D4part) == 8, u
done(u)

u = "grp.sylow.eg-descent-in-s4"
P = D4
assert P == frozenset([ident(4), cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4, 3, 2)),
                       cyc(4, (1, 3)), cyc(4, (2, 4)), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 4), (2, 3))]), u
H = closure([cyc(4, (1, 2)), cyc(4, (3, 4))], 4)
assert len(H) == 4 and H & P == frozenset([ident(4), cyc(4, (1, 2), (3, 4))]), u
X = left_cosets(S4, P)
assert len(X) == 3, u
hx = {}
for C in X:
    hx[C] = frozenset(frozenset(mul(h, x) for x in C) for h in H)
assert sorted(len(o) for o in set(hx.values())) == [1, 2], u
g = cyc(4, (2, 3))
gP = frozenset(mul(g, x) for x in P)
assert len(hx[gP]) == 1, u
Pg = conj(g, P)
assert H <= Pg and Pg == closure([cyc(4, (1, 3, 2, 4)), cyc(4, (1, 2))], 4), u
for C in X:
    if len(hx[C]) == 2:
        x = next(iter(C))
        assert len(H & conj(x, P)) == 2, u
done(u)

# --- false statements --------------------------------------------------------------------
u = "grp.sylow.false-element-of-full-p-power-order"
V4 = closure([cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))], 4)
assert len(V4) == 4 and max(order(x) for x in V4) == 2, u
assert sorted(Counter(order(x) for x in A4).items()) == [(1, 1), (2, 3), (3, 8)], u
assert all(not any(x % (p * p) == 0 for p in range(2, x + 1) if is_prime(p)) for x in (1, 2, 3)), u
assert [x for x in range(1, 12) if any(is_prime(p) and x % (p * p) == 0 for p in range(2, 12))
        and not is_prime_power(x)] == [], u
assert max(order(x) for x in D6 if order(x) in (1, 2, 4)) == 2, u
done(u)

u = "grp.sylow.false-stabilised-subset-is-a-subgroup"
S = frozenset([T13, C132])
assert mul(T12, T13) == C132, u
stab = frozenset(g for g in S3 if translate(g, S) == S)
assert stab == frozenset([e3, T12]), u
assert e3 not in S, u
assert {translate(g, S) for g in S3} == left_cosets(S3, frozenset([e3, T23])), u
assert conj(inv(T13), stab) == frozenset([e3, T23]), u
assert [x for x in range(2, 6) if not is_prime_power(x)] == [], u
done(u)

u = "grp.sylow.false-one-orbit-of-size-prime-to-p"
orbs = subset_orbits(S3, 2)
assert size_census(orbs) == Counter({(3, 2): 3, (6, 1): 1}), u
subs2 = [Hh for Hh in subgroups(S3, 3) if len(Hh) == 2]
assert len(subs2) == 3, u
assert {[T for T in o if e3 in T][0] for o, st in orbs if len(o) == 3} == set(subs2), u
assert SMALL_ABELIAN
done(u)

u = "grp.sylow.false-normal-subgroup-of-each-p-power-order"
assert all(not is_normal(Hh, S3) for Hh in subs2), u
assert SMALL_ABELIAN
done(u)

u = "grp.sylow.false-binomial-congruence-for-any-modulus"
assert comb(12, 6) == 924 and 924 % 6 == 0 and 2 % 6 == 2, u
# every case with d not prime, n >= 1, m >= 1 and d^n m < 12 satisfies the congruence
# (n = 0 included: both sides are m)
cases = [(d, n, m) for d in range(2, 12) for n in range(0, 4) for m in range(1, 12)
         if not is_prime(d) and d ** n * m < 12]
assert [c for c in cases if c[1] >= 1] == [(4, 1, 1), (4, 1, 2), (6, 1, 1), (8, 1, 1), (9, 1, 1), (10, 1, 1)], u
assert all(m == comb(m, 1) for d, n, m in cases if n == 0), u
assert all((comb(d ** n * m, d ** n) - m) % d == 0 for d, n, m in cases), u
assert [(d, n, m) for d in range(2, 13) for n in range(0, 4) for m in range(1, 13)
        if not is_prime(d) and d ** n * m <= 12 and (comb(d ** n * m, d ** n) - m) % d] == [(6, 1, 2)], u
assert comb(8, 4) == 70 and 70 % 4 == 2, u
assert comb(6, 2) == 15 and 15 % 6 == 3, u
assert comb(4, 2) == 6 and 6 % 4 == 2, u
# d = 4: the congruence C(2a, 2b) = C(a, b) mod 4 and its iterate, as instances
assert all((comb(2 * a, 2 * b) - comb(a, b)) % 4 == 0 for a in range(0, 200) for b in range(0, a + 1)), u
assert all((comb(2 ** j * m, 2 ** j) - m) % 4 == 0 for j in range(0, 7) for m in range(1, 40)), u
assert all((comb(4 ** n * m, 4 ** n) - m) % 4 == 0 for n in range(0, 4) for m in range(1, 40)), u
# the polynomial identity: (1+x)^(2a) - (1+x^2)^a - 2a x (1+x^2)^(a-1) has coefficients divisible by 4,
# and the middle term has only odd powers of x
def poly_mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] += x * y
    return out
def poly_pow(f, e):
    out = [1]
    for _ in range(e):
        out = poly_mul(out, f)
    return out
for a in range(1, 30):
    left = poly_pow([1, 1], 2 * a)
    main = poly_pow([1, 0, 1], a)
    mid = [0] + [2 * a * c for c in poly_pow([1, 0, 1], a - 1)]
    assert all(c == 0 for i, c in enumerate(mid) if i % 2 == 0), u
    main += [0] * (len(left) - len(main))
    mid += [0] * (len(left) - len(mid))
    assert all((l - x - y) % 4 == 0 for l, x, y in zip(left, main, mid)), u
assert comb(16, 8) == 12870 and 12870 % 8 == 6 and (12870 - 2) % 8 != 0, u
assert not [Hh for Hh in subgroups(A4, 4) if len(Hh) == 6], u
assert sorted(12 // dv for dv in (1, 2, 3, 6)) == [2, 4, 6, 12], u
# the orbits of a cyclic group of order 12 on its 6-subsets: 924 = 2 + 4 + 3*6 + 75*12;
# the orbit of size 2 is the set of cosets of the subgroup of order 6 (the orbit Proof A
# sets apart), and the only other orbit whose size is not a multiple of 6 has size 4 and
# stabiliser of order 3
C12 = closure([tuple((i + 1) % 12 for i in range(12))], 12)
orbs12 = subset_orbits(C12, 6)
assert Counter(len(o) for o, st in orbs12) == Counter({12: 75, 6: 3, 4: 1, 2: 1}), u
assert sorted({len(st) for o, st in orbs12}) == [1, 2, 3, 6], u
Z6 = [Hh for Hh in subgroups(C12, 12) if len(Hh) == 6]
assert len(Z6) == 1, u
two = [(o, st) for o, st in orbs12 if len(o) == 2]
assert len(two) == 1 and two[0][1] == Z6[0] and set(two[0][0]) == left_cosets(C12, Z6[0]), u
assert sorted((len(o), len(st)) for o, st in orbs12 if len(o) % 6) == [(2, 6), (4, 3)], u
assert [len(st) for o, st in orbs12 if len(o) == 4] == [3], u
done(u)

# --- exercises -----------------------------------------------------------------------------
u = "x.grp.sylow.existence.01"
vals = [(12, 4, 2, 3), (18, 9, 3, 2), (20, 5, 5, 4), (24, 8, 2, 3), (12, 2, 2, 6)]
assert [comb(N, r) for N, r, p, m in vals] == [495, 48620, 15504, 735471, 66], u
assert [comb(N, r) % p for N, r, p, m in vals] == [1, 2, 4, 1, 0], u
assert all(comb(N, r) % p == m % p for N, r, p, m in vals), u
assert all(N == r * m for N, r, p, m in vals), u
done(u)

u = "x.grp.sylow.existence.02"
assert comb(6, 2) == 15 and 3 * 3 + 6 == 15
assert size_census(subset_orbits(S3, 2)) == Counter({(3, 2): 3, (6, 1): 1}), u
done(u)

u = "x.grp.sylow.existence.03"
P2 = frozenset([e3, T12])
H2 = frozenset([e3, T13])
assert H2 & P2 == frozenset([e3]), u
assert any(len(H2 & conj(g, P2)) == 2 for g in S3), u
assert H2 == conj(T23, P2), u
done(u)

u = "x.grp.sylow.existence.04"
assert 360 == 2 ** 3 * 3 ** 2 * 5
def lcm(a, b):
    return a * b // gcd(a, b)
cyclic_factors = (2, 2, 2, 3, 3, 5)
exponent = 1
for f in cyclic_factors:
    exponent = lcm(exponent, f)
assert exponent == 30 and all(30 % d for d in (4, 8, 9)), u
done(u)

u = "x.grp.sylow.existence.06"
orbs = subset_orbits(A4, 4)
assert comb(12, 4) == 495 and size_census(orbs) == Counter({(12, 1): 38, (6, 2): 6, (3, 4): 1}), u
assert [Hh for Hh in subgroups(A4, 4) if len(Hh) == 4] == [V4in4], u
inv2 = [x for x in A4 if order(x) == 2]
assert len(inv2) == 3 and not [x for x in A4 if order(x) == 4], u
for t in inv2:
    Ht = frozenset([ident(4), t])
    rc = {frozenset(mul(h, x) for h in Ht) for x in A4}
    assert len(rc) == 6, u
    unions = {A | B for A, B in combinations(rc, 2)}
    assert len(unions) == 15, u
    with_bigger = [Sx for Sx in unions if frozenset(g for g in A4 if translate(g, Sx) == Sx) != Ht]
    assert len(with_bigger) == 3 and set(with_bigger) == left_cosets(A4, V4in4), u
assert 495 - 3 - 36 == 456 == 38 * 12 and 36 == 6 * 6, u
done(u)

u = "x.grp.sylow.existence.07"
X2 = frozenset([e3, T12])
assert not is_normal(X2, S3), u
c1 = frozenset(mul(T13, x) for x in X2)
assert c1 == frozenset([T13, C123]), u
assert mul(T13, T13) == e3 and mul(C123, T13) == T23, u
assert T23 not in X2 and frozenset(mul(T23, x) for x in X2) != X2, u
done(u)

u = "x.grp.sylow.existence.10"
def mm(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) % 2 for j in range(3)) for i in range(3))
def det3(a):
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])) % 2
mats = [(v[0:3], v[3:6], v[6:9]) for v in product(range(2), repeat=9)]
GL = [A for A in mats if det3(A)]
I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
U = [A for A in GL if A[0][0] == A[1][1] == A[2][2] == 1 and A[1][0] == A[2][0] == A[2][1] == 0]
assert len(GL) == 168 == (8 - 1) * (8 - 2) * (8 - 4) == 2 ** 3 * 21 and len(U) == 8, u
def pmat(sg):
    """M e_i = e_{sigma(i)}: column i has its 1 in row sigma(i)."""
    return tuple(tuple(1 if sg[j] == i else 0 for j in range(3)) for i in range(3))
assert all(pmat(mul(x, y)) == mm(pmat(x), pmat(y)) for x in S3 for y in S3), u
Mimg = {pmat(x): x for x in S3}
assert [Mimg[A] for A in Mimg if A in U] == [e3], u
g = ((1, 0, 1), (1, 0, 0), (0, 1, 0))           # columns e1 + e2, e3, e1
gi = next(B for B in GL if mm(g, B) == I3)
assert mm(mm(gi, pmat(T12)), g) == ((1, 0, 1), (0, 1, 0), (0, 0, 1)), u
gUg = {mm(mm(g, x), gi) for x in U}
assert sorted(Mimg[A] for A in Mimg if A in gUg) == sorted([e3, T12]), u
cosU = {frozenset(mm(x, y) for y in U) for x in GL}
seen, sizes = set(), []
for Cc in cosU:
    if Cc in seen:
        continue
    orb = {frozenset(mm(h, x) for x in Cc) for h in Mimg}
    seen |= orb
    sizes.append(len(orb))
assert len(cosU) == 21 and sorted(sizes) == [3, 3, 3, 3, 3, 6], u
done(u)

u = "x.grp.sylow.existence.11"
assert 200 == 8 * 25
assert [d for d in (1, 2, 4, 8) if d % 5 == 1] == [1], u
assert lcm(lcm(8, 5), 5) == 40 and 40 % 25, u
# D_100: rotations r (order 100) and a reflection
n100 = 100
rr = tuple((i + 1) % n100 for i in range(n100))
ss = tuple((-i) % n100 for i in range(n100))
def power(x, k):
    y = ident(len(x))
    for _ in range(k):
        y = mul(x, y)
    return y
D100 = closure([rr, ss], n100)
assert len(D100) == 200, u
assert mul(mul(ss, rr), inv(ss)) == inv(rr), u
P8 = closure([power(rr, 25), ss], n100)
assert len(P8) == 8, u
assert conj(rr, P8) != P8 and mul(mul(rr, ss), inv(rr)) == mul(power(rr, 2), ss), u
assert mul(power(rr, 2), ss) not in P8, u
done(u)

u = "x.grp.sylow.existence.12"
subs4 = [Hh for Hh in subgroups(D6, 6) if len(Hh) == 4]
assert len(subs4) == 3, u
assert all(max(order(x) for x in Hh) == 2 and not is_normal(Hh, D6) for Hh in subs4), u
r3 = power(r6, 3)
expected = [frozenset([ident(6), r3, mul(power(r6, i), s6), mul(power(r6, i + 3), s6)]) for i in range(3)]
assert set(expected) == set(subs4), u
assert mul(mul(r6, s6), inv(r6)) == mul(power(r6, 2), s6), u
assert [d for d in (1, 3) if d % 2 == 1] == [1, 3] and 12 == 4 * 3, u
done(u)

u = "x.grp.sylow.existence.13"
S = frozenset([T13, C132])
assert translate(T12, S) == S and e3 not in S and T12 not in S, u
done(u)

u = "x.grp.sylow.existence.17"
for p in (2, 3, 5, 7):
    for n in range(0, 4):
        for m in range(1, 12):
            if m % p == 0:
                continue
            N = p ** n * m
            for k in range(0, n + 1):
                r = p ** k
                assert comb(N, r) * r == N * comb(N - 1, r - 1), u
                for i in range(1, r):
                    assert vp(N - i, p) == vp(i, p) < k <= n, u
                    v = vp(i, p)
                    ui, wi = i // p ** v, (N - i) // p ** v
                    assert wi % p == (-ui) % p, u
                assert comb(N - 1, r - 1) % p != 0, u
            assert comb(N - 1, p ** n - 1) % p == 1 % p, u
            assert (-1) ** (p ** n - 1) % p == 1 % p, u
done(u, "instances")

u = "x.grp.sylow.existence.18"
table = []
for name, G, p in (("S3", S3, 2), ("S3", S3, 3), ("C6", C6, 2), ("C6", C6, 3), ("A4", A4, 2),
                   ("A4", A4, 3), ("S4", S4, 3)):
    N = len(G)
    n = vp(N, p)
    orbs = subset_orbits(G, p ** n)
    good = [o for o, st in orbs if len(o) % p]
    deg = len(next(iter(G)))
    count = len([Hh for Hh in subgroups(G, deg) if len(Hh) == p ** n])
    assert len(good) == count and all(len(o) == N // p ** n for o in good), u
    assert (comb(N, p ** n) - count * (N // p ** n)) % p == 0 and count % p == 1, u
    table.append((name, p, len(good)))
assert size_census(subset_orbits(A4, 3)) == Counter({(4, 3): 4, (12, 1): 17}), u
assert size_census(subset_orbits(C6, 3)) == Counter({(2, 3): 1, (6, 1): 3}), u
assert table == [("S3", 2, 3), ("S3", 3, 1), ("C6", 2, 1), ("C6", 3, 1), ("A4", 2, 1), ("A4", 3, 4),
                 ("S4", 3, 4)], u
done(u)

u = "x.grp.sylow.existence.19"
for name, G, deg in (("S3", S3, 3), ("A4", A4, 4), ("S4", S4, 4), ("D4", D4, 4), ("D6", D6, 6),
                     ("C2^3", C2cubed, 6), ("C6", C6, 6)):
    cnt = Counter(len(Hh) for Hh in subgroups(G, deg))
    N = len(G)
    for p in (2, 3, 5):
        for k in range(1, vp(N, p) + 1):
            assert cnt[p ** k] % p == 1, (u, name, p, k)
cntS4 = Counter(len(Hh) for Hh in subgroups(S4, 4))
assert (cntS4[2], cntS4[4], cntS4[8], cntS4[3]) == (9, 7, 3, 4), u
done(u, "instances")

u = "x.grp.sylow.existence.20"
cnt = Counter(len(Hh) for Hh in subgroups(C2cubed, 6))
assert cnt[4] == 7 and cnt[2] == 7, u
assert Counter(len(Hh) for Hh in subgroups(S4, 4))[3] == 4 and Counter(len(Hh) for Hh in subgroups(A4, 4))[3] == 4, u
assert 6 % 2 == 0 and 2 % 3 == 2, u
done(u)
