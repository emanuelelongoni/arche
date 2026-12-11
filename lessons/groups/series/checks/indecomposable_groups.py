"""Checks of the concrete claims in 11-indecomposable-groups.md.

Run from the cluster directory: python3 checks/indecomposable_groups.py
Plain Python, no libraries beyond the standard one. Every finite group is held as the full
set of its elements, each a permutation written as a tuple p with p[i] the image of i.
Abstract groups (given by a multiplication rule) are turned into permutation groups by
letting them act on themselves by left multiplication.

The script decides decomposability by brute force: it lists every normal subgroup and then
every pair of normal subgroups H, K, both non-trivial, with H cap K = 1 and |H||K| = |G|.
Nothing here checks a statement about an infinite group.
"""
from itertools import product
from math import gcd


# --- permutation arithmetic ----------------------------------------------------------

def mul(p, q):
    """The product pq: apply q first, then p (the lesson's convention)."""
    return tuple(p[i] for i in q)


def inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def generate(gens, n):
    e = ident(n)
    seen = {e}
    frontier = [e]
    gens = list(gens)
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


def degree(G):
    return len(next(iter(G)))


def order(p):
    e = ident(len(p))
    k, x = 1, p
    while x != e:
        x = mul(p, x)
        k += 1
    return k


def regular(elements, op):
    """The left regular representation of an abstract finite group."""
    elements = list(elements)
    index = {x: i for i, x in enumerate(elements)}
    perms = {}
    for g in elements:
        perms[g] = tuple(index[op(g, x)] for x in elements)
    return perms


def direct_product(G, H):
    n, m = degree(G), degree(H)
    return frozenset(g + tuple(n + i for i in h) for g in G for h in H)


def embed_left(g, m):
    return g + tuple(len(g) + i for i in range(m))


def embed_right(h, n):
    return tuple(range(n)) + tuple(n + i for i in h)


# --- subgroups -----------------------------------------------------------------------

def normal_closure(G, xs):
    n = degree(G)
    conj = {mul(mul(g, x), inv(g)) for g in G for x in xs}
    return generate(conj, n)


def normal_subgroups(G):
    n = degree(G)
    e = ident(n)
    found = {frozenset([e]), G}
    for x in G:
        found.add(normal_closure(G, [x]))
    changed = True
    while changed:
        changed = False
        current = list(found)
        for i, A in enumerate(current):
            for B in current[i + 1:]:
                if A <= B or B <= A:
                    continue
                J = generate(A | B, n)
                if J not in found:
                    found.add(J)
                    changed = True
    return found


def is_normal(G, H):
    return all(mul(mul(g, h), inv(g)) in H for g in G for h in H)


def decompositions(G):
    """All unordered pairs {H, K} of non-trivial normal subgroups with H cap K = 1, |H||K| = |G|."""
    normals = [N for N in normal_subgroups(G) if 1 < len(N) < len(G)]
    out = []
    for i, H in enumerate(normals):
        for K in normals[i + 1:]:
            if len(H) * len(K) == len(G) and len(H & K) == 1:
                out.append((H, K))
    return out


def indecomposable(G):
    return len(G) > 1 and not decompositions(G)


def centre(G):
    return frozenset(z for z in G if all(mul(z, g) == mul(g, z) for g in G))


def derived(G):
    comms = {mul(mul(a, b), mul(inv(a), inv(b))) for a in G for b in G}
    return generate(comms, degree(G))


def is_abelian(G):
    return all(mul(a, b) == mul(b, a) for a in G for b in G)


def order_stats(G):
    stats = {}
    for g in G:
        k = order(g)
        stats[k] = stats.get(k, 0) + 1
    return tuple(sorted(stats.items()))


def involutions(G):
    return sum(1 for g in G if order(g) == 2)


def remak(G):
    """A list of indecomposable normal subgroups whose internal direct product is G."""
    if len(G) == 1:
        return []
    d = decompositions(G)
    if not d:
        return [G]
    H, K = d[0]
    return remak(H) + remak(K)


def centraliser(G, H):
    return frozenset(g for g in G if all(mul(g, h) == mul(h, g) for h in H))


# --- the standard groups -------------------------------------------------------------

def cyclic(n):
    g = tuple((i + 1) % n for i in range(n))
    return generate([g], n), g


def dihedral(n):
    """D_n of order 2n on the n corners; r is the rotation, s the reflection i -> -i."""
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return generate([r, s], n), r, s


def symmetric(n):
    gens = [tuple([1, 0] + list(range(2, n))), tuple(list(range(1, n)) + [0])]
    return generate(gens, n)


def sign(p):
    seen, s = set(), 1
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            if length % 2 == 0:
                s = -s
    return s


def alternating(n):
    return frozenset(p for p in symmetric(n) if sign(p) == 1)


def semidirect_cyclic(m, k, u):
    """C_m x| C_k with the generator of C_k acting on C_m as multiplication by u (u^k = 1 mod m).

    Elements are pairs (i, j); (i, j)(i', j') = (i + u^j i', j + j').
    Returns the regular representation and the dictionary pair -> permutation.
    """
    assert pow(u, k, m) == 1 % m
    elements = [(i, j) for i in range(m) for j in range(k)]

    def op(x, y):
        return ((x[0] + pow(u, x[1], m) * y[0]) % m, (x[1] + y[1]) % k)

    perms = regular(elements, op)
    return frozenset(perms.values()), perms


def quaternion():
    """Q_8 as 2 x 2 complex matrices, entries held as Gaussian integers (re, im)."""
    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def mmul(A, B):
        return tuple(tuple(cadd(cmul(A[i][0], B[0][j]), cmul(A[i][1], B[1][j])) for j in range(2))
                     for i in range(2))

    one, zero, i_, m1, mi = (1, 0), (0, 0), (0, 1), (-1, 0), (0, -1)
    I = ((one, zero), (zero, one))
    A = ((i_, zero), (zero, mi))
    B = ((zero, one), (m1, zero))
    elems = {I}
    frontier = [I]
    while frontier:
        new = []
        for X in frontier:
            for Y in (A, B):
                Z = mmul(Y, X)
                if Z not in elems:
                    elems.add(Z)
                    new.append(Z)
        frontier = new
    perms = regular(sorted(elems), mmul)
    return frozenset(perms.values()), perms[A], perms[B]


def done(unit):
    print("ok", unit)


C = {n: cyclic(n)[0] for n in range(1, 65)}
V4 = direct_product(C[2], C[2])
S3, S4, S5 = symmetric(3), symmetric(4), symmetric(5)
A4 = alternating(4)
Q8, qa, qb = quaternion()
assert len(Q8) == 8 and not is_abelian(Q8) and involutions(Q8) == 1
DIC3, dic3 = semidirect_cyclic(3, 4, 2)
assert len(DIC3) == 12 and order_stats(DIC3) == ((1, 1), (2, 1), (3, 2), (4, 6), (6, 2))
D = {n: dihedral(n) for n in range(3, 15)}


# --- grp.series.pair-two-groups-that-split-and-two-that-do-not -----------------------
G6, g6 = cyclic(6)
z = mul(g6, mul(g6, g6))
H = generate([mul(g6, g6)], 6)
assert len(H) == 3 and z not in H and (H, generate([z], 6)) in decompositions(G6) + [
    (k, h) for h, k in decompositions(G6)]
G, r, s = D[6]
r2, r3 = mul(r, r), mul(r, mul(r, r))
H = generate([r2, s], 6)
assert len(H) == 6 and r3 not in H and is_normal(G, H) and r3 in centre(G)
assert not is_abelian(H)                       # H is a copy of S_3
G4, g4 = cyclic(4)
proper = [N for N in normal_subgroups(G4) if 1 < len(N) < 4]
assert proper == [generate([mul(g4, g4)], 4)]  # one proper non-trivial subgroup
G, r, s = D[4]
r2 = mul(r, r)
assert all(r2 in N for N in normal_subgroups(G) if len(N) > 1)
assert sorted(len(N) for N in normal_subgroups(G)) == [1, 2, 4, 4, 4, 8]
assert indecomposable(G4) and indecomposable(G)
done("grp.series.pair-two-groups-that-split-and-two-that-do-not")


# --- grp.series.indecomposable-cyclic-groups (instances n <= 64) ---------------------
def is_prime_power(n):
    if n < 2:
        return False
    p = next(d for d in range(2, n + 1) if n % d == 0)
    while n % p == 0:
        n //= p
    return n == 1


for n in range(1, 65):
    assert indecomposable(C[n]) == is_prime_power(n), n
# the Remak decomposition of a cyclic group is unique as a set of subgroups: n <= 64
for n in range(2, 65):
    parts = sorted(len(X) for X in remak(C[n]))
    expected = []
    m, p = n, 2
    while m > 1:
        if m % p == 0:
            q = 1
            while m % p == 0:
                m //= p
                q *= p
            expected.append(q)
        p += 1
    assert parts == sorted(expected), n
print("ok grp.series.indecomposable-cyclic-groups (finite part, orders 1 to 64; Z, Q and the Pruefer groups not checked)")


# --- grp.series.decomposition-of-dihedral-groups -------------------------------------
for n in range(3, 15):
    G, r, s = D[n]
    assert len(G) == 2 * n
    dec = decompositions(G)
    assert bool(dec) == (n % 4 == 2), n
    Z, Gd = centre(G), derived(G)
    assert len(Z) == (2 if n % 2 == 0 else 1)
    assert Gd == generate([mul(r, r)], n) and len(G) // len(Gd) == (4 if n % 2 == 0 else 2)
    if n % 4 == 2:
        m = n // 2
        rm = r
        for _ in range(m - 1):
            rm = mul(r, rm)
        K = generate([rm], n)
        H0 = generate([mul(r, r), s], n)
        H1 = generate([mul(r, r), mul(s, r)], n)
        assert K == Z
        assert {frozenset(pair) for pair in dec} == {frozenset([H0, K]), frozenset([H1, K])}
        for Hj in (H0, H1):
            assert order_stats(Hj) == order_stats(D[m][0]) and indecomposable(Hj)
assert all(indecomposable(X) for X in (S3, S4, S5, Q8, A4, D[4][0], D[5][0]))
# each of these has a non-trivial normal subgroup inside every non-trivial normal subgroup
for X, size in ((S3, 3), (S4, 4), (S5, 60), (Q8, 2), (A4, 4), (D[4][0], 2), (D[8][0], 2)):
    nontrivial = [N for N in normal_subgroups(X) if len(N) > 1]
    M = min(nontrivial, key=len)
    assert len(M) == size and all(M <= N for N in nontrivial)
print("ok grp.series.decomposition-of-dihedral-groups (instances: D_n for n from 3 to 14; S_3, S_4, S_5, Q_8, A_4)")
done("grp.series.false-dihedral-groups-are-indecomposable")


# --- grp.series.eg-remak-decompositions-of-small-groups ------------------------------
assert sorted(len(X) for X in remak(C[12])) == [3, 4]
C2C4 = direct_product(C[2], C[4])
assert indecomposable(C[2]) and indecomposable(C[4])
assert sorted(len(X) for X in remak(C2C4)) == [2, 4]
parts = remak(D[6][0])
assert sorted(len(X) for X in parts) == [2, 6] and not is_abelian(max(parts, key=len))
S3S3 = direct_product(S3, S3)
dec = decompositions(S3S3)
assert len(dec) == 1 and sorted(len(X) for X in dec[0]) == [6, 6]
assert all(indecomposable(X) for X in dec[0])
C6S3 = direct_product(C[6], S3)
parts = remak(C6S3)
assert sorted(len(X) for X in parts) == [2, 3, 6]
assert [is_abelian(X) for X in sorted(parts, key=len)] == [True, True, False]
# a second copy of S_3 complementing C_6 x 1: the graph of the sign into the subgroup of order 2
c6 = cyclic(6)[1]
c3 = mul(c6, mul(c6, c6))                      # the element of order 2 of C_6
twisted = frozenset(
    (embed_left(c3, 3) if sign(p) == -1 else ident(9))[:6] + embed_right(p, 6)[6:] for p in S3)
left = frozenset(embed_left(g, 3) for g in C[6])
straight = frozenset(embed_right(p, 6) for p in S3)
assert twisted != straight and len(twisted) == 6 and generate(twisted, 9) == twisted
assert is_normal(C6S3, twisted) and len(twisted & left) == 1 and not is_abelian(twisted)
done("grp.series.eg-remak-decompositions-of-small-groups")


# --- grp.series.eg-decomposable-in-more-than-one-way ---------------------------------
assert len(decompositions(V4)) == 3
assert len(decompositions(C2C4)) == 4
assert all(sorted(len(X) for X in pair) == [2, 4] for pair in decompositions(C2C4))
assert len(decompositions(D[6][0])) == 2
done("grp.series.eg-decomposable-in-more-than-one-way")


# --- endomorphisms -------------------------------------------------------------------
def endomorphisms(G, gens):
    """Every homomorphism G -> G, as a dictionary; gens must generate G."""
    n = degree(G)
    e = ident(n)
    words = {e: ()}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for i, g in enumerate(gens):
                y = mul(g, x)
                if y not in words:
                    words[y] = (i,) + words[x]
                    new.append(y)
        frontier = new
    assert len(words) == len(G)
    out = []
    Gl = list(G)
    for images in product(Gl, repeat=len(gens)):
        f = {}
        for x, w in words.items():
            y = e
            for i in reversed(w):
                y = mul(images[i], y)
            f[x] = y
        if all(f[mul(a, b)] == mul(f[a], f[b]) for a in Gl for b in Gl):
            out.append(f)
    return out


def idempotent(f):
    return all(f[f[x]] == f[x] for x in f)


def normal_endo(G, f):
    return all(f[mul(mul(g, x), inv(g))] == mul(mul(g, f[x]), inv(g)) for g in G for x in G)


def image(f):
    return frozenset(f.values())


def kernel(f, n):
    return frozenset(x for x in f if f[x] == ident(n))


def check_idempotents(G, gens, n_endo, n_idem, n_normal_idem):
    n = degree(G)
    endos = endomorphisms(G, gens)
    idem = [f for f in endos if idempotent(f)]
    normal = [f for f in idem if normal_endo(G, f)]
    assert (len(endos), len(idem), len(normal)) == (n_endo, n_idem, n_normal_idem)
    # grp.series.direct-factors-and-idempotents, on this group:
    # normal idempotents <-> ordered pairs (H, K) with G = H x K (including (1, G) and (G, 1))
    pairs = {(image(f), kernel(f, n)) for f in normal}
    assert len(pairs) == len(normal)
    expected = {(frozenset([ident(n)]), G), (G, frozenset([ident(n)]))}
    for Hh, Kk in decompositions(G):
        expected |= {(Hh, Kk), (Kk, Hh)}
    assert pairs == expected
    for f in idem:                               # normal exactly when the image is normal
        assert normal_endo(G, f) == is_normal(G, image(f))
        assert len(image(f)) * len(kernel(f, n)) == len(G) and len(image(f) & kernel(f, n)) == 1
    return idem


# --- grp.series.eg-idempotent-endomorphisms-of-small-groups --------------------------
v_a, v_b = embed_left(cyclic(2)[1], 2), embed_right(cyclic(2)[1], 2)
check_idempotents(V4, [v_a, v_b], 16, 8, 8)
idem = check_idempotents(C[6], [cyclic(6)[1]], 6, 4, 4)
g = cyclic(6)[1]
powers = [ident(6)]
for _ in range(5):
    powers.append(mul(g, powers[-1]))
assert sorted(powers.index(f[g]) for f in idem) == [0, 1, 3, 4]
t12, c123 = (1, 0, 2), (1, 2, 0)
idem = check_idempotents(S3, [t12, c123], 10, 5, 2)
assert sorted(len(image(f)) for f in idem) == [1, 2, 2, 2, 6]
done("grp.series.eg-idempotent-endomorphisms-of-small-groups")
print("ok grp.series.direct-factors-and-idempotents (instances V_4, C_6, S_3, C_12 only)")


# --- grp.series.eg-symmetric-group-as-a-normal-subgroup ------------------------------
G, r, s = D[6]
N = generate([mul(r, r), s], 6)
assert is_normal(G, N) and order_stats(N) == order_stats(S3)
assert centraliser(G, N) == centre(G) and len(centre(G)) == 2
assert len(centre(S3)) == 1 and len(centre(S4)) == 1
assert is_normal(S4, A4) and len(centraliser(S4, A4)) == 1 and len(centre(A4)) == 1
# conjugation by (1 2) is an automorphism of A_4 that no element of A_4 induces
t = (1, 0, 2, 3)
assert all(any(mul(mul(t, x), inv(t)) != mul(mul(a, x), inv(a)) for x in A4) for a in A4)
G4, g4 = cyclic(4)
N2 = generate([mul(g4, g4)], 4)
assert centre(N2) == N2 and centraliser(G4, N2) == G4 and indecomposable(G4)
done("grp.series.eg-symmetric-group-as-a-normal-subgroup")


# --- grp.series.eg-indecomposable-group-with-non-cyclic-centre -----------------------
G16, m16 = semidirect_cyclic(4, 4, 3)
a, b = m16[(1, 0)], m16[(0, 1)]
assert len(G16) == 16 and order(a) == 4 and order(b) == 4
assert mul(mul(b, a), inv(b)) == inv(a)
a2, b2 = mul(a, a), mul(b, b)
Z = centre(G16)
assert Z == generate([a2, b2], 16) and len(Z) == 4 and order_stats(Z) == ((1, 1), (2, 3))
assert derived(G16) == generate([a2], 16)
assert {mul(x, x) for x in G16} == {ident(16), a2, b2}
assert indecomposable(G16)
A2, B2 = generate([a2], 16), generate([b2], 16)
assert is_normal(G16, A2) and is_normal(G16, B2) and len(A2 & B2) == 1
done("grp.series.eg-indecomposable-group-with-non-cyclic-centre")


# --- the false statements ------------------------------------------------------------
G, r, s = D[4]
Vsub = generate([mul(r, r), s], 4)
assert len(Vsub) == 4 and order_stats(Vsub) == order_stats(V4) and not indecomposable(Vsub)
assert indecomposable(G)
done("grp.series.false-subgroups-of-indecomposable-groups-are-indecomposable")

Zq = centre(Q8)
assert len(Zq) == 2 and all(mul(x, x) in Zq for x in Q8)   # Q_8/Z has order 4 and exponent 2
assert indecomposable(Q8) and not indecomposable(V4)
done("grp.series.false-quotients-of-indecomposable-groups-are-indecomposable")

assert indecomposable(C[4]) and len(normal_subgroups(C[4])) == 3
assert all(len(normal_subgroups(C[n])) == 2 for n in (2, 3))
done("grp.series.false-indecomposable-means-simple")

diag = frozenset([ident(4), mul(v_a, v_b)])
Hf, Kf = generate([v_a], 4), generate([v_b], 4)
assert is_normal(V4, diag) and len(diag & Hf) == 1 and len(diag & Kf) == 1
done("grp.series.false-normal-subgroup-of-a-product-is-a-product")

A3 = alternating(3)
complements = [X for X in (generate([p], 3) for p in S3) if len(X) == 2]
assert len(set(complements)) == 3 and not any(is_normal(S3, X) for X in complements)
assert is_normal(S3, A3) and indecomposable(S3)
done("grp.series.false-complemented-normal-subgroup-is-a-direct-factor")

normals = normal_subgroups(DIC3)
two = [N for N in normals if len(N) == 2]
three = [N for N in normals if len(N) == 3]
assert len(two) == 1 and len(three) == 1 and len(two[0] & three[0]) == 1
assert indecomposable(DIC3) and involutions(DIC3) == 1
# no smaller witness: every indecomposable group in this list of groups of order < 12
# has any two non-trivial normal subgroups meeting in more than the identity
small = [C[n] for n in range(2, 12)] + [V4, S3, C2C4, direct_product(V4, C[2]), D[4][0], Q8,
                                         direct_product(C[3], C[3]), D[5][0]]
for X in small:
    if indecomposable(X):
        nt = [N for N in normal_subgroups(X) if len(N) > 1]
        assert all(len(P & Q) > 1 for P in nt for Q in nt)
done("grp.series.false-indecomposable-means-normal-subgroups-meet")
print("ok grp.series.false-one-maximal-normal-subgroup-means-indecomposable "
      "(finite side only: D_4 has three maximal normal subgroups; Q x C_2 is not checked)")
assert sum(1 for N in normal_subgroups(D[4][0]) if len(N) == 4) == 3


# --- grp.series.indecomposability-criteria (instances) -------------------------------
def maximal_normal(G):
    normals = [N for N in normal_subgroups(G) if N != G]
    return [M for M in normals if not any(M < N for N in normals)]


tested = small + [C[12], direct_product(C[6], C[2]), A4, D[6][0], DIC3, S4, G16, D[8][0], C6S3]
for X in tested:
    nt = [N for N in normal_subgroups(X) if len(N) > 1]
    if all(len(P & Q) > 1 for P in nt for Q in nt):
        assert indecomposable(X)                                   # part 1
    if len(maximal_normal(X)) == 1:
        assert indecomposable(X)                                   # part 3
    if not indecomposable(X):
        assert len(maximal_normal(X)) >= 2
print("ok grp.series.indecomposability-criteria (instances: %d finite groups)" % len(tested))


# --- x.grp.series.indecomposable-groups.01 -------------------------------------------
table = {
    "C8": (C[8], True), "C12": (C[12], False), "V4": (V4, False), "S3": (S3, True),
    "D4": (D[4][0], True), "D5": (D[5][0], True), "D6": (D[6][0], False), "Q8": (Q8, True),
    "A4": (A4, True), "C3xC3": (direct_product(C[3], C[3]), False),
}
for name, (X, verdict) in table.items():
    assert indecomposable(X) == verdict, name
assert sorted(len(X) for X in remak(direct_product(C[3], C[3]))) == [3, 3]
done("x.grp.series.indecomposable-groups.01")

# --- x.grp.series.indecomposable-groups.02 -------------------------------------------
assert [k for k in range(12) if (k * k - k) % 12 == 0] == [0, 1, 4, 9]
g = cyclic(12)[1]
idem = check_idempotents(C[12], [g], 12, 4, 4)
powers = [ident(12)]
for _ in range(11):
    powers.append(mul(g, powers[-1]))
sizes = {powers.index(f[g]): (len(image(f)), len(kernel(f, 12))) for f in idem}
assert sizes == {0: (1, 12), 1: (12, 1), 4: (3, 4), 9: (4, 3)}
done("x.grp.series.indecomposable-groups.02")

# --- x.grp.series.indecomposable-groups.04 (the finite witnesses) --------------------
assert not indecomposable(V4) and indecomposable(C[2])            # part (b): N and G/N of order 2
assert indecomposable(C[4])                                       # part (b), second remark
assert len(decompositions(V4)) == 3                               # part (c): <a> x <b> = <a> x <ab>
# part (a) on instances: a direct factor N of G is a direct factor of every subgroup L above it
for X in (C2C4, D[6][0], C6S3):
    subs_above = normal_subgroups(X)       # normal subgroups only: enough to exercise the statement
    for Hh, Kk in decompositions(X):
        for N_, K_ in ((Hh, Kk), (Kk, Hh)):
            for L in subs_above:
                if N_ <= L:
                    assert len(N_) * len(K_ & L) == len(L)
print("ok x.grp.series.indecomposable-groups.04 (finite witnesses of (b), (c); (a) on instances; (d), (e) not checked)")

# --- x.grp.series.indecomposable-groups.05 (instances) -------------------------------
m27, _ = semidirect_cyclic(9, 3, 4)           # the non-abelian group C_9 x| C_3 of order 27
assert len(m27) == 27 and not is_abelian(m27)
for X in (D[4][0], Q8, D[8][0], C[8], C[9], C[16], m27):
    Zx = centre(X)
    cyclic_centre = any(order(zz) == len(Zx) for zz in Zx)
    assert cyclic_centre and indecomposable(X)
print("ok x.grp.series.indecomposable-groups.05 (instances of orders 8, 9, 16, 27)")

# --- x.grp.series.indecomposable-groups.06 -------------------------------------------
G, r, s = D[4]
assert indecomposable(G) and not indecomposable(Vsub) and is_normal(G, Vsub)
assert all(mul(x, x) in centre(G) for x in G) and len(centre(G)) == 2   # D_4/Z is V_4
assert indecomposable(A4) and indecomposable(DIC3)
assert order_stats(A4) != order_stats(DIC3)
order12 = {"C12": C[12], "C6xC2": direct_product(C[6], C[2]), "A4": A4, "D6": D[6][0], "Dic3": DIC3}
assert sorted(k for k, X in order12.items() if indecomposable(X)) == ["A4", "Dic3"]
S3C3 = direct_product(S3, C[3])
assert not is_abelian(S3C3) and not indecomposable(S3C3)
assert not any(len(X) == 2 for pair in decompositions(S3C3) for X in pair)
done("x.grp.series.indecomposable-groups.06")

# --- x.grp.series.indecomposable-groups.07 -------------------------------------------
assert not is_normal(S3, generate([t12], 3)) and not is_abelian(S3)
assert mul(t12, c123) == (0, 2, 1) and mul(c123, t12) == (2, 1, 0)   # (1 2)(1 2 3) = (2 3), (1 2 3)(1 2) = (1 3)
assert len(A3) == 3 and len(A3 & generate([t12], 3)) == 1
done("x.grp.series.indecomposable-groups.07")

# --- x.grp.series.indecomposable-groups.09 -------------------------------------------
S3C4, S3V4 = direct_product(S3, C[4]), direct_product(S3, V4)
assert order_stats(centre(S3C4)) != order_stats(centre(S3V4))
assert order_stats(direct_product(S3, C[2])) == order_stats(D[6][0])
print("ok x.grp.series.indecomposable-groups.09 (only: the two groups of order 24 have different centres)")

# --- x.grp.series.indecomposable-groups.12 -------------------------------------------
F21, _ = semidirect_cyclic(7, 3, 2)
for X, ab in ((S4, 2), (A4, 3), (F21, 3), (S3, 2), (DIC3, 4)):
    assert len(X) // len(derived(X)) == ab and indecomposable(X)
assert len(F21) == 21 and not is_abelian(F21)
A5 = alternating(5)
A5C2 = direct_product(A5, C[2])
assert derived(A5) == A5 and len(A5C2) // len(derived(A5C2)) == 2 and not indecomposable(A5C2)
done("x.grp.series.indecomposable-groups.12")

# --- x.grp.series.indecomposable-groups.14 -------------------------------------------
def direct_factors(G):
    out = set()
    for Hh, Kk in decompositions(G):
        out |= {Hh, Kk}
    return out


fac = direct_factors(C2C4)
x_a, x_b = embed_left(cyclic(2)[1], 4), embed_right(cyclic(4)[1], 2)
x_b2 = mul(x_b, x_b)
assert fac == {generate([x_a], 6), generate([mul(x_a, x_b2)], 6),
               generate([x_b], 6), generate([mul(x_a, x_b)], 6)}
assert generate([x_b2], 6) not in fac and generate([x_a, x_b2], 6) not in fac
C3C9 = direct_product(C[3], C[9])
assert len(decompositions(C2C4)) == 4 and len(decompositions(C3C9)) == 9
assert len(decompositions(direct_product(C[3], C[3]))) == 6      # (p + 1)p/2 for p = 3
done("x.grp.series.indecomposable-groups.14")

# --- x.grp.series.indecomposable-groups.15 -------------------------------------------
def units(n):
    return [u for u in range(1, n + 1) if gcd(u, n) == 1]


def unit_group_indecomposable(n):
    U = units(n)
    if len(U) == 1:
        return False
    subgroups = set()
    for u in U:
        Hc, x = {1 % n}, u % n
        while x not in Hc:
            Hc.add(x)
            x = x * u % n
        subgroups.add(frozenset(Hc))
    changed = True
    while changed:
        changed = False
        cur = list(subgroups)
        for i, A_ in enumerate(cur):
            for B_ in cur[i + 1:]:
                J = frozenset(x * y % n for x in A_ for y in B_)
                if J not in subgroups:
                    subgroups.add(J)
                    changed = True
    nt = [X for X in subgroups if 1 < len(X) < len(U)]
    return not any(len(X) * len(Y) == len(U) and len(X & Y) == 1
                   for i, X in enumerate(nt) for Y in nt[i + 1:])


def predicted(n):
    def fermat(p):
        if p < 3 or any(p % d == 0 for d in range(2, int(p ** 0.5) + 1)):
            return False
        m = p - 1
        while m % 2 == 0:
            m //= 2
        return m == 1
    return n == 4 or fermat(n) or (n % 2 == 0 and fermat(n // 2))


def unit_stats(n):
    stats = {}
    for u in units(n):
        k, x = 1, u % n
        while x != 1 % n:
            x = x * u % n
            k += 1
        stats[k] = stats.get(k, 0) + 1
    return tuple(sorted(stats.items()))


table15 = {3: C[2], 4: C[2], 5: C[4], 6: C[2], 7: C[6], 8: V4, 9: C[6], 10: C[4], 11: C[10], 12: V4}
verdict15 = {3: True, 4: True, 5: True, 6: True, 7: False, 8: False, 9: False, 10: True, 11: False, 12: False}
for n, X in table15.items():
    assert unit_stats(n) == order_stats(X) and unit_group_indecomposable(n) == verdict15[n]
assert unit_stats(16) == order_stats(C2C4) and unit_stats(17) == order_stats(C[16]) == unit_stats(34)
assert unit_stats(24) == order_stats(direct_product(V4, C[2]))
found = [n for n in range(1, 121) if unit_group_indecomposable(n)]
assert found == [n for n in range(1, 121) if predicted(n)]
assert found == [3, 4, 5, 6, 10, 17, 34]
print("ok x.grp.series.indecomposable-groups.15 (n from 1 to 120)")

# --- x.grp.series.indecomposable-groups.16 (instances) -------------------------------
for X, Y in ((S3, C[5]), (C[4], C[3]), (V4, C[3]), (Q8, C[3])):
    P = direct_product(X, Y)
    n, m = degree(X), degree(Y)
    left = frozenset(embed_left(g_, m) for g_ in X)
    right = frozenset(embed_right(h_, n) for h_ in Y)
    for N in normal_subgroups(P):
        assert len(N) == len(N & left) * len(N & right)
print("ok x.grp.series.indecomposable-groups.16 (instances: four products of coprime orders)")

# --- x.grp.series.indecomposable-groups.10 -------------------------------------------
QC, DC = direct_product(Q8, C[2]), direct_product(D[4][0], C[2])
assert (involutions(QC), involutions(DC)) == (3, 11)
assert len(centre(QC)) == 4 and len(centre(DC)) == 4
assert order_stats(centre(QC)) == order_stats(centre(DC)) == ((1, 1), (2, 3))
assert sum(1 for X in direct_factors(QC) if len(X) == 2) == 2
done("x.grp.series.indecomposable-groups.10")

# --- grp.series.eg-indecomposable-standard-groups ------------------------------------
order_at_most_8 = {"C%d" % n: C[n] for n in range(2, 9)}
order_at_most_8.update({"V4": V4, "S3": S3, "C4xC2": C2C4, "C2^3": direct_product(V4, C[2]),
                        "D4": D[4][0], "Q8": Q8})
assert sorted(k for k, X in order_at_most_8.items() if not indecomposable(X)) == [
    "C2^3", "C4xC2", "C6", "V4"]
for n in (3, 4, 5, 7, 8, 9, 11, 12):
    assert indecomposable(D[n][0])
for n in (4, 8):
    G_, r_, s_ = D[n]
    half = r_
    for _ in range(n // 2 - 1):
        half = mul(r_, half)
    assert all(half in N for N in normal_subgroups(G_) if len(N) > 1)
done("grp.series.eg-indecomposable-standard-groups")
