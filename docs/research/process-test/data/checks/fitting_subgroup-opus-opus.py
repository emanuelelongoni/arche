"""Checks of the concrete claims in 11-fitting-subgroup.md.

Run from the cluster directory: python3 checks/fitting_subgroup.py
Plain Python. Groups are permutation groups; a permutation of {0, ..., n-1} is a tuple p with p[i] the image of i.
Products compose right to left, as in the lesson: (p q)(i) = p(q(i)). Points are numbered from 0 here, so the
lesson's point k is the point k - 1 here. Commutators follow the cluster's convention [x, y] = x^-1 y^-1 x y.
Every function is a brute-force computation from the definitions: F(G) is the product of all nilpotent normal
subgroups, O_p(G) the product of all normal p-subgroups, Phi(G) the intersection of all maximal subgroups.
"""

# --------------------------------------------------------------------------------------------------
# A small toolkit for finite permutation groups


def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def ident(n):
    return tuple(range(n))


def cyc(n, *cycles):
    """The permutation of {0..n-1} with the given cycles."""
    p = list(range(n))
    for c in cycles:
        for k, a in enumerate(c):
            p[a] = c[(k + 1) % len(c)]
    return tuple(p)


def comm(x, y):
    return mul(mul(inv(x), inv(y)), mul(x, y))


def conj(g, x):
    return mul(mul(g, x), inv(g))


def closure(gens, n):
    e = ident(n)
    elems = {e}
    frontier = [e]
    gens = list(gens)
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = mul(a, g)
                if b not in elems:
                    elems.add(b)
                    new.append(b)
        frontier = new
    return frozenset(elems)


def deg(G):
    return len(next(iter(G)))


def one(G):
    return frozenset({ident(deg(G))})


def sub(G, S):
    S = list(S)
    return closure(S, deg(G)) if S else one(G)


def order(x):
    e = ident(len(x))
    k, y = 1, x
    while y != e:
        y = mul(y, x)
        k += 1
    return k


def classes(G):
    seen, out = set(), []
    for x in sorted(G):
        if x not in seen:
            c = frozenset(conj(g, x) for g in G)
            seen |= c
            out.append(c)
    return out


def prod(A, B):
    return frozenset(mul(a, b) for a in A for b in B)


_normal_cache = {}


def normal_subgroups(G):
    if G in _normal_cache:
        return _normal_cache[G]
    closures = {sub(G, c) for c in classes(G)}
    subs = {one(G)} | closures
    frontier = set(subs)
    while frontier:
        new = set()
        for A in frontier:
            for B in closures:
                if not B <= A:
                    J = prod(A, B)
                    if J not in subs:
                        new.add(J)
        subs |= new
        frontier = new
    _normal_cache[G] = subs
    return subs


def is_subgroup(S):
    return all(mul(a, b) in S for a in S for b in S)


def is_normal(H, G):
    return all(conj(g, h) in H for g in G for h in H)


def centre(G):
    return frozenset(z for z in G if all(mul(z, g) == mul(g, z) for g in G))


def centraliser(S, G):
    return frozenset(g for g in G if all(mul(g, s) == mul(s, g) for s in S))


def is_abelian(G):
    return len(centre(G)) == len(G)


def comm_sub(A, B, G):
    return sub(G, {comm(a, b) for a in A for b in B})


def lcs(G):
    s = [G]
    while True:
        nxt = comm_sub(s[-1], G, G)
        if nxt == s[-1]:
            return s
        s.append(nxt)


def nilpotent(G):
    return len(lcs(G)[-1]) == 1


def nil_class(G):
    s = lcs(G)
    assert len(s[-1]) == 1
    return len(s) - 1


def derived_series(G):
    s = [G]
    while True:
        nxt = comm_sub(s[-1], s[-1], G)
        if nxt == s[-1]:
            return s
        s.append(nxt)


def solvable(G):
    return len(derived_series(G)[-1]) == 1


def is_p_power(n, p):
    while n % p == 0:
        n //= p
    return n == 1


def primes_of(n):
    ps, d = [], 2
    while n > 1:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return ps


def p_part(n, p):
    r = 1
    while n % p == 0:
        n //= p
        r *= p
    return r


def fitting(G):
    F = one(G)
    for N in normal_subgroups(G):
        if nilpotent(N):
            F = prod(F, N)
    return F


def p_core(G, p):
    O = one(G)
    for N in normal_subgroups(G):
        if is_p_power(len(N), p):
            O = prod(O, N)
    return O


def normaliser(H, G):
    return frozenset(g for g in G if all(conj(g, h) in H for h in H))


def a_sylow(G, p):
    target = p_part(len(G), p)
    P = one(G)
    while len(P) < target:
        for x in sorted(normaliser(P, G)):
            if x not in P and is_p_power(order(x), p):
                P = sub(G, set(P) | {x})
                break
    return P


def sylows(G, p):
    P = a_sylow(G, p)
    return {frozenset(conj(g, x) for x in P) for g in G}


def quotient(G, N):
    """G/N as a permutation group on the left cosets of N, with the map g -> image."""
    cosets, seen = [], set()
    for g in sorted(G):
        if g not in seen:
            c = frozenset(mul(g, n) for n in N)
            seen |= c
            cosets.append(c)
    index = {}
    for i, c in enumerate(cosets):
        for x in c:
            index[x] = i
    reps = [min(c) for c in cosets]

    def image(g):
        return tuple(index[mul(g, r)] for r in reps)
    return frozenset(image(g) for g in G), image


def preimage(G, image, S):
    return frozenset(g for g in G if image(g) in S)


def regular(elements, mult):
    idx = {x: i for i, x in enumerate(elements)}
    return frozenset(tuple(idx[mult(g, h)] for h in elements) for g in elements), \
        (lambda g: tuple(idx[mult(g, h)] for h in elements))


def matrix_group(gens, q):
    vecs = [(a, b) for a in range(q) for b in range(q) if (a, b) != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}

    def perm(m):
        return tuple(idx[((m[0][0] * a + m[0][1] * b) % q, (m[1][0] * a + m[1][1] * b) % q)] for (a, b) in vecs)
    return closure([perm(m) for m in gens], len(vecs)), perm


def gens_of(H):
    gens, S = [], one(H)
    for x in sorted(H, key=lambda y: (-order(y), y)):
        if x not in S:
            gens.append(x)
            S = sub(H, gens)
            if len(S) == len(H):
                break
    return gens


def all_subgroups(G):
    cyc_gen = {}
    for x in sorted(G):
        C = sub(G, [x])
        cyc_gen.setdefault(C, x)
    found = {C: [x] for C, x in cyc_gen.items()}
    found[one(G)] = []
    frontier = list(found)
    while frontier:
        new = []
        for H in frontier:
            for C, x in cyc_gen.items():
                if not C <= H:
                    gens = found[H] + [x]
                    J = sub(G, gens)
                    if J not in found:
                        found[J] = gens
                        new.append(J)
        frontier = new
    return set(found)


def frattini(G):
    subs = all_subgroups(G)
    proper = [M for M in subs if len(M) < len(G)]
    maxi = [M for M in proper if not any(len(K) > len(M) and M < K for K in proper)]
    out = G
    for M in maxi:
        out = out & M
    return out


def maximal_subgroups(G):
    subs = all_subgroups(G)
    proper = [M for M in subs if len(M) < len(G)]
    return [M for M in proper if not any(len(K) > len(M) and M < K for K in proper)]


def minimal_normal(G):
    nontriv = [N for N in normal_subgroups(G) if len(N) > 1]
    return [N for N in nontriv if not any(len(M) < len(N) and M < N for M in nontriv)]


def chief_series(G):
    series = [one(G)]
    normals = normal_subgroups(G)
    while len(series[-1]) < len(G):
        cur = series[-1]
        above = [N for N in normals if cur < N]
        series.append(min(above, key=len))
    return series


def cent_of_factor(G, H, K):
    return frozenset(g for g in G if all(comm(h, g) in K for h in H))


def fitting_series(G):
    series = [one(G)]
    while True:
        cur = series[-1]
        Q, img = quotient(G, cur)
        nxt = preimage(G, img, fitting(Q))
        if nxt == cur:
            return series
        series.append(nxt)


def elements_of_order(G, k):
    return [x for x in G if order(x) == k]


def is_cyclic(G):
    return any(order(x) == len(G) for x in G)


def is_q8(G):
    return len(G) == 8 and not is_abelian(G) and len(elements_of_order(G, 2)) == 1


def is_v4(G):
    return len(G) == 4 and all(order(x) <= 2 for x in G)


def is_s3(G):
    return len(G) == 6 and not is_abelian(G)


def check(unit, cond, msg=""):
    assert cond, f"{unit}: {msg}"


def report(unit, text):
    print(f"{unit}: {text}")


# --------------------------------------------------------------------------------------------------
# The groups


def sym(n):
    return closure([cyc(n, (0, 1)), cyc(n, tuple(range(n)))], n) if n > 1 else one(frozenset({(0,)}))


def alt(n):
    if n < 3:
        return frozenset({ident(n)}) if n > 0 else None
    return closure([cyc(n, (0, 1, k)) for k in range(2, n)], n)


def dihedral(n):
    """D_n of order 2n on n points (n >= 3), with r the rotation and s the reflection i -> -i."""
    r = cyc(n, tuple(range(n)))
    s = tuple((-i) % n for i in range(n))
    return closure([r, s], n), r, s


S3 = sym(3)
S4 = sym(4)
A4 = alt(4)
A5 = alt(5)
S5 = sym(5)
V4 = frozenset({ident(4), cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3)), cyc(4, (0, 3), (1, 2))})
A3 = alt(3)
t12 = cyc(3, (0, 1))
D6, r6, s6 = dihedral(6)
D4, r4, s4 = dihedral(4)

SL23, mat3 = matrix_group([[[1, 1], [0, 1]], [[1, 0], [1, 1]]], 3)
GL23, _ = matrix_group([[[1, 1], [0, 1]], [[1, 0], [1, 1]], [[2, 0], [0, 1]]], 3)
u3, v3 = mat3([[1, 1], [0, 1]]), mat3([[1, 0], [1, 1]])
d3, dd3 = mat3([[1, 0], [0, 2]]), mat3([[1, 1], [0, 2]])
minusI3 = mat3([[2, 0], [0, 2]])

# The Frobenius group of order 20: x -> a x + b on F_5 (points 0..4 are the field elements).
F20 = closure([tuple((x + 1) % 5 for x in range(5)), tuple((2 * x) % 5 for x in range(5))], 5)
T20 = frozenset(tuple((x + b) % 5 for x in range(5)) for b in range(5))

S3xS3 = closure([cyc(6, (0, 1)), cyc(6, (0, 1, 2)), cyc(6, (3, 4)), cyc(6, (3, 4, 5))], 6)
A3xA3 = closure([cyc(6, (0, 1, 2)), cyc(6, (3, 4, 5))], 6)
W = closure([cyc(6, (0, 1)), cyc(6, (0, 1, 2)), cyc(6, (3, 4)), cyc(6, (3, 4, 5)), cyc(6, (0, 3), (1, 4), (2, 5))], 6)

C12 = closure([cyc(12, tuple(range(12)))], 12)
C2xC6 = closure([cyc(8, (0, 1)), cyc(8, (2, 3, 4, 5, 6, 7))], 8)


def dic(n):
    """Dic_n = <a, x | a^{2n}, x^2 = a^n, x a x^-1 = a^-1>, order 4n; elements a^i x^j as (i, j)."""
    m = 2 * n
    els = [(i, j) for i in range(m) for j in range(2)]

    def mult(g, h):
        (i1, j1), (i2, j2) = g, h
        i = (i1 + (i2 if j1 == 0 else -i2)) % m
        j = j1 + j2
        if j == 2:
            i, j = (i + n) % m, 0
        return (i, j)
    return regular(els, mult)


Dic3, dic3 = dic(3)
Dic6, dic6 = dic(6)

# C_3 x| C_8 = <a, y | a^3, y^8, y a y^-1 = a^-1>; elements a^i y^j as (i, j).
els38 = [(i, j) for i in range(3) for j in range(8)]
C3C8, c3c8 = regular(els38, lambda g, h: ((g[0] + (h[0] if g[1] % 2 == 0 else -h[0])) % 3, (g[1] + h[1]) % 8))
D12, r12, s12 = dihedral(12)
S3xC4 = closure([cyc(7, (0, 1)), cyc(7, (0, 1, 2)), cyc(7, (3, 4, 5, 6))], 7)
C2xA4 = closure([cyc(6, (0, 1)), cyc(6, (2, 3, 4)), cyc(6, (3, 4, 5))], 6)

SL25, mat5 = matrix_group([[[1, 1], [0, 1]], [[1, 0], [1, 1]]], 5)
A5xC2 = closure([cyc(7, (0, 1, 2)), cyc(7, (0, 1, 3)), cyc(7, (0, 1, 4)), cyc(7, (5, 6))], 7)

Q8 = sub(SL23, [x for x in SL23 if is_p_power(order(x), 2)])  # the normal Sylow 2-subgroup of SL_2(F_3)


def n_cyclic(n):
    return closure([cyc(n, tuple(range(n)))], n)


# --------------------------------------------------------------------------------------------------
# The pair


def check_pair():
    u = "grp.nilpotent.pair-s4-and-d6"
    check(u, sorted(len(c) for c in classes(S4)) == [1, 3, 6, 6, 8], "class sizes of S4")
    normals = normal_subgroups(S4)
    check(u, sorted(len(N) for N in normals) == [1, 4, 12, 24])
    check(u, V4 in normals and A4 in normals and is_subgroup(V4))
    nil = {N for N in normals if nilpotent(N)}
    check(u, nil == {one(S4), V4}, "nilpotent normal subgroups of S4")
    a, b = cyc(4, (0, 1), (2, 3)), cyc(4, (0, 1, 2))
    check(u, conj(b, a) == cyc(4, (1, 2), (0, 3)) and conj(b, a) != a)
    check(u, order(a) == 2 and order(b) == 3 and mul(a, b) != mul(b, a))
    check(u, len(D6) == 12)
    R = sub(D6, [r6])
    R2, R3 = sub(D6, [mul(r6, r6)]), sub(D6, [mul(r6, mul(r6, r6))])
    for k in range(6):
        rk_s = mul(sub_power(r6, k), s6)
        check(u, conj(r6, rk_s) == mul(sub_power(r6, k + 2), s6))
        check(u, mul(mul(sub_power(r6, k + 2), s6), rk_s) == sub_power(r6, 2))
        Dk = sub(D6, [sub_power(r6, 2), rk_s])
        check(u, len(Dk) == 6 and not nilpotent(Dk))
    nil = {N for N in normal_subgroups(D6) if nilpotent(N)}
    check(u, nil == {one(D6), R3, R2, R}, "nilpotent normal subgroups of D6")
    check(u, len(R3) == 2 and len(R2) == 3 and prod(R3, R2) == R)
    check(u, sorted(len(N) for N in normal_subgroups(D6)) == [1, 2, 3, 6, 6, 6, 12])
    Q, _ = quotient(S4, V4)
    check(u, len(Q) == 6 and not nilpotent(Q))
    Q, _ = quotient(D6, R)
    check(u, len(Q) == 2)
    check(u, p_core(S4, 2) == V4 and len(p_core(S4, 3)) == 1)
    check(u, p_core(D6, 2) == R3 and p_core(D6, 3) == R2)
    report(u, "S4 has nilpotent normal subgroups 1 < V4; D6 has 1, <r^3>, <r^2>, <r> = <r^3><r^2>")


def sub_power(x, k):
    y = ident(len(x))
    for _ in range(k % order(x)):
        y = mul(y, x)
    return y


# --------------------------------------------------------------------------------------------------
# Examples and false statements


def check_examples():
    u = "grp.nilpotent.eg-fitting-subgroups-of-small-groups"
    rows = [
        ("S3", S3, A3, {2: 1, 3: 3, 5: 1}),
        ("A4", A4, V4, {2: 4, 3: 1, 5: 1}),
        ("S4", S4, V4, {2: 4, 3: 1, 5: 1}),
        ("SL2(F3)", SL23, Q8, {2: 8, 3: 1, 5: 1}),
        ("GL2(F3)", GL23, Q8, {2: 8, 3: 1, 5: 1}),
        ("F20", F20, T20, {2: 1, 3: 1, 5: 5}),
        ("S3xS3", S3xS3, A3xA3, {2: 1, 3: 9, 5: 1}),
        ("A5", A5, one(A5), {2: 1, 3: 1, 5: 1}),
        ("S5", S5, one(S5), {2: 1, 3: 1, 5: 1}),
    ]
    for name, G, F, cores in rows:
        check(u, fitting(G) == F, name)
        for p, k in cores.items():
            check(u, len(p_core(G, p)) == k, f"{name} O_{p}")
        if len(F) > 1:
            check(u, solvable(G), name)
            for N in minimal_normal(G):
                check(u, N <= F, name)
    check(u, is_q8(Q8) and is_normal(Q8, SL23) and is_normal(Q8, GL23) and SL23 <= GL23)
    check(u, len(SL23) == 24 and len(GL23) == 48 and is_normal(SL23, GL23))
    check(u, order(u3) == 3 and order(v3) == 3 and sub(SL23, [u3]) != sub(SL23, [v3]))
    check(u, u3 in SL23 and v3 in SL23)
    check(u, order(d3) == 2 and order(dd3) == 2 and mul(d3, dd3) == u3)
    check(u, len(normal_subgroups(SL23)) == 4 and {len(N) for N in normal_subgroups(SL23) if len(N) == 8} == {8})
    check(u, len(F20) == 20 and is_normal(T20, F20))
    t = tuple((x + 1) % 5 for x in range(5))
    for f in F20 - T20:
        a = (f[1] - f[0]) % 5
        check(u, order(f) == {2: 4, 3: 4, 4: 2}[a])
        check(u, conj(f, t) == tuple((x + a) % 5 for x in range(5)) and conj(f, t) != t)
    # S3 x S3: an element (t, u) with t a transposition, conjugated by (c, e).
    tt, cc = cyc(6, (0, 1)), cyc(6, (0, 1, 2))
    for uu in [ident(6), cyc(6, (3, 4))]:
        x = mul(tt, uu)
        y = mul(x, inv(conj(cc, x)))
        check(u, order(y) == 3 and all(y[i] == i for i in (3, 4, 5)))
    report(u, "F and O_2, O_3, O_5 of S3, A4, S4, SL2(F3), GL2(F3), F20, S3xS3, A5, S5 as tabled")

    u = "grp.nilpotent.eg-fitting-subgroup-of-dihedral-groups"
    for n in range(3, 13):
        G, r, s = dihedral(n)
        R = sub(G, [r])
        pow2 = n & (n - 1) == 0
        check(u, fitting(G) == (G if pow2 else R), f"D_{n}")
        if not pow2:
            m = n
            while m % 2 == 0:
                m //= 2
            check(u, p_core(G, 2) == sub(G, [sub_power(r, m)]), f"D_{n} O_2")
            for p in primes_of(n):
                if p > 2:
                    check(u, len(p_core(G, p)) == p_part(n, p) and p_core(G, p) <= R)
    report(u, "instances only: F(D_n) and its p-cores for 3 <= n <= 12")

    u = "grp.nilpotent.eg-p-cores-of-s4"
    P1 = V4 | {cyc(4, (0, 1)), cyc(4, (2, 3)), cyc(4, (0, 2, 1, 3)), cyc(4, (0, 3, 1, 2))}
    P2 = V4 | {cyc(4, (0, 2)), cyc(4, (1, 3)), cyc(4, (0, 1, 2, 3)), cyc(4, (0, 3, 2, 1))}
    P3 = V4 | {cyc(4, (0, 3)), cyc(4, (1, 2)), cyc(4, (0, 1, 3, 2)), cyc(4, (0, 2, 3, 1))}
    check(u, sylows(S4, 2) == {frozenset(P1), frozenset(P2), frozenset(P3)})
    check(u, all(is_subgroup(P) and len(P) == 8 for P in (P1, P2, P3)))
    check(u, P1 & P2 & P3 == V4 and not ((P1 - V4) & (P2 - V4)) and not ((P1 - V4) & (P3 - V4))
          and not ((P2 - V4) & (P3 - V4)))
    S3s = sylows(S4, 3)
    check(u, len(S3s) == 4 and all(len(A & B) == 1 for A in S3s for B in S3s if A != B))
    check(u, p_core(S4, 2) == V4 and len(p_core(S4, 3)) == 1 and fitting(S4) == V4)
    report(u, "three Sylow 2-subgroups meeting in V4; four Sylow 3-subgroups meeting in e")

    u = "grp.nilpotent.eg-class-bound-attained-in-d4"
    H, K = sub(D4, [r4]), sub(D4, [mul(r4, r4), s4])
    check(u, is_normal(H, D4) and is_normal(K, D4) and is_abelian(H) and is_abelian(K))
    check(u, is_cyclic(H) and len(H) == 4 and is_v4(K))
    check(u, prod(H, K) == D4 and nil_class(D4) == 2 and lcs(D4)[1] == sub(D4, [mul(r4, r4)]))
    report(u, "D4 = <r><r^2, s>, two abelian normal subgroups, class 2")

    u = "grp.nilpotent.eg-fitting-series-of-s4"
    check(u, fitting_series(S4) == [one(S4), V4, A4, S4])
    Q, img = quotient(S4, V4)
    a, b = cyc(4, (0, 1)), cyc(4, (0, 1, 2))
    check(u, comm(a, b) not in V4 and order(comm(a, b)) == 3 and is_s3(Q))
    R = sub(D6, [r6])
    check(u, fitting_series(D6) == [one(D6), R, D6])
    check(u, derived_series(D6) == [D6, sub(D6, [mul(r6, r6)]), one(D6)])
    check(u, derived_series(S4) == [S4, A4, V4, one(S4)])
    report(u, "1 < V4 < A4 < S4, Fitting length 3; D6: 1 < <r> < D6, derived series D6 > <r^2> > 1")

    u = "grp.nilpotent.eg-trivial-fitting-in-a5-and-s5"
    check(u, len(fitting(A5)) == 1 and len(fitting(S5)) == 1)
    check(u, sorted(len(N) for N in normal_subgroups(A5)) == [1, 60] and not is_abelian(A5))
    check(u, len(centre(S5)) == 1 and not solvable(A5) and not solvable(S5))
    report(u, "F(A5) = F(S5) = 1, Z(S5) = 1, neither solvable")


def check_false_statements():
    u = "grp.nilpotent.false-product-of-nilpotent-subgroups"
    H = sub(S3, [t12])
    check(u, prod(A3, H) == S3 and is_normal(A3, S3) and not is_normal(H, S3) and not nilpotent(S3))
    check(u, comm_sub(A3, H, S3) == A3 and not A3 <= H)
    check(u, lcs(S3) == [S3, A3])
    report(u, "S3 = A3 <(1 2)> is not nilpotent; [A3, <(1 2)>] = A3; gamma_n(S3) = A3 for n >= 2")

    u = "grp.nilpotent.false-product-of-abelian-normal-is-abelian"
    i_, j_ = [x for x in Q8 if order(x) == 4][:2]
    if sub(Q8, [i_]) == sub(Q8, [j_]):
        j_ = next(x for x in Q8 if order(x) == 4 and sub(Q8, [x]) != sub(Q8, [i_]))
    I, J = sub(Q8, [i_]), sub(Q8, [j_])
    check(u, prod(I, J) == Q8 and is_normal(I, Q8) and is_normal(J, Q8) and not is_abelian(Q8))
    check(u, comm(r4, s4) == sub_power(r4, -2) and comm(r4, s4) != ident(4))
    ab_normal = [N for N in normal_subgroups(S3) if is_abelian(N)]
    check(u, set(ab_normal) == {one(S3), A3} and all(prod(A, B) != S3 for A in ab_normal for B in ab_normal))
    report(u, "D4 = <r><r^2,s> and Q8 = <i><j>; [r, s] = r^-2; in S3 no product of abelian normal subgroups is S3")

    u = "grp.nilpotent.false-fitting-of-quotient"
    Q, img = quotient(S3, A3)
    check(u, fitting(S3) == A3 and len(Q) == 2 and fitting(Q) == Q)
    check(u, len({img(f) for f in prod(fitting(S3), A3)}) == 1)
    report(u, "S3, N = A3: F(G)N/N = 1 and F(G/N) = G/N of order 2")

    u = "grp.nilpotent.false-fitting-monotone"
    H = sub(S3, [t12])
    check(u, fitting(H) == H and not H <= fitting(S3))
    check(u, [K for K in all_subgroups(S3) if H <= K] and
          {len(K) for K in all_subgroups(S3) if H <= K} == {2, 6} and not is_normal(H, S3))
    report(u, "H = <(1 2)> in S3: F(H) = H is not inside F(S3) = A3; H is not subnormal")

    u = "grp.nilpotent.false-fitting-quotient-is-nilpotent"
    Q, _ = quotient(S4, fitting(S4))
    check(u, solvable(S4) and fitting(S4) == V4 and is_s3(Q) and not nilpotent(Q))
    for name, G in [("S3", S3), ("A4", A4), ("F20", F20), ("SL2(F3)", SL23), ("D5", dihedral(5)[0]),
                    ("D6", D6), ("D7", dihedral(7)[0])]:
        Q, _ = quotient(G, fitting(G))
        check(u, is_cyclic(Q), name)
    report(u, "S4/F(S4) = S3 is not nilpotent; for S3, A4, F20, SL2(F3), D5, D6, D7 the quotient is cyclic")

    u = "grp.nilpotent.false-fitting-centralises-normal-subgroups"
    R = sub(D4, [r4])
    check(u, fitting(D4) == D4 and is_normal(R, D4) and is_abelian(R))
    check(u, conj(s4, r4) == inv(r4) and inv(r4) != r4)
    check(u, minimal_normal(D4) == [centre(D4)] and centre(D4) == sub(D4, [mul(r4, r4)]))
    check(u, R & centre(D4) == centre(D4) and len(centre(D4)) < len(R))
    report(u, "D4: F = D4 does not centralise <r>; the only minimal normal subgroup is <r^2> = Z(D4)")


# --------------------------------------------------------------------------------------------------
# Theorems, on instances


def theorem_instances():
    groups = [("S3", S3), ("S4", S4), ("A4", A4), ("D4", D4), ("D6", D6), ("SL2(F3)", SL23), ("GL2(F3)", GL23),
              ("F20", F20), ("S3xS3", S3xS3), ("Dic3", Dic3), ("C2xA4", C2xA4), ("S3xC4", S3xC4),
              ("A5", A5), ("W = S3 wr C2", W)]
    for name, G in groups:
        F = fitting(G)
        normals = normal_subgroups(G)
        nil_normals = [N for N in normals if nilpotent(N)]
        # grp.nilpotent.fitting-theorem: class bound for every pair of nilpotent normal subgroups
        for H in nil_normals:
            for K in nil_normals:
                HK = prod(H, K)
                assert is_normal(HK, G) and nilpotent(HK), name
                assert nil_class(HK) <= nil_class(H) + nil_class(K), name
        # grp.nilpotent.fitting-subgroup
        assert nilpotent(F) and is_normal(F, G) and all(N <= F for N in nil_normals), name
        # grp.nilpotent.p-core-is-intersection-of-sylows and fitting-as-product-of-p-cores
        P = one(G)
        for p in primes_of(len(G)):
            O = p_core(G, p)
            inter = G
            for S in sylows(G, p):
                inter = inter & S
            assert O == inter, (name, p)
            assert O == frozenset(x for x in F if is_p_power(order(x), p)), (name, p)
            P = prod(P, O)
        assert P == F, name
        # grp.nilpotent.fitting-contains-subnormal-nilpotent, for normal subgroups
        for N in normals:
            assert fitting(N) == N & F, name
        # grp.nilpotent.frattini-in-fitting
        Z = centre(G)
        for N in [Z] + ([frattini(G)] if len(G) <= 72 else []):
            assert N <= F, name
            Q, img = quotient(G, N)
            assert fitting(Q) == frozenset(img(f) for f in F), name
        # grp.nilpotent.fitting-centralises-chief-factors
        for N in minimal_normal(G):
            assert all(mul(n, f) == mul(f, n) for n in N for f in F), name
            if is_abelian(N):
                assert N <= centre(F), name
            else:
                assert len(N & F) == 1, name
        cs = chief_series(G)
        C = G
        for K, H in zip(cs, cs[1:]):
            CK = cent_of_factor(G, H, K)
            assert F <= CK and is_normal(CK, G), name
            C = C & CK
        assert C == F, name
        # grp.nilpotent.fitting-nontrivial-in-solvable
        if solvable(G) and len(G) > 1:
            assert len(F) > 1 and derived_series(G)[-2] <= F, name
            assert all(N <= centre(F) for N in minimal_normal(G)), name
    print("theorem instances: Fitting's theorem, F(G), p-cores, subnormal, Frattini and centre, chief factors, "
          "solvable case, on " + str(len(groups)) + " groups (instances only)")


# --------------------------------------------------------------------------------------------------
# Exercises


def check_exercises():
    u = "x.grp.nilpotent.fitting-subgroup.01"
    a, x = dic3((1, 0)), dic3((0, 1))
    check(u, len(Dic3) == 12 and order(a) == 6 and mul(x, x) == sub_power(a, 3) and conj(x, a) == inv(a))
    for name, G, F, o2, o3 in [("C12", C12, C12, 4, 3), ("C2xC6", C2xC6, C2xC6, 4, 3), ("A4", A4, V4, 4, 1),
                               ("D6", D6, sub(D6, [r6]), 2, 3), ("Dic3", Dic3, sub(Dic3, [a]), 2, 3)]:
        check(u, fitting(G) == F and len(p_core(G, 2)) == o2 and len(p_core(G, 3)) == o3, name)
    check(u, is_v4(p_core(C2xC6, 2)) and is_cyclic(p_core(C12, 2)))
    check(u, p_core(D6, 2) == sub(D6, [sub_power(r6, 3)]) and p_core(D6, 3) == sub(D6, [sub_power(r6, 2)]))
    check(u, p_core(Dic3, 2) == sub(Dic3, [sub_power(a, 3)]) and p_core(Dic3, 3) == sub(Dic3, [sub_power(a, 2)]))
    check(u, order(x) == 4 and conj(x, sub_power(a, 2)) == sub_power(a, -2) != sub_power(a, 2))
    check(u, len(sylows(A4, 3)) == 4 and len(elements_of_order(A4, 3)) == 8)
    report(u, "F, O_2, O_3 of C12, C2xC6, A4, D6, Dic3")

    u = "x.grp.nilpotent.fitting-subgroup.02"
    expect_s = {1: 1, 2: 2, 3: 3, 4: 4, 5: 1, 6: 1}
    expect_a = {3: 3, 4: 4, 5: 1, 6: 1}
    for n in range(1, 7):
        if n == 1:
            continue
        G = sym(n)
        check(u, len(fitting(G)) == expect_s[n], f"S_{n}")
        if n >= 3:
            check(u, len(fitting(alt(n))) == expect_a[n], f"A_{n}")
            check(u, len(centre(G)) == 1)
    check(u, fitting(S3) == A3 and fitting(S4) == V4 and fitting(A4) == V4)
    report(u, "instances only: F(S_n) and F(A_n) for n <= 6")

    u = "x.grp.nilpotent.fitting-subgroup.03"
    Z = frozenset({ident(8), minusI3})
    for name, G, fs in [("SL2(F3)", SL23, [one(SL23), Q8, SL23]), ("GL2(F3)", GL23, [one(GL23), Q8, SL23, GL23])]:
        F = fitting(G)
        check(u, F == Q8 and centre(F) == Z and minimal_normal(G) == [Z] and solvable(G), name)
        check(u, fitting_series(G) == fs, name)
    Q, img = quotient(GL23, Q8)
    check(u, conj(d3, u3) == inv(u3) and mul(inv(u3), inv(u3)) not in Q8 and is_s3(Q))
    check(u, preimage(GL23, img, fitting(Q)) == SL23 and minusI3 in Q8 and order(minusI3) == 2)
    report(u, "F = Q8, Z(F) = {I, -I} the only minimal normal subgroup; series 1 < Q8 < SL (length 2), "
              "1 < Q8 < SL < GL (length 3)")

    u = "x.grp.nilpotent.fitting-subgroup.04"
    Q, _ = quotient(S3, fitting(S3))
    check(u, len(fitting(Q)) == 2, "(a)")
    H = sub(S3, [t12])
    check(u, fitting(H) == H and len(H & fitting(S3)) == 1, "(b)")
    for G in [S4, GL23, S3xS3, W, D6]:
        for K in all_subgroups(G) if len(G) <= 48 else []:
            assert K & fitting(G) <= fitting(K), "(c)"
    check(u, fitting(S3xS3) == A3xA3, "(d)")
    S3xD4 = closure([cyc(7, (0, 1)), cyc(7, (0, 1, 2)), cyc(7, (3, 4, 5, 6)), cyc(7, (4, 6))], 7)
    check(u, fitting(S3xD4) == closure([cyc(7, (0, 1, 2)), cyc(7, (3, 4, 5, 6)), cyc(7, (4, 6))], 7), "(d)")
    for G in [S4, GL23, D6, F20, S3xS3]:
        for p in primes_of(len(G)):
            Q, _ = quotient(G, p_core(G, p))
            check(u, len(p_core(Q, p)) == 1, "(e)")
    report(u, "(a), (b) witnesses in S3; instances of (c) on S4, GL2(F3), S3xS3, D6, (d) on S3xS3, S3xD4, "
              "(e) on five groups")

    u = "x.grp.nilpotent.fitting-subgroup.05"
    check(u, not nilpotent(D6) and len(p_core(D6, 2)) == 2 and len(p_core(D6, 3)) == 3)
    check(u, not nilpotent(Dic3) and len(p_core(Dic3, 2)) == 2 and len(p_core(Dic3, 3)) == 3)
    check(u, len(p_core(A4, 3)) == 1 and len(p_core(S3, 2)) == 1 and nilpotent(n_cyclic(6)))
    report(u, "D6 and Dic3 have O_2 and O_3 non-trivial; S3 and A4 do not")

    u = "x.grp.nilpotent.fitting-subgroup.10"
    for M in maximal_subgroups(S4):
        check(u, V4 <= M or (is_normal(M & V4, S4) and len(S4) // len(M) == len(V4) // len(M & V4)))
    check(u, sorted(len(M) for M in maximal_subgroups(S4)) == [6, 6, 6, 6, 8, 8, 8, 12])
    for G in [GL23, S3xS3, F20, W]:
        F = fitting(G)
        for M in maximal_subgroups(G):
            assert F <= M or (is_normal(M & F, G) and len(G) // len(M) == len(F) // len(M & F))
    report(u, "instances only: S4 (as in the text), GL2(F3), S3xS3, F20, S3 wr C2")

    u = "x.grp.nilpotent.fitting-subgroup.11"
    check(u, frattini(SL23) == frozenset({ident(8), minusI3}))
    for G in [SL23, S4, D4, GL23, D6, Dic3]:
        Q, img = quotient(G, frattini(G))
        check(u, is_abelian(frozenset(img(f) for f in fitting(G))))
    report(u, "instances only: Phi(SL2(F3)) = {I, -I}; F/Phi abelian for six groups")

    u = "x.grp.nilpotent.fitting-subgroup.13"
    check(u, fitting_series(S3xS3) == [one(S3xS3), A3xA3, S3xS3])
    B = S3xS3
    check(u, len(W) == 72 and is_normal(B, W) and fitting(B) == A3xA3 and fitting(W) & B == A3xA3)
    check(u, fitting(W) == A3xA3 and fitting_series(W) == [one(W), A3xA3, W])
    c123 = cyc(6, (0, 1, 2))
    for g in W - B:
        check(u, all(conj(g, c123)[i] == i for i in (0, 1, 2)) and conj(g, c123) != c123)
    report(u, "S3xS3: 1 < A3xA3 < G; S3 wr C2 (order 72): 1 < T < W with |T| = 9; both of length 2")

    u = "x.grp.nilpotent.fitting-subgroup.15"
    ZS = frozenset({ident(24), mat5([[4, 0], [0, 4]])})
    check(u, len(SL25) == 120 and centre(SL25) == ZS and comm_sub(SL25, SL25, SL25) == SL25)
    check(u, sorted(len(N) for N in normal_subgroups(SL25)) == [1, 2, 120])
    Q, _ = quotient(SL25, ZS)
    check(u, len(Q) == 60 and sorted(len(N) for N in normal_subgroups(Q)) == [1, 60] and not is_abelian(Q))
    check(u, fitting(SL25) == ZS and frattini(SL25) == ZS)
    check(u, len(centre(S5)) == 1)
    Z2 = centre(A5xC2)
    check(u, len(Z2) == 2 and fitting(A5xC2) == Z2 and len(frattini(A5xC2)) == 1)
    report(u, "SL2(F5): F = Z = Phi = {I, -I}; S5 has trivial centre; A5 x C2 has F = Z of order 2, Phi = 1")

    u = "x.grp.nilpotent.fitting-subgroup.16"
    a6, x6 = dic6((1, 0)), dic6((0, 1))
    check(u, order(a6) == 12 and mul(x6, x6) == sub_power(a6, 6) and conj(x6, a6) == inv(a6))
    a38, y38 = c3c8((1, 0)), c3c8((0, 1))
    check(u, order(a38) == 3 and order(y38) == 8 and conj(y38, a38) == inv(a38))
    groups = [("S4", S4), ("SL2(F3)", SL23), ("C2xA4", C2xA4), ("D12", D12), ("S3xC4", S3xC4),
              ("Dic6", Dic6), ("C3:C8", C3C8)]
    for name, G in groups:
        check(u, len(G) == 24, name)
    check(u, fitting(S4) == V4 and is_s3(quotient(S4, V4)[0]))
    check(u, is_q8(fitting(SL23)) and is_cyclic(quotient(SL23, fitting(SL23))[0]))
    F = fitting(C2xA4)
    check(u, len(F) == 8 and is_abelian(F) and all(order(y) <= 2 for y in F)
          and len(quotient(C2xA4, F)[0]) == 3)
    gens12 = {"D12": r12, "S3xC4": mul(cyc(7, (0, 1, 2)), cyc(7, (3, 4, 5, 6))),
              "Dic6": a6, "C3:C8": mul(a38, mul(y38, y38))}
    invol = {"D12": 13, "S3xC4": 7, "Dic6": 1, "C3:C8": 1}
    expo = {"D12": -1, "S3xC4": 5, "Dic6": -1, "C3:C8": 5}
    for name, G in groups[3:]:
        F = fitting(G)
        g = gens12[name]
        check(u, order(g) == 12 and F == sub(G, [g]) and len(quotient(G, F)[0]) == 2, name)
        check(u, len(elements_of_order(G, 2)) == invol[name], name)
        for h in G - F:
            check(u, conj(h, g) == sub_power(g, expo[name]), name)
        split = any(order(h) == 2 for h in G - F)
        check(u, split == (name in ("D12", "S3xC4")), name)
    check(u, len(elements_of_order(C3C8, 8)) > 0 and len(elements_of_order(Dic6, 8)) == 0)
    S2 = sub(Dic6, [sub_power(a6, 3), x6])
    check(u, is_q8(S2))
    report(u, "pairs (F, G/F) for seven groups of order 24; four give (C12, C2), told apart by involutions "
              "(13, 7, 1, 1) and elements of order 8; actions k -> -k, 5k, -k, 5k")

    u = "x.grp.nilpotent.fitting-subgroup.17"
    for d in (1, 2, 3):
        n = 2 ** (d + 1)
        G, r, s = dihedral(n)
        H, K = sub(G, [r]), sub(G, [mul(r, r), s])
        check(u, is_normal(H, G) and is_normal(K, G) and is_abelian(H) and nil_class(K) == d)
        check(u, prod(H, K) == G and nil_class(G) == d + 1)
    report(u, "instances only: d = 1, 2, 3")


if __name__ == "__main__":
    check_pair()
    check_examples()
    check_false_statements()
    theorem_instances()
    check_exercises()
    print("all checks passed")
