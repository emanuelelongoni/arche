"""Checks of the concrete claims in 14-mixed-sheet.md.

Run from the cluster directory: python3 checks/mixed_sheet.py
Plain Python, standard library only. A finite group is held as the full set of its elements,
each a permutation written as a tuple p with p[i] the image of i (points are numbered from 0
here and from 1 in the lesson). Products are composed right to left, as in the lesson:
mul(a, b) applies b first. Direct products act on disjoint sets of points; the matrix groups
over F_3 act on the eight non-zero vectors of F_3^2.

Normal subgroups are found as joins of normal closures of single elements; composition
series by descending through maximal normal subgroups; chief series as the maximal chains
of normal subgroups; automorphisms and endomorphisms by trying every assignment of images
to a generating set.

Nothing here checks a statement about an infinite group. A general theorem is only ever
tested on the finite groups listed below, and the lesson does not mark such a theorem as
checked by script.
"""
from itertools import product, combinations
from math import comb


# --- permutation arithmetic ----------------------------------------------------------

def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    out = [0] * len(a)
    for i, x in enumerate(a):
        out[x] = i
    return tuple(out)


def conj(g, x):
    """g x g^{-1}."""
    return mul(mul(g, x), inv(g))


def comm(a, b):
    """a b a^{-1} b^{-1}."""
    return mul(mul(a, b), mul(inv(a), inv(b)))


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles, written with the labels 1..n."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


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


def order(x):
    e = ident(len(x))
    k, y = 1, x
    while y != e:
        y = mul(y, x)
        k += 1
    return k


def degree(H):
    return len(next(iter(H)))


def trivial(H):
    return frozenset([ident(degree(H))])


_gens = {}


def small_gens(H):
    H = frozenset(H)
    if H not in _gens:
        n = degree(H)
        gens, span = [], frozenset([ident(n)])
        for x in sorted(H, key=lambda t: (-order(t), t)):
            if x not in span:
                gens.append(x)
                span = generate(gens, n)
                if len(span) == len(H):
                    break
        _gens[H] = gens
    return _gens[H]


def classes(H):
    gens = small_gens(H)
    left, out = set(H), []
    while left:
        x = next(iter(left))
        cl, frontier = {x}, [x]
        while frontier:
            new = []
            for y in frontier:
                for g in gens:
                    z = conj(g, y)
                    if z not in cl:
                        cl.add(z)
                        new.append(z)
            frontier = new
        out.append(frozenset(cl))
        left -= cl
    return out


def join(A, B):
    if A <= B:
        return B
    if B <= A:
        return A
    return generate(small_gens(A) + small_gens(B), degree(A))


_normals = {}


def normal_subgroups(H):
    """All normal subgroups of the group H, smallest first."""
    H = frozenset(H)
    if H not in _normals:
        n = degree(H)
        basic = {generate(list(cl), n) for cl in classes(H)}
        found = set(basic) | {trivial(H)}
        changed = True
        while changed:
            changed = False
            for A in list(found):
                for B in basic:
                    J = join(A, B)
                    if J not in found:
                        found.add(J)
                        changed = True
        _normals[H] = sorted(found, key=lambda N: (len(N), sorted(N)))
    return _normals[H]


def is_normal_in(N, H):
    return N <= H and all(conj(g, x) in N for g in small_gens(H) for x in small_gens(N))


def maximal_normal(H):
    proper = [N for N in normal_subgroups(H) if N != H]
    return [M for M in proper if not any(M < K for K in proper)]


def minimal_normal(H):
    nontrivial = [N for N in normal_subgroups(H) if len(N) > 1]
    return [M for M in nontrivial if not any(K < M for K in nontrivial)]


def socle(H):
    S = trivial(H)
    for M in minimal_normal(H):
        S = join(S, M)
    return S


def radical(H):
    """The intersection of the maximal normal subgroups (H itself if there are none)."""
    R = frozenset(H)
    for M in maximal_normal(H):
        R = R & M
    return R


_count = {}


def count_comp_series(H):
    H = frozenset(H)
    if len(H) == 1:
        return 1
    if H not in _count:
        _count[H] = sum(count_comp_series(M) for M in maximal_normal(H))
    return _count[H]


def all_comp_series(H):
    H = frozenset(H)
    if len(H) == 1:
        return [[H]]
    return [[H] + rest for M in maximal_normal(H) for rest in all_comp_series(M)]


def comp_factor_orders(H):
    H, out = frozenset(H), []
    while len(H) > 1:
        M = maximal_normal(H)[0]
        out.append(len(H) // len(M))
        H = M
    return sorted(out)


def comp_length(H):
    return len(comp_factor_orders(H))


def subnormal_subgroups(G):
    G = frozenset(G)
    seen, frontier = {G}, [G]
    while frontier:
        new = []
        for H in frontier:
            for N in normal_subgroups(H):
                if N not in seen:
                    seen.add(N)
                    new.append(N)
        frontier = new
    return seen


def chains(family, top, bottom):
    """All unrefinable chains from top down to bottom inside the family of subgroups."""
    fam = [L for L in family if bottom <= L <= top]

    def below(X):
        c = [L for L in fam if L < X]
        return [L for L in c if not any(L < K for K in c)]

    def rec(X):
        if X == bottom:
            return [[X]]
        return [[X] + r for Y in below(X) for r in rec(Y)]

    return rec(top)


def chief_series(G):
    return chains(normal_subgroups(G), frozenset(G), trivial(G))


def chief_length(G):
    return len(chief_series(G)[0]) - 1


def indices(chain):
    return [len(a) // len(b) for a, b in zip(chain, chain[1:])]


def central_factor(G, H, K):
    """Is H/K contained in the centre of G/K?"""
    return all(comm(g, h) in K for g in small_gens(G) for h in small_gens(H))


def n_central(G, chain):
    return sum(central_factor(G, a, b) for a, b in zip(chain, chain[1:]))


def decompositions(G):
    """Unordered pairs of non-trivial normal subgroups H, K with G = H x K."""
    G = frozenset(G)
    proper = [N for N in normal_subgroups(G) if 1 < len(N) < len(G)]
    return [(H, K) for H, K in combinations(proper, 2)
            if len(H) * len(K) == len(G) and len(H & K) == 1]


def indecomposable(G):
    return len(G) > 1 and not decompositions(G)


def remak(G):
    """The Remak decompositions of G as sets of subgroups (empty set of factors for G = 1)."""
    G = frozenset(G)
    if len(G) == 1:
        return {frozenset()}
    if indecomposable(G):
        return {frozenset([G])}
    out = set()
    for H, K in decompositions(G):
        for a in remak(H):
            for b in remak(K):
                out.add(a | b)
    return out


def n_remak_factors(G):
    sizes = {len(r) for r in remak(G)}
    assert len(sizes) == 1          # Krull-Remak-Schmidt, on this instance
    return sizes.pop()


def is_simple(H):
    return len(H) > 1 and len(normal_subgroups(H)) == 2


def homs(G, target, bijective=False):
    """All homomorphisms from G to target, as dicts."""
    G = frozenset(G)
    gens = small_gens(G)
    e = ident(degree(G))
    listed, parent, frontier = [e], {e: None}, [e]
    while frontier:
        new = []
        for x in frontier:
            for i, g in enumerate(gens):
                y = mul(g, x)
                if y not in parent:
                    parent[y] = (i, x)
                    new.append(y)
                    listed.append(y)
        frontier = new
    assert len(parent) == len(G)
    et = ident(degree(target))
    cands = []
    for g in gens:
        o = order(g)
        if bijective:
            cands.append([h for h in target if order(h) == o])
        else:
            cands.append([h for h in target if o % order(h) == 0])
    out = []
    for imgs in product(*cands):
        phi = {e: et}
        for y in listed[1:]:
            i, x = parent[y]
            phi[y] = mul(imgs[i], phi[x])
        if all(phi[mul(g, y)] == mul(imgs[i], phi[y]) for i, g in enumerate(gens) for y in listed):
            if not bijective or len(set(phi.values())) == len(G):
                out.append(phi)
    return out


_auts = {}


def automorphisms(G):
    G = frozenset(G)
    if G not in _auts:
        _auts[G] = homs(G, G, bijective=True)
    return _auts[G]


def endomorphisms(G):
    return homs(G, frozenset(G))


def invariant_subgroups(G, maps):
    return [N for N in normal_subgroups(G) if all(all(f[x] in N for x in small_gens(N)) for f in maps)]


def characteristic_subgroups(G):
    return invariant_subgroups(G, automorphisms(G))


def characteristic_series(G):
    return chains(characteristic_subgroups(G), frozenset(G), trivial(G))


def is_normal_endo(G, f):
    return all(f[conj(g, x)] == conj(g, f[x]) for g in small_gens(G) for x in G)


def elementary_abelian_quotient(H, K):
    """Is H/K abelian of prime exponent (or trivial)?"""
    q = len(H) // len(K)
    if q == 1:
        return True
    p = min(d for d in range(2, q + 1) if q % d == 0)
    while q % p == 0:
        q //= p
    if q != 1:
        return False
    gens = small_gens(H)
    powers_ok = all(_power(x, p) in K for x in H)
    return powers_ok and all(comm(a, b) in K for a in gens for b in gens)


def _power(x, k):
    y = ident(len(x))
    for _ in range(k):
        y = mul(y, x)
    return y


def setprod(A, B):
    return frozenset(mul(a, b) for a in A for b in B)


# --- the groups -----------------------------------------------------------------------

def direct(*parts):
    """Generators of the direct product of permutation groups given as (degree, generators)."""
    n, gens = 0, []
    for m, gs in parts:
        gens = [tuple(g) + tuple(range(n, n + m)) for g in gens] + \
               [tuple(range(n)) + tuple(x + n for x in g) for g in gs]
        n += m
    return n, gens


def group(*parts):
    n, gens = direct(*parts)
    return generate(gens, n)


def cyclic(k):
    return (k, [cyc(k, tuple(range(1, k + 1)))])


def matrices(p, mats):
    """2x2 matrices over F_p as permutations of the non-zero vectors."""
    vecs = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    idx = {v: i for i, v in enumerate(vecs)}

    def perm(m):
        (a, b), (c, d) = m
        return tuple(idx[((a * x + b * y) % p, (c * x + d * y) % p)] for (x, y) in vecs)

    return (len(vecs), [perm(m) for m in mats])


TRIV = (1, [])
S3 = (3, [cyc(3, (1, 2, 3)), cyc(3, (1, 2))])
D4 = (4, [cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))])                  # r, s
Q8 = (8, [cyc(8, (1, 2, 3, 4), (5, 6, 7, 8)), cyc(8, (1, 5, 3, 7), (2, 8, 4, 6))])
A4 = (4, [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
S4 = (4, [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))])
V4REG = (4, [cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))])
A5 = (5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (1, 2, 3))])
S5 = (5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (1, 2))])
D5 = (5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4))])
D6 = (6, [cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))])    # r, s
D7 = (7, [cyc(7, (1, 2, 3, 4, 5, 6, 7)), cyc(7, (2, 7), (3, 6), (4, 5))])
DIC3 = (7, [cyc(7, (1, 2, 3)), cyc(7, (2, 3), (4, 5, 6, 7))])
SL23 = matrices(3, [((1, 1), (0, 1)), ((0, 2), (1, 0))])
GL23 = matrices(3, [((1, 1), (0, 1)), ((0, 2), (1, 0)), ((1, 0), (0, 2))])
HEIS3 = (9, [cyc(9, (1, 2, 3), (4, 5, 6), (7, 8, 9)), cyc(9, (1, 4, 7))])

SMALL = {   # every group of order at most 15, by order (the completeness of this list is quoted)
    1: [('1', group(TRIV))],
    2: [('C2', group(cyclic(2)))],
    3: [('C3', group(cyclic(3)))],
    4: [('C4', group(cyclic(4))), ('V4', group(cyclic(2), cyclic(2)))],
    5: [('C5', group(cyclic(5)))],
    6: [('C6', group(cyclic(6))), ('S3', group(S3))],
    7: [('C7', group(cyclic(7)))],
    8: [('C8', group(cyclic(8))), ('C4xC2', group(cyclic(4), cyclic(2))),
        ('C2^3', group(cyclic(2), cyclic(2), cyclic(2))), ('D4', group(D4)), ('Q8', group(Q8))],
    9: [('C9', group(cyclic(9))), ('C3xC3', group(cyclic(3), cyclic(3)))],
    10: [('C10', group(cyclic(10))), ('D5', group(D5))],
    11: [('C11', group(cyclic(11)))],
    12: [('C12', group(cyclic(12))), ('C6xC2', group(cyclic(6), cyclic(2))), ('A4', group(A4)),
         ('D6', group(D6)), ('Dic3', group(DIC3))],
    13: [('C13', group(cyclic(13)))],
    14: [('C14', group(cyclic(14))), ('D7', group(D7))],
    15: [('C15', group(cyclic(15)))],
}
MORE = [('C16', group(cyclic(16))), ('C2^4', group(cyclic(2), cyclic(2), cyclic(2), cyclic(2))),
        ('D4xC2', group(D4, cyclic(2))), ('S4', group(S4)), ('C2xA4', group(cyclic(2), A4)),
        ('SL2(3)', group(SL23)), ('S3xS3', group(S3, S3)), ('GL2(3)', group(GL23)),
        ('A5', group(A5)), ('C30xC2', group(cyclic(30), cyclic(2))), ('S5', group(S5)),
        ('A5xC2', group(A5, cyclic(2))), ('Heis(3)', group(HEIS3))]
BATCH = [g for n in sorted(SMALL) for g in SMALL[n]] + MORE


def element_orders(G):
    out = {}
    for x in G:
        out[order(x)] = out.get(order(x), 0) + 1
    return out


def omega(n):
    k, d = 0, 2
    while n > 1:
        while n % d == 0:
            n //= d
            k += 1
        d += 1
    return k


def completely_reducible_by_factors(G):
    return all(is_simple(H) for r in remak(G) for H in r)


def every_normal_is_direct_factor(G):
    G = frozenset(G)
    Ns = normal_subgroups(G)
    return all(any(len(N) * len(K) == len(G) and len(N & K) == 1 for K in Ns) for N in Ns)


def main():
    s4, c2a4, sl = group(S4), group(cyclic(2), A4), group(SL23)

    # --- grp.series.pair-s4-and-c2-times-a4 and grp.series.eg-three-groups-of-order-24 ----
    for G in (s4, c2a4, sl):
        assert len(G) == 24 and comp_factor_orders(G) == [2, 2, 2, 3]
    assert [len(N) for N in normal_subgroups(s4)] == [1, 4, 12, 24]
    assert [len(N) for N in normal_subgroups(c2a4)] == [1, 2, 4, 8, 12, 24]
    assert [len(N) for N in normal_subgroups(sl)] == [1, 2, 8, 24]
    assert [indices(c) for c in chief_series(s4)] == [[2, 3, 4]]
    assert sorted(indices(c) for c in chief_series(c2a4)) == [[2, 3, 4], [3, 2, 4], [3, 4, 2]]
    assert [indices(c) for c in chief_series(sl)] == [[3, 4, 2]]
    for G in (s4, c2a4, sl):      # every chief factor is elementary abelian: C_2, C_3 or V_4
        for c in chief_series(G):
            assert all(elementary_abelian_quotient(a, b) for a, b in zip(c, c[1:]))
    assert [n_central(s4, c) for c in chief_series(s4)] == [1]
    assert {n_central(c2a4, c) for c in chief_series(c2a4)} == {2}
    assert [n_central(sl, c) for c in chief_series(sl)] == [2]
    assert (len(socle(s4)), len(socle(c2a4)), len(socle(sl))) == (4, 8, 2)
    assert [len(M) for M in minimal_normal(c2a4)] == [2, 4]
    assert indecomposable(s4) and indecomposable(sl) and not indecomposable(c2a4)
    assert [sorted(len(H) for H in r) for r in remak(c2a4)] == [[2, 12]]
    assert (count_comp_series(s4), count_comp_series(c2a4), count_comp_series(sl)) == (3, 24, 3)
    assert (chief_length(s4), chief_length(c2a4), chief_length(sl)) == (3, 3, 3)
    assert element_orders(s4) == {1: 1, 2: 9, 3: 8, 4: 6}
    assert element_orders(sl) == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
    # the top factor of S_4 is central, the factor A_4/V_4 is not; in C_2 x A_4 the factor of order 3 is
    c = chief_series(s4)[0]
    assert [central_factor(s4, a, b) for a, b in zip(c, c[1:])] == [True, False, False]
    c = chief_series(sl)[0]
    assert [central_factor(sl, a, b) for a, b in zip(c, c[1:])] == [True, False, True]
    for c in chief_series(c2a4):
        for a, b in zip(c, c[1:]):
            assert central_factor(c2a4, a, b) == (len(a) // len(b) != 4)
    print('grp.series.pair-s4-and-c2-times-a4: ok')
    print('grp.series.eg-three-groups-of-order-24: ok')

    # --- grp.series.eg-characteristic-series-of-small-groups ------------------------------
    v4, c4c2, q8, d4, d4c2 = (group(cyclic(2), cyclic(2)), group(cyclic(4), cyclic(2)), group(Q8),
                              group(D4), group(D4, cyclic(2)))
    assert [len(N) for N in characteristic_subgroups(v4)] == [1, 4] and len(automorphisms(v4)) == 6
    assert [len(N) for N in characteristic_subgroups(c4c2)] == [1, 2, 4, 8]
    assert len(automorphisms(c4c2)) == 8
    assert [len(N) for N in characteristic_subgroups(q8)] == [1, 2, 8] and len(automorphisms(q8)) == 24
    assert [len(N) for N in characteristic_subgroups(d4)] == [1, 2, 4, 8] and len(automorphisms(d4)) == 8
    assert [len(N) for N in characteristic_subgroups(d4c2)] == [1, 2, 4, 8, 16]
    assert len(automorphisms(d4c2)) == 64
    assert [len(c) - 1 for G in (v4, c4c2, q8, d4, d4c2) for c in characteristic_series(G)] == [1, 3, 2, 3, 4]
    assert [chief_length(G) for G in (v4, c4c2, q8, d4, d4c2)] == [2, 3, 3, 3, 4]
    # in D_4 x C_2: the characteristic subgroups are 1 < G' < Z(G) < <elements of order 4> < G
    ch = characteristic_subgroups(d4c2)
    centre = frozenset(z for z in d4c2 if all(mul(z, g) == mul(g, z) for g in small_gens(d4c2)))
    derived = generate([comm(a, b) for a in d4c2 for b in d4c2], degree(d4c2))
    by4 = generate([x for x in d4c2 if order(x) == 4], degree(d4c2))
    assert ch == sorted([trivial(d4c2), derived, centre, by4, d4c2], key=len)
    assert (len(derived), len(centre), len(by4)) == (2, 4, 8)
    # G > Z(G) > 1 has two factors isomorphic to V_4, and it can be refined
    assert elementary_abelian_quotient(d4c2, centre) and elementary_abelian_quotient(centre, trivial(d4c2))
    assert len(d4c2) // len(centre) == 4
    # C_4 x C_2: squares, and elements of order at most 2
    sq = frozenset(mul(x, x) for x in c4c2)
    om = frozenset(x for x in c4c2 if order(x) <= 2)
    assert characteristic_subgroups(c4c2) == sorted([trivial(c4c2), sq, om, c4c2], key=len)
    print('grp.series.eg-characteristic-series-of-small-groups: ok')

    # --- instance tests of the three theorems (not marked script in the lesson) ---------
    for name, G in BATCH:
        n = len(G)
        r = 0 if n == 1 else n_remak_factors(G)
        c = chief_length(G)
        l = comp_length(G)
        assert r <= c <= l <= omega(n) and 2 ** l <= n, name
        assert (2 ** l == n) == (set(comp_factor_orders(G)) <= {2}), name
        assert {len(ch) - 1 for ch in chief_series(G)} == {c}, name
        # completely reducible: three descriptions agree, and agree with r = l and with radical = 1
        cr = completely_reducible_by_factors(G)
        assert cr == every_normal_is_direct_factor(G) == (socle(G) == G) == (r == l), name
        assert cr == (len(radical(G)) == 1) == (r == c), name
        # longest chain of subnormal subgroups has length l(G), and every unrefinable one too
        if n <= 24:
            sub = subnormal_subgroups(G)
            lens = {len(ch) - 1 for ch in chains(sub, frozenset(G), trivial(G))}
            assert lens == {l}, name
            assert len(chains(sub, frozenset(G), trivial(G))) == count_comp_series(G), name
    print('grp.series.length-inequalities: tested on %d groups (instances only)' % len(BATCH))
    print('grp.series.completely-reducible-groups: tested on %d groups (instances only)' % len(BATCH))
    tested = 0
    for name, G in BATCH:
        if len(G) > 30 and name not in ('GL2(3)', 'S5'):
            continue
        series = characteristic_series(G)
        assert len({len(c) for c in series}) == 1, name
        assert len(series[0]) - 1 <= chief_length(G), name
        if name != 'S5':
            for c in series:
                assert all(elementary_abelian_quotient(a, b) for a, b in zip(c, c[1:])), name
        tested += 1
    s5 = group(S5)
    assert [indices(c) for c in characteristic_series(s5)] == [[2, 60]]
    print('grp.series.characteristic-series: tested on %d groups (instances only)' % tested)

    # --- grp.series.eg-completely-reducible-groups-of-small-order -------------------------
    for n in sorted(SMALL):
        crs = [name for name, G in SMALL[n] if every_normal_is_direct_factor(G)]
        assert len(crs) == 1, (n, crs)
        # it is the abelian group whose Sylow subgroups are elementary abelian
        G = dict(SMALL[n])[crs[0]]
        assert all(mul(a, b) == mul(b, a) for a in small_gens(G) for b in small_gens(G))
        assert all(order(x) % (q * q) != 0 for x in G for q in (2, 3))      # element orders are squarefree
    assert [name for name, G in SMALL[12] if every_normal_is_direct_factor(G)] == ['C6xC2']
    a5, c30c2 = group(A5), group(cyclic(30), cyclic(2))
    assert len(a5) == len(c30c2) == 60
    assert every_normal_is_direct_factor(a5) and every_normal_is_direct_factor(c30c2)
    assert is_simple(a5) and sorted(len(H) for H in next(iter(remak(c30c2)))) == [2, 2, 3, 5]
    print('grp.series.eg-completely-reducible-groups-of-small-order: ok (orders 1 to 15, and the two of order 60)')

    # --- grp.series.eg-reading-the-lattice-of-normal-subgroups (D_6) ----------------------
    d6 = group(D6)
    r6, s6 = D6[1][0], D6[1][1]
    Ns = normal_subgroups(d6)
    assert [len(N) for N in Ns] == [1, 2, 3, 6, 6, 6, 12]
    cyc6 = generate([r6], 6)
    r2s = generate([mul(r6, r6), s6], 6)
    r2rs = generate([mul(r6, r6), mul(r6, s6)], 6)
    z6 = generate([_power(r6, 3)], 6)
    c3 = generate([mul(r6, r6)], 6)
    assert set(Ns) == {trivial(d6), z6, c3, cyc6, r2s, r2rs, d6}
    assert len(chief_series(d6)) == 4 and chief_length(d6) == 3
    assert socle(d6) == cyc6 and set(minimal_normal(d6)) == {z6, c3}
    assert {frozenset(p) for p in decompositions(d6)} == {frozenset([r2s, z6]), frozenset([r2rs, z6])}
    assert len(remak(d6)) == 2
    print('grp.series.eg-reading-the-lattice-of-normal-subgroups: ok')

    # --- false statements ---------------------------------------------------------------
    c4 = group(cyclic(4))
    N = [X for X in normal_subgroups(c4) if len(X) == 2]
    assert len(N) == 1 and comp_factor_orders(c4) == [2, 2]
    assert [H for H in normal_subgroups(c4) if len(H) == 2 and len(H & N[0]) == 1] == []
    for n in range(1, 4):
        for name, G in SMALL[n]:
            assert comp_length(G) <= 1
    print('grp.series.false-length-two-means-a-product: ok')
    a4 = group(A4)
    assert [len(N) for N in normal_subgroups(a4)] == [1, 4, 12] and comp_length(a4) == 3
    assert chief_length(a4) == 2
    for n in range(1, 12):
        for name, G in SMALL[n]:
            assert chief_length(G) == comp_length(G), name
    for name, G in SMALL[12]:
        assert (chief_length(G) == comp_length(G)) == (name != 'A4')
    print('grp.series.false-normal-series-with-simple-factors-exists: ok')
    r, s = D4[1]
    r2 = mul(r, r)
    Z, M, S = generate([r2], 4), generate([r2, s], 4), generate([s], 4)
    assert is_normal_in(M, d4) and is_normal_in(Z, M) and is_normal_in(S, M)
    assert len(Z & S) == 1 and setprod(Z, S) == M
    assert indecomposable(d4) and is_normal_in(Z, d4)
    a, b = small_gens(c4c2)[0], [x for x in c4c2 if order(x) == 2 and x != mul(small_gens(c4c2)[0], small_gens(c4c2)[0])][0]
    assert order(a) == 4
    Nn = generate([mul(a, a)], degree(c4c2))
    assert not any(len(K) == 4 and len(K & Nn) == 1 for K in normal_subgroups(c4c2))
    for n in range(1, 8):
        for name, G in SMALL[n]:
            for Mm in normal_subgroups(G):
                if Mm != G:
                    assert len(Mm) < 4      # too small to be decomposable
    print('grp.series.false-direct-factor-of-a-normal-subgroup-is-a-direct-factor: ok')

    # --- Exercise 1 (true or false) -------------------------------------------------------
    for name, G in BATCH:                                   # (a)
        if indecomposable(G) and chief_length(G) == 2 and comp_length(G) == 2:
            assert len(chief_series(G)) == 1, name
    s3 = group(S3)                                          # (b)
    a3 = generate([S3[1][0]], 3)
    t = generate([S3[1][1]], 3)
    assert [len(N) for N in normal_subgroups(s3)] == [1, 3, 6] and setprod(a3, t) == s3 and len(a3 & t) == 1
    assert not every_normal_is_direct_factor(s3)
    for name, G in BATCH:                                   # (c)
        if len(G) > 1 and len(G) <= 30:
            last = characteristic_series(G)[0][-2]
            assert len(last) > 1 and elementary_abelian_quotient(last, trivial(G)), name
    f = [phi for phi in endomorphisms(v4) if len(set(phi.values())) == 2
         and frozenset(phi.values()) == frozenset(x for x in v4 if phi[x] == ident(4))]   # (d)
    assert f and all(is_normal_endo(v4, phi) for phi in f)
    for name, G in BATCH:                                   # (e)
        if len(G) <= 24:
            for H in normal_subgroups(G):
                for K in normal_subgroups(G):
                    assert comp_length(setprod(H, K)) + comp_length(H & K) == comp_length(H) + comp_length(K)
    sgp, rsgp = generate([s], 4), generate([mul(r, s)], 4)   # (f)
    sub_d4 = subnormal_subgroups(d4)
    assert sgp in sub_d4 and rsgp in sub_d4 and join(sgp, rsgp) == d4 and len(sgp & rsgp) == 1
    assert comp_length(d4) + 0 != 1 + 1
    assert chief_length(d4) == chief_length(q8) == 3 and len(socle(d4)) == len(socle(q8)) == 2   # (g)
    assert indecomposable(d4) and indecomposable(q8)
    assert element_orders(d4) != element_orders(q8)
    assert (count_comp_series(d4), count_comp_series(q8)) == (7, 3)
    print('x.grp.series.mixed-sheet.01: ok')

    # --- Exercise 2 (the five groups of order 12) -----------------------------------------
    table = {}
    for name, G in SMALL[12]:
        cs = chief_series(G)
        table[name] = (chief_length(G), len(socle(G)), n_remak_factors(G),
                       n_central(G, cs[0]), len(cs), count_comp_series(G), len(remak(G)))
        assert len({n_central(G, c) for c in cs}) == 1
    assert table == {'C12': (3, 6, 2, 3, 3, 3, 1), 'C6xC2': (3, 12, 3, 3, 9, 9, 3),
                     'D6': (3, 6, 2, 2, 4, 4, 2), 'Dic3': (3, 6, 1, 2, 2, 2, 1),
                     'A4': (2, 4, 1, 1, 1, 3, 1)}, table
    print('x.grp.series.mixed-sheet.02: ok')

    # --- Exercise 3 (every composition series is a chief series) --------------------------
    def t_group(G):
        return all(is_normal_in(H, frozenset(G)) for H in subnormal_subgroups(G))

    def all_series_chief(G):
        return all(all(is_normal_in(H, frozenset(G)) for H in c) for c in all_comp_series(G))

    for name, G in BATCH:
        if len(G) <= 24:
            assert t_group(G) == all_series_chief(G), name
    verdict = {name: t_group(G) for name, G in BATCH}
    assert verdict['Q8'] and verdict['S3'] and not verdict['D4'] and not verdict['A4'] and not verdict['S4']
    assert verdict['D6'] and verdict['C2^3']
    print('x.grp.series.mixed-sheet.03: ok')

    # --- Exercise 4 (the grid of two chief series of C_2 x A_4) ---------------------------
    Ns = {len(N): N for N in normal_subgroups(c2a4) if len(N) not in (4, 8)}
    Zc = Ns[2]
    A = Ns[12]
    V = [N for N in normal_subgroups(c2a4) if len(N) == 4][0]
    ZV = [N for N in normal_subgroups(c2a4) if len(N) == 8][0]
    T = trivial(c2a4)
    Hs = [c2a4, A, V, T]
    Ks = [c2a4, ZV, Zc, T]
    Hgrid = [[len(setprod(Hs[i + 1], Hs[i] & Ks[j])) for j in range(4)] for i in range(3)]
    Kgrid = [[len(setprod(Ks[j + 1], Ks[j] & Hs[i])) for i in range(4)] for j in range(3)]
    assert Hgrid == [[24, 24, 24, 12], [12, 4, 4, 4], [4, 4, 1, 1]], Hgrid
    assert Kgrid == [[24, 24, 8, 8], [8, 8, 8, 2], [2, 1, 1, 1]], Kgrid
    hf = {(i, j): Hgrid[i][j] // Hgrid[i][j + 1] for i in range(3) for j in range(3)}
    kf = {(j, i): Kgrid[j][i] // Kgrid[j][i + 1] for j in range(3) for i in range(3)}
    assert all(hf[(i, j)] == kf[(j, i)] for i in range(3) for j in range(3))
    assert {k: v for k, v in hf.items() if v > 1} == {(0, 2): 2, (1, 0): 3, (2, 1): 4}
    print('x.grp.series.mixed-sheet.04: ok')

    # --- Exercise 6 (example hunt) --------------------------------------------------------
    assert (n_remak_factors(c2a4), chief_length(c2a4), comp_length(c2a4)) == (2, 3, 4)
    for n in range(1, 16):
        for name, G in SMALL[n]:
            assert comp_length(G) < 4
    assert all(chief_length(G) == comp_length(G) == 4 for name, G in MORE[:3])    # three groups of order 16
    for name, G in BATCH:
        if chief_length(G) == 1:
            assert comp_length(G) == 1, name
    assert len(chief_series(a4)) == 1 and count_comp_series(a4) == 3
    assert len(chief_series(s4)) == 1 and count_comp_series(s4) == 3
    print('x.grp.series.mixed-sheet.06: ok (the witness A_5 x A_5 of part (c) is not built)')

    # --- Exercise 7 (a normal subgroup A_5 of index 2) ------------------------------------
    a5c2 = group(A5, cyclic(2))
    for G, expect in ((s5, 1), (a5c2, 2)):
        N = [X for X in normal_subgroups(G) if len(X) == 60]
        assert len(N) == 1 and is_simple(N[0])
        C = frozenset(g for g in G if all(mul(g, x) == mul(x, g) for x in small_gens(N[0])))
        assert len(C) == expect and len(C & N[0]) == 1
    assert len([z for z in s5 if all(mul(z, g) == mul(g, z) for g in small_gens(s5))]) == 1
    assert len(socle(s5)) == 60 and len(socle(a5c2)) == 120
    print('x.grp.series.mixed-sheet.07: ok')

    # --- Exercise 8 (composition lengths for four sets of operators) ----------------------
    c6c2 = group(cyclic(6), cyclic(2))
    got = {}
    for name, G in (('D4', d4), ('Q8', q8), ('A4', a4), ('C6xC2', c6c2), ('D6', d6)):
        fi = invariant_subgroups(G, endomorphisms(G))
        fl = {len(c) - 1 for c in chains(fi, frozenset(G), trivial(G))}
        cl = {len(c) - 1 for c in characteristic_series(G)}
        assert len(fl) == 1 and len(cl) == 1
        got[name] = (comp_length(G), chief_length(G), cl.pop(), fl.pop(), sorted(len(N) for N in fi))
    assert got == {'D4': (3, 3, 3, 2, [1, 2, 8]), 'Q8': (3, 3, 2, 2, [1, 2, 8]),
                   'A4': (3, 2, 2, 2, [1, 4, 12]), 'C6xC2': (3, 3, 2, 2, [1, 3, 4, 12]),
                   'D6': (3, 3, 3, 2, [1, 3, 12])}, got
    assert [len(N) for N in characteristic_subgroups(d6)] == [1, 2, 3, 6, 12]
    assert [len(N) for N in characteristic_subgroups(c6c2)] == [1, 3, 4, 12]
    print('x.grp.series.mixed-sheet.08: ok')

    # --- Exercise 9 (find the flaw): A_4 has one chief series and three composition series
    v = [N for N in normal_subgroups(a4) if len(N) == 4][0]
    assert len(normal_subgroups(v)) == 5 and len([N for N in normal_subgroups(a4) if N < v]) == 1
    print('x.grp.series.mixed-sheet.09: ok')

    # --- Exercise 10 (the intersection of the maximal normal subgroups) -------------------
    c12 = group(cyclic(12))
    assert [(len(radical(G)), len(socle(G))) for G in (s4, d4, c12, sl)] == [(12, 4), (2, 2), (2, 6), (8, 2)]
    for name, G in BATCH:
        R = radical(G)
        for N in normal_subgroups(G):
            # G/N completely reducible iff the maximal normal subgroups above N meet in N
            above = [M for M in maximal_normal(G) if N <= M]
            meet = frozenset(G)
            for M in above:
                meet &= M
            if meet == N:
                assert R <= N
    print('x.grp.series.mixed-sheet.10: ok')

    # --- Exercise 11 (the action on composition series) -----------------------------------
    def orbits_on_series(G):
        series = [tuple(c) for c in all_comp_series(G)]
        left, out = set(series), []
        while left:
            c = next(iter(left))
            orb = {tuple(frozenset(conj(g, x) for x in H) for H in c) for g in G}
            out.append(orb)
            left -= orb
        return series, out

    series, orbs = orbits_on_series(d4)
    assert len(series) == 7 and sorted(len(o) for o in orbs) == [1, 1, 1, 2, 2]
    series, orbs = orbits_on_series(s4)
    assert len(series) == 3 and [len(o) for o in orbs] == [3]
    stab = [g for g in s4 if tuple(frozenset(conj(g, x) for x in H) for H in series[0]) == series[0]]
    assert len(stab) == 8
    pgroups = [(2, d4), (2, q8), (2, c4c2), (2, group(cyclic(2), cyclic(2), cyclic(2))), (2, d4c2),
               (2, group(cyclic(8))), (3, group(cyclic(3), cyclic(3))), (3, group(cyclic(9), cyclic(3))),
               (3, group(HEIS3)), (2, group(Q8, cyclic(2)))]
    for p, P in pgroups:
        series, orbs = orbits_on_series(P)
        fixed = sum(1 for o in orbs if len(o) == 1)
        assert fixed == len(chief_series(P))
        assert len(series) % p == 1 and fixed % p == 1
        idx_p = [M for M in maximal_normal(P)]
        assert all(len(P) // len(M) == p for M in idx_p) and len(idx_p) % p == 1
    assert count_comp_series(d4c2) == 75 and len(chief_series(d4c2)) == 27
    print('x.grp.series.mixed-sheet.11: ok')

    # --- Exercise 13 (V_4 x C_3 x A_5) ----------------------------------------------------
    big = group(V4REG, cyclic(3), A5)
    assert len(big) == 720
    Nb = normal_subgroups(big)
    assert len(Nb) == 20 and len(subnormal_subgroups(big)) == 20
    assert len(chief_series(big)) == 36 and count_comp_series(big) == 36
    assert chief_length(big) == comp_length(big) == 4 and len(remak(big)) == 3
    assert socle(big) == big
    # the normal subgroups fixed by conjugation with (1 2 3) and (1 2) on the points of V_4
    n = degree(big)
    outer = [cyc(n, (1, 2, 3)), cyc(n, (1, 2))]
    assert all(frozenset(conj(g, x) for x in big) == big for g in outer)
    fixed = [N for N in Nb if all(frozenset(conj(g, x) for x in N) == N for g in outer)]
    assert sorted(len(N) for N in fixed) == sorted([1, 4, 3, 60, 12, 240, 180, 720])
    assert {len(c) - 1 for c in chains(fixed, big, trivial(big))} == {3}
    assert len(chains(fixed, big, trivial(big))) == 6
    print('x.grp.series.mixed-sheet.13: ok')

    # --- Exercise 16 (no composition factor in common) ------------------------------------
    def products_only(H, K):
        G = group(H, K)
        nH = H[0]
        one_h, one_k = ident(nH), ident(K[0])
        for U in subnormal_subgroups(G):
            A = frozenset(x[:nH] for x in U if x[nH:] == tuple(range(nH, nH + K[0])))
            B = frozenset(x[nH:] for x in U if x[:nH] == one_h)
            if len(A) * len(B) != len(U):
                return False
        return True

    a5s3 = group(A5, S3)
    assert products_only(A5, cyclic(2)) and products_only(A5, S3) and products_only(S3, cyclic(5))
    assert count_comp_series(a5c2) == comb(2, 1) * 1 * 1 == 2
    assert count_comp_series(a5s3) == comb(3, 1) * 1 * 1 == 3
    assert count_comp_series(group(cyclic(6))) == 2 and count_comp_series(group(cyclic(12))) == 3
    assert count_comp_series(group(cyclic(30))) == 6
    s3c2 = group(S3, cyclic(2))
    assert not products_only(S3, cyclic(2)) and count_comp_series(s3c2) == 4 != comb(3, 1)
    assert count_comp_series(group(S5, cyclic(2))) == 4
    assert count_comp_series(c2a4) == 24 != comb(4, 1) * 3
    print('x.grp.series.mixed-sheet.16: ok')

    # --- Exercise 18 (GL_2(F_3)) ----------------------------------------------------------
    gl = group(GL23)
    assert len(gl) == 48 and comp_factor_orders(gl) == [2, 2, 2, 2, 3]
    assert sorted(len(c) for c in classes(gl)) == [1, 1, 6, 6, 6, 8, 8, 12]
    assert [len(N) for N in normal_subgroups(gl)] == [1, 2, 8, 24, 48]
    cs = chief_series(gl)
    assert [indices(c) for c in cs] == [[2, 3, 4, 2]]
    assert [central_factor(gl, a, b) for a, b in zip(cs[0], cs[0][1:])] == [True, False, False, True]
    assert all(elementary_abelian_quotient(a, b) for a, b in zip(cs[0], cs[0][1:]))
    assert len(socle(gl)) == 2 and indecomposable(gl) and count_comp_series(gl) == 3
    assert [len(N) for N in characteristic_subgroups(gl)] == [1, 2, 8, 24, 48]
    assert element_orders(gl) == {1: 1, 2: 13, 3: 8, 4: 6, 6: 8, 8: 12}
    print('x.grp.series.mixed-sheet.18: ok')

    # --- Exercise 19 (normal endomorphisms), the case k = 1 and the abelian contrast ------
    ne = [f for f in endomorphisms(a5) if is_normal_endo(a5, f)]
    assert len(ne) == 2
    assert sum(1 for f in endomorphisms(v4) if is_normal_endo(v4, f)) == 16
    ne = [f for f in endomorphisms(group(S3, S3)) if is_normal_endo(group(S3, S3), f)]
    assert len(ne) == 4      # S_3 x S_3 is not covered by the exercise; recorded in the doubts file
    print('x.grp.series.mixed-sheet.19: ok (k = 1 only, for A_5)')

    # --- Exercise 20 (closure properties) -------------------------------------------------
    assert not every_normal_is_direct_factor(a4) and not every_normal_is_direct_factor(c4)
    for name, G in BATCH:
        if every_normal_is_direct_factor(G):
            assert all(every_normal_is_direct_factor(N) for N in normal_subgroups(G)), name
            if len(G) <= 60:
                assert all(is_normal_in(H, frozenset(G)) for H in subnormal_subgroups(G)), name
    print('x.grp.series.mixed-sheet.20: ok')

    # --- Exercise 21 (the subnormal subgroups form a lattice) -----------------------------
    counts = {}
    for name, G in (('D4', d4), ('A4', a4), ('S4', s4), ('D6', d6), ('SL2(3)', sl), ('C2xA4', c2a4)):
        sub = subnormal_subgroups(G)
        counts[name] = len(sub)
        for H in sub:
            for K in sub:
                assert (H & K) in sub and join(H, K) in sub
            for N in normal_subgroups(G):
                assert setprod(H, N) in sub
    assert counts['D4'] == 10 and counts['A4'] == 6 and counts['S4'] == 7
    assert setprod(sgp, rsgp) != join(sgp, rsgp) and len(setprod(sgp, rsgp)) == 4
    top = generate([r2, s], 4)                 # the pentagon 1 < <s> < <r^2, s>, <rs>, D_4
    assert sgp < top and join(sgp, rsgp) == d4 and len(top & rsgp) == 1 and join(top, rsgp) == d4
    print('x.grp.series.mixed-sheet.21: ok')

    # --- Exercise 22 (characteristic series of abelian p-groups) --------------------------
    expect = {(2, 2): 1, (4, 2): 3, (4, 4): 2, (8, 2): 4, (8, 4): 5, (3, 3): 1, (9, 3): 3,
              (4, 2, 2): 3, (2, 2, 2): 1, (8, 8): 3}
    for parts, want in expect.items():
        G = group(*[cyclic(k) for k in parts])
        lens = {len(c) - 1 for c in characteristic_series(G)}
        assert lens == {want}, (parts, lens)
    print('x.grp.series.mixed-sheet.22: ok')

    # --- Exercise 23 (which groups of order at most 16 attain the bounds) -----------------
    for n in sorted(SMALL):
        for name, G in SMALL[n]:
            r = 0 if n == 1 else n_remak_factors(G)
            c, l = chief_length(G), comp_length(G)
            assert (c == l) == (name != 'A4'), name
            assert (2 ** l == n) == (n in (1, 2, 4, 8)), name
            assert (r == c) == every_normal_is_direct_factor(G), name
            if r == c and 2 ** l == n:
                assert name in ('1', 'C2', 'V4', 'C2^3'), name
    for name, G in MORE[:3]:
        assert chief_length(G) == comp_length(G) == 4
    assert n_remak_factors(MORE[1][1]) == 4 and n_remak_factors(MORE[0][1]) == 1
    print('x.grp.series.mixed-sheet.23: ok (orders 1 to 15 in full; three of the groups of order 16)')

    # --- Exercises 5, 12, 14, 15, 17: the finite facts they quote --------------------------
    klein = generate([r2, s], 4)
    assert [len(X) for X in minimal_normal(d4)] == [2] and is_normal_in(klein, d4) and len(socle(d4)) == 2
    assert every_normal_is_direct_factor(klein) and not klein <= socle(d4)      # <r^2, s> is a Klein four-group
    print('x.grp.series.mixed-sheet.15: ok')
    print('all checks passed')


if __name__ == '__main__':
    main()
