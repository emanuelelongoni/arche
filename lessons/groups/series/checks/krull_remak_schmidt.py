"""Checks of the concrete claims in 13-krull-remak-schmidt.md.

Run from the cluster directory: python3 checks/krull_remak_schmidt.py
Plain Python, standard library only. A finite group is held as the full set of its elements,
each a permutation written as a tuple p with p[i] the image of i; products of groups act on
disjoint sets of points. Normal subgroups are found as joins of normal closures of single
elements, Remak decompositions by splitting recursively into complementary normal subgroups,
homomorphisms by trying every assignment of images to a generating set.

Nothing here checks a statement about an infinite group. A general theorem is only ever
tested on the finite groups listed in BATCH, and the lesson does not mark such a theorem as
checked by script.
"""
from itertools import product, combinations
from math import gcd, factorial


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


def order(p):
    k, q, e = 1, p, ident(len(p))
    while q != e:
        q = mul(p, q)
        k += 1
    return k


def power(p, k):
    out = ident(len(p))
    for _ in range(k):
        out = mul(p, out)
    return out


def cyc(n, *cycles):
    """The permutation of n points with the given cycles (points numbered from 0)."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def shift(p, before, after):
    """Let the permutation p act on the points before .. before+len(p)-1 of a larger set."""
    n = len(p)
    return tuple(range(before)) + tuple(x + before for x in p) + tuple(
        range(before + n, before + n + after))


def direct(*factors):
    """Generators of the direct product of groups given by (generators, degree)."""
    total = sum(n for _, n in factors)
    gens, before = [], 0
    for g, n in factors:
        gens += [shift(x, before, total - before - n) for x in g]
        before += n
    return gens, total


def C(n):
    return ([cyc(n, tuple(range(n)))], n) if n > 1 else ([ident(1)], 1)


def D(n):
    """Dihedral group of order 2n on n points: r the rotation, s a reflection."""
    r = cyc(n, tuple(range(n)))
    s = tuple((-i) % n for i in range(n))
    return [r, s], n


S3 = ([cyc(3, (0, 1, 2)), cyc(3, (0, 1))], 3)
A4 = ([cyc(4, (0, 1, 2)), cyc(4, (0, 1), (2, 3))], 4)
# Q_8 in its regular representation on the 8 elements 1, i, j, k, -1, -i, -j, -k (0..7).
_Q = {(0, 0): 0, (1, 1): 4, (2, 2): 4, (3, 3): 4, (1, 2): 3, (2, 3): 1, (3, 1): 2,
      (2, 1): 7, (3, 2): 5, (1, 3): 6}


def _qmul(a, b):
    sa, sb, a0, b0 = a // 4, b // 4, a % 4, b % 4
    if a0 == 0:
        c = b0
    elif b0 == 0:
        c = a0
    else:
        c = _Q[(a0, b0)]
    return (c % 4) + 4 * ((c // 4 + sa + sb) % 2)


Q8 = ([tuple(_qmul(1, x) for x in range(8)), tuple(_qmul(2, x) for x in range(8))], 8)


class Group:
    def __init__(self, name, spec):
        gens, n = spec
        self.name = name
        self.n = n
        self.e = ident(n)
        self.gens = gens
        self.elems = generate(gens, n)
        self._normals = None
        self._remak = {}

    def __len__(self):
        return len(self.elems)

    def conj(self, g, x):
        return mul(mul(g, x), inv(g))

    def centre(self, X=None):
        X = self.elems if X is None else X
        return frozenset(z for z in X if all(mul(z, x) == mul(x, z) for x in X))

    def normal_closure(self, x):
        gens = {self.conj(g, x) for g in self.elems}
        return generate(list(gens), self.n)

    def normals(self):
        """All normal subgroups: joins of normal closures of single elements."""
        if self._normals is None:
            found = {frozenset([self.e])} | {self.normal_closure(x) for x in self.elems}
            grew = True
            while grew:
                grew = False
                for A, B in combinations(list(found), 2):
                    J = frozenset(mul(a, b) for a in A for b in B)
                    if J not in found:
                        found.add(J)
                        grew = True
            self._normals = found
        return self._normals

    def splittings(self, X):
        """Unordered pairs {A, B} of normal subgroups other than 1 with X = A x B.

        X must be a direct factor of the group, so that its normal subgroups are the normal
        subgroups of the whole group that lie inside it."""
        out = []
        inside = [N for N in self.normals() if N < X and len(N) > 1]
        for A, B in combinations(inside, 2):
            if len(A) * len(B) == len(X) and len(A & B) == 1:
                out.append((A, B))
        return out

    def indecomposable(self, X=None):
        X = self.elems if X is None else X
        return len(X) > 1 and not self.splittings(X)

    def remak(self, X=None):
        """All Remak decompositions of the direct factor X, as frozensets of subgroups."""
        X = self.elems if X is None else X
        if X not in self._remak:
            if len(X) == 1:
                res = {frozenset()}
            else:
                sp = self.splittings(X)
                if not sp:
                    res = {frozenset([X])}
                else:
                    res = set()
                    for A, B in sp:
                        for d1 in self.remak(A):
                            for d2 in self.remak(B):
                                res.add(d1 | d2)
            self._remak[X] = res
        return self._remak[X]

    def components(self, dec):
        """For an ordered decomposition dec = [A_1, ..., A_r] of the whole group, the dict
        x -> (a_1, ..., a_r) with x = a_1 ... a_r."""
        comp = {}
        for t in product(*dec):
            x = self.e
            for a in t:
                x = mul(x, a)
            assert x not in comp
            comp[x] = t
        assert len(comp) == len(self.elems)
        return comp


def gens_of(X, n):
    """A small generating set of the subgroup X, chosen greedily."""
    gens, H = [], frozenset([ident(n)])
    for x in sorted(X, key=lambda p: (-order(p), p)):
        if x not in H:
            gens.append(x)
            H = generate(gens, n)
            if len(H) == len(X):
                break
    return gens


def extend(gens, imgs, n):
    """The homomorphism from <gens> sending gens[i] to imgs[i], as a dict, or None."""
    e = ident(n)
    m = {e: ident(len(imgs[0])) if imgs else e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g, im in zip(gens, imgs):
                y, v = mul(g, x), mul(im, m[x])
                if y in m:
                    if m[y] != v:
                        return None
                else:
                    m[y] = v
                    new.append(y)
        frontier = new
    return m


def homs(X, n, T):
    """All homomorphisms from the group X (degree n) into the set T, which must be a group."""
    gens = gens_of(X, n)
    if not gens:
        return [{ident(n): next(iter(T)) if len(T) == 1 else ident(len(next(iter(T))))}]
    out = []
    cands = [[t for t in T if order(g) % order(t) == 0] for g in gens]
    for imgs in product(*cands):
        m = extend(gens, list(imgs), n)
        if m is not None:
            out.append(m)
    return out


def is_hom(m):
    return all(m[mul(x, y)] == mul(m[x], m[y]) for x in m for y in m)


def isomorphic(X, n, Y):
    if len(X) != len(Y):
        return False
    if sorted(order(x) for x in X) != sorted(order(y) for y in Y):
        return False
    return any(len(set(m.values())) == len(X) for m in homs(X, n, Y))


def profile(X):
    return (len(X), tuple(sorted(order(x) for x in X)))


# --- the groups ----------------------------------------------------------------------

def mk(name, *factors):
    return Group(name, direct(*factors))


V4 = mk('V4', C(2), C(2))
C2C4 = mk('C2xC4', C(2), C(4))
C6C2 = mk('C6xC2', C(6), C(2))
D6 = Group('D6', D(6))
S3C2 = mk('S3xC2', S3, C(2))
S3C2C2 = mk('S3xC2xC2', S3, C(2), C(2))
S3S3 = mk('S3xS3', S3, S3)
S3A4 = mk('S3xA4', S3, A4)
S3S3C2 = mk('S3xS3xC2', S3, S3, C(2))
D4 = Group('D4', D(4))
Q8g = Group('Q8', Q8)
D4C2 = mk('D4xC2', D(4), C(2))
Q8C2 = mk('Q8xC2', Q8, C(2))
C2cubed = mk('C2^3', C(2), C(2), C(2))
C3C3 = mk('C3xC3', C(3), C(3))
C5C5 = mk('C5xC5', C(5), C(5))
S3C3 = mk('S3xC3', S3, C(3))
A4C2 = mk('A4xC2', A4, C(2))
C4C4 = mk('C4xC4', C(4), C(4))
C2C2C4 = mk('C2xC2xC4', C(2), C(2), C(4))
S3g = Group('S3', S3)
C12 = Group('C12', C(12))
C6 = Group('C6', C(6))
C4 = Group('C4', C(4))
C2 = Group('C2', C(2))
C30 = Group('C30', C(30))
D6C3 = mk('D6xC3', D(6), C(3))
S3C6 = mk('S3xC6', S3, C(6))

BATCH = [V4, C2C4, C6C2, D6, S3C2, S3C2C2, S3S3, D4, Q8g, D4C2, Q8C2, C2cubed, C3C3, S3C3,
         A4C2, C4C4, C2C2C4, S3g, C12, C6, C4, C2, C30, S3A4]


# --- central automorphisms -----------------------------------------------------------

def central_endos(G):
    """All maps x -> x z(x), z a homomorphism from G to its centre, as dicts."""
    Z = G.centre()
    return [{x: mul(x, z[x]) for x in G.elems} for z in homs(G.elems, G.n, Z)]


def central_autos(G):
    return [f for f in central_endos(G) if len(set(f.values())) == len(G)]


def all_autos(G):
    return [m for m in homs(G.elems, G.n, G.elems) if len(set(m.values())) == len(G)]


# --- the exchange procedure of the lesson --------------------------------------------

def exchange(G, Hs, Ks):
    """Run the exchange of the lesson on ordered Remak decompositions Hs, Ks of G.

    Checks every claim of the exchange theorem at each step and returns the numbering
    sigma with G = K_sigma(1) x ... x K_sigma(i) x H_(i+1) x ... x H_r for every i, and the
    automorphism theta = sum of p_sigma(i) pi_i."""
    r, s = len(Hs), len(Ks)
    assert r == s, (G.name, 'numbers of factors differ')
    compK = G.components(Ks)
    compH = G.components(Hs)
    current = list(Hs)
    sigma = []
    Z = G.centre()
    for i in range(r):
        comp = G.components(current)
        H = Hs[i]
        L = frozenset(x for x in G.elems if comp[x][i] == G.e)      # kernel of pi
        f = [{h: comp[compK[h][j]][i] for h in H} for j in range(s)]
        # the f_j are endomorphisms of H whose pointwise product is the identity
        for j in range(s):
            assert set(f[j].values()) <= H and is_hom(f[j])
            for g in H:                                             # normal on H
                for x in H:
                    assert f[j][G.conj(g, x)] == G.conj(g, f[j][x])
        for h in H:
            x = G.e
            for j in range(s):
                x = mul(x, f[j][h])
            assert x == h
        good = [j for j in range(s) if len(set(f[j].values())) == len(H)]
        assert good, (G.name, 'no composite is an automorphism')
        for j in good:
            K = Ks[j]
            assert j not in sigma                                   # the factor is new
            assert {compK[h][j] for h in H} == K                    # p_j maps H onto K_j
            assert len({compK[h][j] for h in H}) == len(H)          # injectively
            assert {comp[k][i] for k in K} == H                     # pi maps K_j onto H
            assert len(K & L) == 1 and len(K) * len(L) == len(G)    # G = K_j x L
        j = good[0]
        sigma.append(j)
        current[i] = Ks[j]
        G.components(current)                                       # still a decomposition
    assert sorted(sigma) == list(range(r))
    theta = {}
    for x in G.elems:
        y = G.e
        for i in range(r):
            y = mul(y, compK[compH[x][i]][sigma[i]])
        theta[x] = y
    assert is_hom(theta) and len(set(theta.values())) == len(G)
    assert all(mul(inv(x), theta[x]) in Z for x in G.elems)         # central
    for i in range(r):
        assert frozenset(theta[h] for h in Hs[i]) == Ks[sigma[i]]
    return sigma, theta


def check_group(G, expected=None):
    decs = G.remak()
    if expected is not None:
        assert len(decs) == expected, (G.name, len(decs))
    # every member of every decomposition is indecomposable
    for d in decs:
        for A in d:
            assert G.indecomposable(A)
    # the theorem, the exchange property and the central automorphism, for all ordered pairs
    lists = [sorted(d, key=lambda A: (len(A), sorted(A))) for d in decs]
    types = None
    for Hs in lists:
        t = sorted(profile(A) for A in Hs)
        assert types is None or t == types
        types = t
    pairs = 0
    for Hs in lists:
        for Ks in lists:
            sigma, theta = exchange(G, Hs, Ks)
            for i, j in enumerate(sigma):
                assert profile(Hs[i]) == profile(Ks[j])
            pairs += 1
    # the central automorphisms act transitively on the Remak decompositions
    ca = central_autos(G)
    first = lists[0]
    orbit = {frozenset(frozenset(a[x] for x in A) for A in first) for a in ca}
    assert orbit == set(decs), G.name
    stab = sum(1 for a in ca
               if frozenset(frozenset(a[x] for x in A) for A in first) == frozenset(first))
    assert len(ca) == stab * len(decs)
    # uniqueness criterion: one decomposition iff no non-trivial Hom(H_i, Z(H_j)), i != j
    crit = all(len(homs(A, G.n, G.centre(B))) == 1
               for A in first for B in first if A != B)
    assert crit == (len(decs) == 1), G.name
    return len(decs), len(ca), pairs


def main():
    # ---- the pair -------------------------------------------------------------------
    assert len(V4.remak()) == 3
    subs2 = [N for N in V4.normals() if len(N) == 2]
    assert len(subs2) == 3
    assert V4.remak() == {frozenset(p) for p in combinations(subs2, 2)}
    assert len(S3S3.remak()) == 1 and len(S3S3.centre()) == 1
    (only,) = S3S3.remak()
    assert sorted(len(A) for A in only) == [6, 6]
    # normal subgroups of order 6 of S3 x S3: only the two factors
    assert sum(1 for N in S3S3.normals() if len(N) == 6) == 2
    assert sorted(len(N) for N in S3S3.normals()) == [1, 3, 3, 6, 6, 9, 18, 18, 18, 36]
    assert len(S3S3.splittings(S3S3.elems)) == 1
    assert sorted(len(N) for N in S3S3.normals()) == [1, 3, 3, 6, 6, 9, 18, 18, 18, 36]
    assert len(S3S3.splittings(S3S3.elems)) == 1
    print('grp.series.pair-decompositions-of-v4-and-of-s3-times-s3: ok')

    # ---- the theorems, on instances -------------------------------------------------
    expected = {'V4': 3, 'C2xC4': 4, 'C6xC2': 3, 'D6': 2, 'S3xC2': 2, 'S3xC2xC2': 12,
                'S3xS3': 1, 'D4': 1, 'Q8': 1, 'D4xC2': 8, 'C2^3': 28, 'C3xC3': 6,
                'S3xC3': 1, 'S3': 1, 'C12': 1, 'C6': 1, 'C4': 1, 'C2': 1, 'C30': 1,
                'S3xA4': 1}
    counts, total_pairs = {}, 0
    for G in BATCH:
        nd, nc, pairs = check_group(G, expected.get(G.name))
        counts[G.name] = (nd, nc)
        total_pairs += pairs
    print('grp.series.exchange-property, grp.series.krull-remak-schmidt, '
          'grp.series.remak-decompositions-and-central-automorphisms: instances ok '
          '(%d groups, %d ordered pairs of decompositions)' % (len(BATCH), total_pairs))
    print('   decompositions / central automorphisms:',
          ', '.join('%s %d/%d' % (k, v[0], v[1]) for k, v in counts.items()))

    # ---- central automorphisms ------------------------------------------------------
    for G in [V4, C2C4, S3g, D4, Q8g, S3C2, D6, C4, C2, C6, S3C3, A4C2]:
        Z = G.centre()
        autos = all_autos(G)
        inner = [{x: G.conj(g, x) for x in G.elems} for g in G.elems]
        cen = []
        for a in autos:
            c1 = all(mul(inv(x), a[x]) in Z for x in G.elems)
            c2 = all(all(a[c[x]] == c[a[x]] for x in G.elems) for c in inner)
            assert c1 == c2
            if c1:
                cen.append(a)
        ca = central_autos(G)
        assert {tuple(sorted(a.items())) for a in cen} == {tuple(sorted(a.items())) for a in ca}
        # kernel of id + z is the set of central c with z(c) = c^-1
        for f in central_endos(G):
            ker = {x for x in G.elems if f[x] == G.e}
            assert ker <= Z
            assert is_hom(f)
            for g in G.elems:
                for x in G.elems:
                    assert f[G.conj(g, x)] == G.conj(g, f[x])
    print('grp.series.central-automorphism: instances ok (12 groups)')
    got = {G.name: (len(homs(G.elems, G.n, G.centre())), len(central_autos(G)))
           for G in [D4, Q8g, S3C2, D6, C2C4, V4, S3g, C2, C4]}
    assert got == {'D4': (4, 4), 'Q8': (4, 4), 'S3xC2': (4, 2), 'D6': (4, 2),
                   'C2xC4': (32, 8), 'V4': (16, 6), 'S3': (1, 1), 'C2': (2, 1),
                   'C4': (4, 2)}, got
    # in D4 and Q8 the central automorphisms are the inner ones, and form a Klein group
    for G in [D4, Q8g]:
        ca = {tuple(sorted(a.items())) for a in central_autos(G)}
        inn = {tuple(sorted((x, G.conj(g, x)) for x in G.elems)) for g in G.elems}
        assert ca == inn and len(ca) == 4
        for a in central_autos(G):
            assert all(a[a[x]] == x for x in G.elems)
    print('grp.series.eg-central-automorphisms-of-small-groups: ok')

    # D6 = <r^2, s> x <r^3> = <r^2, sr> x <r^3>, and the central automorphism r -> r, s -> s r^3
    r, s = D6.gens
    r2, r3 = power(r, 2), power(r, 3)
    Sa = generate([r2, s], 6)
    Sb = generate([r2, mul(s, r)], 6)
    Zc = generate([r3], 6)
    assert D6.centre() == Zc
    assert D6.remak() == {frozenset([Sa, Zc]), frozenset([Sb, Zc])}
    theta = extend([r, s], [r, mul(s, r3)], 6)
    assert theta is not None and len(set(theta.values())) == 12
    assert frozenset(theta[x] for x in Sa) == Sb and all(theta[z] == z for z in Zc)
    assert all(mul(inv(x), theta[x]) in Zc for x in D6.elems)
    assert mul(s, r3) in Sb and mul(s, r3) == mul(mul(s, r), r2)
    print('grp.series.eg-two-decompositions-of-d6: ok')

    # ---- the exchange in C2 x C4 ----------------------------------------------------
    a, b = C2C4.gens
    b2, b3 = power(b, 2), power(b, 3)
    ab, ab2, ab3 = mul(a, b), mul(a, b2), mul(a, b3)
    Ha, Hb = generate([a], 6), generate([b], 6)
    K1, K2 = generate([ab2], 6), generate([ab], 6)
    assert C2C4.remak() == {frozenset([Ha, Hb]), frozenset([Ha, K2]),
                            frozenset([K1, Hb]), frozenset([K1, K2])}
    compK = C2C4.components([K1, K2])
    compH = C2C4.components([Hb, Ha])
    assert compK[b] == (ab2, ab3) and compK[a] == (ab2, b2)
    f1 = {h: compH[compK[h][0]][0] for h in Hb}
    f2 = {h: compH[compK[h][1]][0] for h in Hb}
    assert f1[b] == b2 and f2[b] == b3
    assert all(f1[f1[h]] == C2C4.e for h in Hb)            # f1 is nilpotent
    assert set(f2.values()) == Hb                          # f2 is an automorphism
    C2C4.components([K2, Ha])
    C2C4.components([K2, K1])
    sigma, theta = exchange(C2C4, [Hb, Ha], [K1, K2])
    assert sigma == [1, 0] and theta[b] == ab3 and theta[a] == ab2
    print('grp.series.eg-exchange-in-c2-times-c4: ok')

    # ---- unique as subgroups --------------------------------------------------------
    for G in [S3S3, S3A4]:
        assert len(G.centre()) == 1 and len(G.remak()) == 1 and len(central_autos(G)) == 1
    print('grp.series.eg-decompositions-unique-as-subgroups: ok (S3xS3, S3xA4)')

    # ---- cancellation ---------------------------------------------------------------
    # groups G with G x C2 isomorphic to D6: only S3 among the groups of order 6
    assert isomorphic(S3C2.elems, S3C2.n, D6.elems)
    assert not isomorphic(C6C2.elems, C6C2.n, D6.elems)
    print('grp.series.eg-cancellation-used: ok')

    # ---- false statements -----------------------------------------------------------
    # V4: the subgroup <ab> is a direct factor and is not a product of members of {<a>,<b>}
    a, b = V4.gens
    Aa, Bb, AB = generate([a], 4), generate([b], 4), generate([mul(a, b)], 4)
    assert frozenset([AB, Bb]) in V4.remak() and frozenset([Aa, Bb]) in V4.remak()
    assert AB not in (frozenset([V4.e]), Aa, Bb, V4.elems)
    print('grp.series.false-factors-are-unique-as-subgroups, '
          'grp.series.false-direct-factor-is-a-product-of-given-factors: ok')
    # V4 = <a> x <b> = <b> x <a>: <b> is isomorphic to <a> and cannot replace <a>
    assert len(Bb & Bb) != 1 and len(Aa) == len(Bb)
    # in V4 any two Remak decompositions share a subgroup; in C2 x C4 two share none
    assert all(d1 & d2 for d1 in V4.remak() for d2 in V4.remak())
    assert any(not (d1 & d2) for d1 in C2C4.remak() for d2 in C2C4.remak())
    assert not (frozenset([Ha, Hb]) & frozenset([K1, K2]))
    for G in [C2, Group('C3', C(3)), C4, V4, Group('C5', C(5)), C6, S3g, Group('C7', C(7))]:
        assert all(d1 & d2 for d1 in G.remak() for d2 in G.remak())
    print('grp.series.false-two-decompositions-share-a-factor: ok')
    # D4 = <r> x| <s> = <s, r^2> x| <rs>
    r, s = D4.gens
    R, S_ = generate([r], 4), generate([s], 4)
    W, T = generate([s, power(r, 2)], 4), generate([mul(r, s)], 4)
    for N, Q in [(R, S_), (W, T)]:
        assert N in D4.normals() and len(N & Q) == 1 and len(N) * len(Q) == 8
    assert sorted(order(x) for x in R) == [1, 2, 4, 4]
    assert sorted(order(x) for x in W) == [1, 2, 2, 2]
    assert len(S_) == 2 and len(T) == 2
    print('grp.series.false-semidirect-decompositions-are-unique: ok')
    # x -> x z(x) need not be bijective: C2 with z the identity
    f = {x: mul(x, x) for x in C2.elems}
    assert set(f.values()) == {C2.e}
    print('grp.series.false-every-central-endomorphism-is-an-automorphism: ok')

    # ---- abelian groups: counting solutions of x^(p^k) = e ---------------------------
    def killed(orders, m):
        n = 1
        for q in orders:
            n *= gcd(q, m)
        return n

    def brute(orders, m):
        return sum(1 for t in product(*[range(q) for q in orders])
                   if all((m * x) % q == 0 for x, q in zip(t, orders)))

    for orders in [(2, 4), (2, 2, 4), (4, 4), (2, 8), (3, 9, 2), (4, 3, 3), (2, 2, 2, 9), (8, 3)]:
        for p in (2, 3):
            for k in range(0, 4):
                assert brute(orders, p ** k) == killed(orders, p ** k)
            for k in range(1, 4):
                ratio = killed(orders, p ** k) // killed(orders, p ** (k - 1))
                assert ratio == p ** sum(1 for q in orders if q % p ** k == 0)
    # C4 x C4 and C2 x Q8: the same numbers of elements of each order
    assert profile(C4C4.elems) == profile(Q8C2.elems) == (16, (1,) + (2,) * 3 + (4,) * 12)
    assert not isomorphic(C4C4.elems, C4C4.n, Q8C2.elems)
    print('grp.series.krull-remak-schmidt-for-finite-abelian-groups: counts ok on 8 lists')

    # ---- exercises ------------------------------------------------------------------
    assert (len(V4.remak()), len(C2C4.remak()), len(C6C2.remak())) == (3, 4, 3)
    # C6 x C2 = <c> x <d>: <c^2> with any two of <c^3>, <d>, <c^3 d>
    c, d = C6C2.gens
    assert order(c) == 6 and order(d) == 2
    P3 = generate([power(c, 2)], C6C2.n)
    twos = [generate([x], C6C2.n) for x in (power(c, 3), d, mul(power(c, 3), d))]
    assert C6C2.remak() == {frozenset([P3, U, W]) for U, W in combinations(twos, 2)}
    assert [x for x in C6C2.elems if order(x) == 3] and \
        {x for x in C6C2.elems if order(x) == 3} == {power(c, 2), power(c, 4)}
    # C2 x C4: the elements of order 4 and of order 2
    a_, b_ = C2C4.gens
    assert {x for x in C2C4.elems if order(x) == 4} == {b_, power(b_, 3), mul(a_, b_), mul(a_, power(b_, 3))}
    assert {x for x in C2C4.elems if order(x) == 2} == {a_, power(b_, 2), mul(a_, power(b_, 2))}
    print('x.grp.series.krull-remak-schmidt.01: ok')
    assert (len(D6.remak()), len(S3C2C2.remak())) == (2, 12)
    assert len(central_autos(S3C2C2)) == 24 and len(S3C2C2.centre()) == 4
    print('x.grp.series.krull-remak-schmidt.02: ok')
    # 04: inner automorphisms that are central <-> second centre
    for G in [D4, Q8g, S3g, D6, D4C2, A4C2]:
        Z = G.centre()
        for g in G.elems:
            central = all(mul(inv(x), G.conj(g, x)) in Z for x in G.elems)
            second = all(mul(mul(inv(x), inv(g)), mul(x, g)) in Z for x in G.elems)
            assert central == second
    print('x.grp.series.krull-remak-schmidt.04: instances ok')
    # 07, 08: C2 x D4 against C2 x Q8; D6 x C3 against S3 x C6
    def hom_counts(G):
        E = G.elems
        c2 = sum(1 for x in E if mul(x, x) == G.e)
        c4 = sum(1 for x in E if power(x, 4) == G.e)
        v4 = sum(1 for x in E for y in E
                 if mul(x, x) == G.e and mul(y, y) == G.e and mul(x, y) == mul(y, x))
        return c2, c4, v4
    assert hom_counts(D4C2) == (12, 16, 112) and hom_counts(Q8C2) == (4, 16, 16)
    assert hom_counts(D4) == (6, 8, 28) and hom_counts(Q8g) == (2, 8, 4)
    assert not isomorphic(D4C2.elems, D4C2.n, Q8C2.elems)
    assert profile(D6C3.elems) == profile(S3C6.elems)
    assert isomorphic(D6C3.elems, D6C3.n, S3C6.elems)
    print('x.grp.series.krull-remak-schmidt.07, .08: ok')
    # 09 (e): a central automorphism fixes every commutator
    for G in [D4, Q8g, D6, D4C2, C2C4]:
        for a in central_autos(G):
            for x in G.elems:
                for y in G.elems:
                    c = mul(mul(x, y), mul(inv(x), inv(y)))
                    assert a[c] == c
    print('x.grp.series.krull-remak-schmidt.09: ok')
    # 12: C_p x C_p has (p+1)p/2 Remak decompositions
    assert [len(G.remak()) for G in (V4, C3C3, C5C5)] == [3, 6, 15]
    assert len(C12.remak()) == 1 and len(C30.remak()) == 1 and len(C4C4.remak()) > 1
    print('x.grp.series.krull-remak-schmidt.12: ok')
    # 13: in V4 the projections onto <a> along <b> and along <ab> do not commute
    a, b = V4.gens
    c1 = V4.components([Aa, Bb])
    c2 = V4.components([Aa, AB])
    pi1 = {x: c1[x][0] for x in V4.elems}
    p1 = {x: c2[x][0] for x in V4.elems}
    assert pi1[p1[b]] == a and p1[pi1[b]] == V4.e
    print('x.grp.series.krull-remak-schmidt.13: ok')
    # 14
    assert len(D6.remak()) == 2 and len(S3C3.remak()) == 1 and len(S3C3.centre()) == 3
    assert len(C3C3.remak()) == 6
    print('x.grp.series.krull-remak-schmidt.14: ok')
    # 16: Z(G) <= G' in D4 and Q8, every id + z is an automorphism, composition is addition
    for G in [D4, Q8g]:
        Z = G.centre()
        der = generate([mul(mul(x, y), mul(inv(x), inv(y))) for x in G.elems for y in G.elems], G.n)
        assert Z <= der
        zs = homs(G.elems, G.n, Z)
        assert len(zs) == 4 == len(central_autos(G))
        for z in zs:
            for w in zs:
                lhs = {x: mul(mul(x, w[x]), z[mul(x, w[x])]) for x in G.elems}
                rhs = {x: mul(mul(x, z[x]), w[x]) for x in G.elems}
                assert lhs == rhs
    print('x.grp.series.krull-remak-schmidt.16: ok')
    # 17: C4 x C6, C2 x C12, C24, C2 x C2 x C6
    lists = {'C4xC6': (4, 2, 3), 'C2xC12': (2, 4, 3), 'C24': (8, 3), 'C2xC2xC6': (2, 2, 2, 3)}
    assert sorted(lists['C4xC6']) == sorted(lists['C2xC12'])
    assert len({tuple(sorted(v)) for v in lists.values()}) == 3
    G1, G2 = mk('C4xC6', C(4), C(6)), mk('C2xC12', C(2), C(12))
    G3, G4 = Group('C24', C(24)), mk('C2xC2xC6', C(2), C(2), C(6))
    assert profile(G1.elems) == profile(G2.elems)
    assert len({profile(G.elems) for G in (G1, G3, G4)}) == 3
    print('x.grp.series.krull-remak-schmidt.17: ok')
    # 19: S3^a x C2^b has 2^(ab) |GL_b(2)| / b! Remak decompositions
    def gl2(bb):
        n = 1
        for i in range(bb):
            n *= 2 ** bb - 2 ** i
        return n
    for (aa, bb, G) in [(1, 1, S3C2), (1, 2, S3C2C2), (2, 1, S3S3C2), (0, 2, V4),
                        (0, 3, C2cubed), (2, 0, S3S3), (1, 0, S3g)]:
        want = 2 ** (aa * bb) * gl2(bb) // factorial(bb)
        assert len(G.remak()) == want, (G.name, len(G.remak()), want)
        assert len(central_autos(G)) == 2 ** (aa * bb) * gl2(bb)
    print('x.grp.series.krull-remak-schmidt.19: ok')
    # 18: D4 x C2 has 8 Remak decompositions, each with a factor D4 and a factor C2
    assert len(D4C2.remak()) == 8
    for d in D4C2.remak():
        assert sorted(len(A) for A in d) == [2, 8]
        big = max(d, key=len)
        assert isomorphic(big, D4C2.n, D4.elems)
    Zc = D4C2.centre()
    assert len(Zc) == 4
    idx2 = [N for N in D4C2.normals() if len(N) == 8]
    r2 = power(D4C2.gens[0], 2)
    assert len(idx2) == 7 and all(r2 in N for N in idx2)
    cs = [c for c in Zc if order(c) == 2 and c != r2]
    assert len(cs) == 2
    for c in cs:
        assert sum(1 for N in idx2 if c not in N) == 4
    assert {N for N in idx2 if cs[0] not in N} == {N for N in idx2 if cs[1] not in N}
    assert D4C2.remak() == {frozenset([N, generate([c], D4C2.n)])
                            for c in cs for N in idx2 if c not in N}
    print('grp.series.eg-cancellation-identifies-a-complement: ok')
    # automorphism counts quoted in the example on three abelian groups
    assert (len(all_autos(V4)), len(all_autos(C2C4)), len(all_autos(C6C2))) == (6, 8, 12)
    for G, want in [(V4, 2), (C2C4, 2), (C6C2, 4)]:
        first = next(iter(G.remak()))
        stab = sum(1 for a in all_autos(G)
                   if frozenset(frozenset(a[x] for x in A) for A in first) == first)
        assert stab == want
    print('grp.series.eg-remak-decompositions-of-three-abelian-groups: ok')
    print('x.grp.series.krull-remak-schmidt.05: ok (table of central automorphisms)')
    print('all checks passed')


if __name__ == '__main__':
    main()
