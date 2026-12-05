"""Checks of the concrete claims in 04-schreier-refinement.md.

Run from the cluster directory: python3 checks/schreier_refinement.py
Plain Python, no libraries. A group is a list of elements with a multiplication.
Permutations are tuples on 0..n-1 and are written 1-based in the lesson; they compose
right to left, as in the lesson: (st)(i) = s(t(i)). The cyclic groups Z/N are written
additively, as in the lesson, with elements 0..N-1.
"""
from itertools import combinations, product
from math import gcd


# --- small machinery ---------------------------------------------------------------

class Group:
    def __init__(self, elements, mul, name):
        self.elements = list(elements)
        self.mul = mul
        self.name = name
        self.e = next(x for x in self.elements if all(mul(x, y) == y for y in self.elements))
        self._inv = {x: next(y for y in self.elements if mul(x, y) == self.e) for x in self.elements}
        self.all = frozenset(self.elements)
        self.one = frozenset([self.e])

    def inv(self, x):
        return self._inv[x]

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def gen(self, gens):
        out = {self.e}
        frontier = [self.e]
        gens = list(gens)
        while frontier:
            nxt = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in out:
                        out.add(y)
                        nxt.append(y)
            frontier = nxt
        return frozenset(out)

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def is_subgroup(self, S):
        return self.e in S and all(self.mul(a, self.inv(b)) in S for a in S for b in S)

    def is_normal(self, H, K):
        """H is a normal subgroup of K."""
        return H <= K and all(self.conj(k, h) in H for k in K for h in H)

    def prod(self, A, B):
        return frozenset(self.mul(a, b) for a in A for b in B)

    def subgroups(self):
        """All subgroups: start from the cyclic ones and close under joins with them."""
        gens = {}
        for x in self.elements:
            gens.setdefault(self.gen([x]), [x])
        cyclic = set(gens)
        subs = dict(gens)
        frontier = list(cyclic)
        while frontier:
            H = frontier.pop()
            for C in cyclic:
                if not C <= H:
                    J = self.gen(subs[H] + gens[C])
                    if J not in subs:
                        subs[J] = subs[H] + gens[C]
                        frontier.append(J)
        return set(subs)

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elements for b in self.elements)


def perm_group(gens, n, name):
    mul = lambda p, q: tuple(p[q[i]] for i in range(n))
    ident = tuple(range(n))
    elts, frontier = {ident}, [ident]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in elts:
                    elts.add(y)
                    nxt.append(y)
        frontier = nxt
    return Group(sorted(elts), mul, name)


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles (each a tuple of 1-based points)."""
    p = list(range(n))
    for c in cycles:
        c = [x - 1 for x in c]
        for a, b in zip(c, c[1:] + c[:1]):
            p[a] = b
    return tuple(p)


def zmod(n):
    return Group(range(n), lambda a, b: (a + b) % n, f"Z/{n}")


def direct(G, H):
    elts = [(g, h) for g in G.elements for h in H.elements]
    return Group(elts, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), f"{G.name} x {H.name}")


def quaternions():
    # elements (sign, unit) with unit in 1, i, j, k
    table = {('1', u): (1, u) for u in '1ijk'}
    table.update({(u, '1'): (1, u) for u in '1ijk'})
    for u in 'ijk':
        table[(u, u)] = (-1, '1')
    table.update({('i', 'j'): (1, 'k'), ('j', 'k'): (1, 'i'), ('k', 'i'): (1, 'j'),
                  ('j', 'i'): (-1, 'k'), ('k', 'j'): (-1, 'i'), ('i', 'k'): (-1, 'j')})

    def mul(x, y):
        s, u = table[(x[1], y[1])]
        return (x[0] * y[0] * s, u)
    return Group([(s, u) for s in (1, -1) for u in '1ijk'], mul, "Q8")


def quotient_signature(G, A, B):
    """(order, sorted element orders) of the factor A/B; B must be normal in A."""
    assert G.is_normal(B, A)
    cosets = {frozenset(G.mul(a, b) for b in B) for a in A}
    orders = []
    for C in cosets:
        a = next(iter(C))
        k, y = 1, a
        while y not in B:
            y, k = G.mul(y, a), k + 1
        orders.append(k)
    return (len(cosets), tuple(sorted(orders)))


def sig_name(sig):
    n, orders = sig
    names = {(1, (1,)): "1", (2, (1, 2)): "C2", (3, (1, 3, 3)): "C3", (4, (1, 2, 4, 4)): "C4",
             (4, (1, 2, 2, 2)): "V4", (5, (1, 5, 5, 5, 5)): "C5", (6, (1, 2, 2, 2, 3, 3)): "S3",
             (6, (1, 2, 3, 3, 6, 6)): "C6", (12, (1, 2, 2, 2) + (3,) * 8): "A4"}
    return names.get(sig, f"order {n}")


def grid(G, Hs, Ks):
    """The grid of two subnormal series (lists of subgroups from G down to 1).

    Checks every claim of the refinement-grid theorem in this instance and returns the
    two refined series H*, K* with their factor names, in order.
    """
    m, n = len(Hs) - 1, len(Ks) - 1
    assert m >= 1 and n >= 1
    for S in (Hs, Ks):
        assert S[0] == G.all and S[-1] == G.one
        assert all(G.is_normal(S[t + 1], S[t]) for t in range(len(S) - 1))
    Hij = {(i, j): G.prod(Hs[i + 1], Hs[i] & Ks[j]) for i in range(m) for j in range(n + 1)}
    Kji = {(j, i): G.prod(Ks[j + 1], Ks[j] & Hs[i]) for j in range(n) for i in range(m + 1)}
    for (i, j), T in Hij.items():
        assert G.is_subgroup(T) and Hs[i + 1] <= T <= Hs[i]
    for (j, i), T in Kji.items():
        assert G.is_subgroup(T) and Ks[j + 1] <= T <= Ks[j]
    for i in range(m):
        assert Hij[(i, 0)] == Hs[i] and Hij[(i, n)] == Hs[i + 1]
    for j in range(n):
        assert Kji[(j, 0)] == Ks[j] and Kji[(j, m)] == Ks[j + 1]
    for i in range(m):
        for j in range(n):
            A, A1 = Hij[(i, j)], Hij[(i, j + 1)]
            B, B1 = Kji[(j, i)], Kji[(j, i + 1)]
            X = Hs[i] & Ks[j]
            Y = G.prod(Hs[i + 1] & Ks[j], Hs[i] & Ks[j + 1])
            assert G.is_normal(A1, A) and G.is_normal(B1, B) and G.is_normal(Y, X)
            # perspectivity of each wing with the body X/Y: X <= A, A = A1 X, Y = A1 cap X
            assert X <= A and G.prod(A1, X) == A and (A1 & X) == Y
            assert X <= B and G.prod(B1, X) == B and (B1 & X) == Y
            assert quotient_signature(G, A, A1) == quotient_signature(G, X, Y) == quotient_signature(G, B, B1)
    Hstar = [Hij[(i, j)] for i in range(m) for j in range(n)] + [G.one]
    Kstar = [Kji[(j, i)] for j in range(n) for i in range(m)] + [G.one]
    hf = [sig_name(quotient_signature(G, Hstar[t], Hstar[t + 1])) for t in range(m * n)]
    kf = [sig_name(quotient_signature(G, Kstar[t], Kstar[t + 1])) for t in range(m * n)]
    # the bijection i n + j -> j m + i matches isomorphic factors
    for i in range(m):
        for j in range(n):
            assert hf[i * n + j] == kf[j * m + i]
    assert sorted(hf) == sorted(kf)
    return Hstar, Kstar, hf, kf


def reduce(series):
    out = [series[0]]
    for T in series[1:]:
        if T != out[-1]:
            out.append(T)
    return out


def maximal_chains(G, subs=None):
    """Every unrefinable chain of subgroups from G down to 1, as a list of subgroups."""
    subs = list(subs or G.subgroups())
    cover = {}
    for H in subs:
        below = [K for K in subs if K < H]
        cover[H] = [K for K in below if not any(K < L < H for L in below)]
    out = []

    def rec(chain):
        if len(chain[-1]) == 1:
            out.append(chain)
            return
        for K in cover[chain[-1]]:
            rec(chain + [K])
    rec([G.all])
    return out


def done(unit):
    print("ok", unit)


# --- the standard small groups -------------------------------------------------------

S4 = perm_group([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))], 4, "S4")
A4 = S4.gen([cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
V4 = S4.gen([cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))])
dt12 = S4.gen([cyc(4, (1, 2), (3, 4))])
dt13 = S4.gen([cyc(4, (1, 3), (2, 4))])
assert len(S4.elements) == 24 and len(A4) == 12 and len(V4) == 4

r, s = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = perm_group([r, s], 4, "D4")
mul4 = D4.mul
r2, r3 = mul4(r, r), mul4(r, mul4(r, r))
rs, r2s, r3s = mul4(r, s), mul4(r2, s), mul4(r3, s)
# grp.series.eg-grid-in-d4, x.grp.series.schreier-refinement.03: the products, composing right to left
assert rs == cyc(4, (1, 2), (3, 4)) and r2 == cyc(4, (1, 3), (2, 4)) and r2s == cyc(4, (1, 3)) and r3s == cyc(4, (1, 4), (2, 3))
R = D4.gen([r])
R2 = D4.gen([r2])
Ls = D4.gen([r2, s])      # <r^2, s>
Lrs = D4.gen([r2, rs])    # <r^2, rs>
S_ = D4.gen([s])
RS_ = D4.gen([rs])


# --- grp.series.pair-z12-and-s4 -------------------------------------------------------
Z12 = zmod(12)
sub = lambda G, d: G.gen([d % len(G.elements)])   # the subgroup <d> of Z/N
H, K, hf, kf = grid(Z12, [Z12.all, sub(Z12, 2), Z12.one], [Z12.all, sub(Z12, 3), Z12.one])
assert H == [Z12.all, Z12.all, sub(Z12, 2), sub(Z12, 6), Z12.one]
assert K == [Z12.all, Z12.all, sub(Z12, 3), sub(Z12, 6), Z12.one]
assert hf == ["1", "C2", "C3", "C2"] and kf == ["1", "C3", "C2", "C2"]
assert reduce(H) == [Z12.all, sub(Z12, 2), sub(Z12, 6), Z12.one]
assert reduce(K) == [Z12.all, sub(Z12, 3), sub(Z12, 6), Z12.one]
# the original series are not equivalent: factors C2, C6 against C3, C4
assert [sig_name(quotient_signature(Z12, Z12.all, sub(Z12, 2))), sig_name(quotient_signature(Z12, sub(Z12, 2), Z12.one))] == ["C2", "C6"]
assert [sig_name(quotient_signature(Z12, Z12.all, sub(Z12, 3))), sig_name(quotient_signature(Z12, sub(Z12, 3), Z12.one))] == ["C3", "C4"]
H, K, hf, kf = grid(S4, [S4.all, A4, S4.one], [S4.all, V4, S4.one])
assert H == [S4.all, A4, A4, V4, S4.one] and K == [S4.all, A4, V4, V4, S4.one]
assert hf == ["C2", "1", "C3", "V4"] and kf == ["C2", "C3", "1", "V4"]
assert reduce(H) == reduce(K) == [S4.all, A4, V4, S4.one]
assert sig_name(quotient_signature(S4, S4.all, V4)) == "S3" and sig_name(quotient_signature(S4, A4, S4.one)) == "A4"
done("grp.series.pair-z12-and-s4")

# --- grp.series.butterfly-grid (the remark on normality: an instance only) ------------
H, K, hf, kf = grid(D4, [D4.all, D4.one], [D4.all, Ls, S_, D4.one])
assert H[:3] == [D4.all, Ls, S_] and not D4.is_normal(S_, D4.all)
print("instance", "grp.series.butterfly-grid (H_{0,j} = K_j for H = (G >= 1); <s> not normal in D4)")

# --- grp.series.eg-grid-in-d4 ---------------------------------------------------------
H, K, hf, kf = grid(D4, [D4.all, R, D4.one], [D4.all, Ls, S_, D4.one])
assert H == [D4.all, D4.all, D4.all, R, R2, D4.one, D4.one]
assert K == [D4.all, D4.all, Ls, Ls, S_, D4.one, D4.one]
assert hf == ["1", "1", "C2", "C2", "C2", "1"] and kf == ["1", "C2", "1", "C2", "C2", "1"]
assert not D4.is_normal(S_, D4.all) and D4.is_normal(S_, Ls)
# subnormality: <r> has index 2 in D4, and each term of K has index 2 in the one before;
# 1 has index 4 in <r>, and is normal there as in every group
assert len(D4.all) == 2 * len(R) and D4.is_normal(R, D4.all) and len(R) == 4 * len(D4.one) and D4.is_normal(D4.one, R)
assert len(D4.all) == 2 * len(Ls) == 4 * len(S_) == 8 * len(D4.one)
assert D4.is_normal(Ls, D4.all) and D4.is_normal(D4.one, S_)
assert R2 == frozenset([D4.e, r2]) and Ls == frozenset([D4.e, r2, s, r2s])
# cell (0, 2): D4/<r> and <s>/1 are perspective directly
assert S_ <= D4.all and D4.prod(R, S_) == D4.all and (R & S_) == D4.one
assert reduce(H) == [D4.all, R, R2, D4.one] and reduce(K) == [D4.all, Ls, S_, D4.one]
done("grp.series.eg-grid-in-d4")

# --- grp.series.eg-unrefinable-chains-in-s4 -------------------------------------------
S3_in_S4 = S4.gen([cyc(4, (1, 2, 3)), cyc(4, (1, 2))])
C3 = S4.gen([cyc(4, (1, 2, 3))])
D4_in_S4 = S4.gen([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))])
C2_in_V4 = dt12
chains = maximal_chains(S4)
assert {len(c) - 1 for c in chains} == {3, 4}
assert [S4.all, S3_in_S4, C3, S4.one] in chains
assert [S4.all, A4, C3, S4.one] in chains
assert [S4.all, A4, V4, C2_in_V4, S4.one] in chains
assert [S4.all, D4_in_S4, V4, C2_in_V4, S4.one] in chains
for c in chains:
    idx = sorted(len(c[t]) // len(c[t + 1]) for t in range(len(c) - 1))
    assert idx == ([2, 3, 4] if len(c) == 4 else [2, 2, 2, 3])
done("grp.series.eg-unrefinable-chains-in-s4")

# --- grp.series.false-two-series-have-a-common-refinement -----------------------------
a, b = cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))
V = perm_group([a, b], 4, "V4")
Va, Vb = V.gen([a]), V.gen([b])
assert not (Va <= Vb or Vb <= Va)
assert sorted(len(T) for T in V.subgroups()) == [1, 2, 2, 2, 4]
# groups of order 2 and 3: the subgroups form a chain
for N in (2, 3):
    G = zmod(N)
    subs = sorted(G.subgroups(), key=len)
    assert len(subs) == 2 and subs[0] <= subs[1]
done("grp.series.false-two-series-have-a-common-refinement")

# --- grp.series.false-grid-refinements-have-no-repetitions ----------------------------
Z6 = zmod(6)
H, K, hf, kf = grid(Z6, [Z6.all, sub(Z6, 3), Z6.one], [Z6.all, sub(Z6, 2), Z6.one])
assert H == [Z6.all, Z6.all, sub(Z6, 3), Z6.one, Z6.one]
assert K == [Z6.all, Z6.all, sub(Z6, 2), Z6.one, Z6.one]
assert Z6.prod(sub(Z6, 3), sub(Z6, 2)) == Z6.all


def series_without_repetition(G, subs=None):
    subs = list(subs or G.subgroups())
    out = []

    def rec(chain):
        if len(chain[-1]) == 1:
            out.append(chain)
            return
        for T in subs:
            if T < chain[-1] and G.is_normal(T, chain[-1]):
                rec(chain + [T])
    rec([G.all])
    return out


# least order: in groups of order 2 and 3 the only series without repetition is G > 1,
# whose grid against itself is itself; in both groups of order 4 every pair of series of
# length 2 gives a repetition.
for G in (zmod(2), zmod(3)):
    assert [len(c) for c in series_without_repetition(G)] == [2]
for G in (zmod(4), V):
    ser = [c for c in series_without_repetition(G) if len(c) == 3]
    assert ser
    for S1 in ser:
        for S2 in ser:
            Hs, Ks, _, _ = grid(G, S1, S2)
            assert len(reduce(Hs)) < len(Hs) and len(reduce(Ks)) < len(Ks)
# in V4 with <a> and <b>
Hs, Ks, _, _ = grid(V, [V.all, Va, V.one], [V.all, Vb, V.one])
assert Hs == [V.all, V.all, Va, V.one, V.one]
done("grp.series.false-grid-refinements-have-no-repetitions")

# --- grp.series.false-maximal-chains-of-subgroups-have-equal-length -------------------
A4g = perm_group([cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))], 4, "A4")
C3a = A4g.gen([cyc(4, (1, 2, 3))])
C2a = A4g.gen([cyc(4, (1, 2), (3, 4))])
V4a = A4g.gen([cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))])
ch = maximal_chains(A4g)
assert [A4g.all, C3a, A4g.one] in ch and [A4g.all, V4a, C2a, A4g.one] in ch
assert {len(c) - 1 for c in ch} == {2, 3}
assert not any(len(T) == 6 for T in A4g.subgroups())
P = A4g.prod(C3a, C2a)
assert len(P) == 6 and not A4g.is_subgroup(P)


def all_groups_below_12():
    out = [zmod(n) for n in range(1, 12)]
    out.append(V)
    out.append(perm_group([cyc(3, (1, 2, 3)), cyc(3, (1, 2))], 3, "S3"))
    out.append(direct(zmod(4), zmod(2)))
    out.append(direct(direct(zmod(2), zmod(2)), zmod(2)))
    out.append(D4)
    out.append(quaternions())
    out.append(direct(zmod(3), zmod(3)))
    out.append(perm_group([cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4))], 5, "D5"))
    return out


def invariant(G):
    return (len(G.elements), G.is_abelian(), tuple(sorted(G.order(x) for x in G.elements)))


small = all_groups_below_12()
counts = {}
for G in small:
    counts[len(G.elements)] = counts.get(len(G.elements), 0) + 1
# the numbers of groups of orders 1..11
assert counts == {1: 1, 2: 1, 3: 1, 4: 2, 5: 1, 6: 2, 7: 1, 8: 5, 9: 2, 10: 2, 11: 1}
assert len({invariant(G) for G in small}) == len(small) == 19   # pairwise non-isomorphic
for G in small:
    assert len({len(c) for c in maximal_chains(G)}) == 1, G.name
# order 12: C12, C6 x C2, D6, Dic3, A4; only A4 has chains of different lengths
D6 = perm_group([cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))], 6, "D6")
Dic3 = perm_group([cyc(7, (1, 2, 3)), cyc(7, (1, 2), (4, 5, 6, 7))], 7, "Dic3")
twelve = [zmod(12), direct(zmod(6), zmod(2)), D6, Dic3, A4g]
assert all(len(G.elements) == 12 for G in twelve)
assert len({invariant(G) for G in twelve}) == 5
for G in twelve:
    assert (len({len(c) for c in maximal_chains(G)}) > 1) == (G is A4g), G.name


def index_multisets(G):
    return {tuple(sorted(len(c[t]) // len(c[t + 1]) for t in range(len(c) - 1))) for c in maximal_chains(G)}


# the first clause too: in every group of order at most 12 other than A4, all unrefinable
# chains have one multiset of indices; A4 has two ({3, 4} and {2, 2, 3})
for G in small + twelve:
    assert (len(index_multisets(G)) > 1) == (G is A4g), G.name
assert index_multisets(A4g) == {(3, 4), (2, 2, 3)}
done("grp.series.false-maximal-chains-of-subgroups-have-equal-length")

# --- grp.series.false-equivalent-refinements-match-in-order ---------------------------
H, K, hf, kf = grid(Z6, [Z6.all, sub(Z6, 3), Z6.one], [Z6.all, sub(Z6, 2), Z6.one])
assert hf == ["1", "C3", "C2", "1"] and kf == ["1", "C2", "C3", "1"]
assert len(Z6.subgroups()) == 4     # 0, <3>, <2>, Z/6: refinements of either series only repeat terms
assert sig_name(quotient_signature(Z6, Z6.all, sub(Z6, 3))) == "C3"
assert sig_name(quotient_signature(Z6, Z6.all, sub(Z6, 2))) == "C2"
done("grp.series.false-equivalent-refinements-match-in-order")

# --- grp.series.false-isomorphic-factors-are-projective -------------------------------


def projectivity_classes(G):
    subs = list(G.subgroups())
    factors = [(A, B) for A in subs for B in subs if G.is_normal(B, A)]
    parent = {f: f for f in factors}

    def find(f):
        while parent[f] != f:
            f = parent[f]
        return f
    for (A, B) in factors:
        for (C, D) in factors:
            if C <= A and G.prod(B, C) == A and (B & C) == D:
                parent[find((A, B))] = find((C, D))
    return factors, find


def isomorphic_implies_projective(G):
    factors, find = projectivity_classes(G)
    for f1 in factors:
        for f2 in factors:
            if quotient_signature(G, *f1) == quotient_signature(G, *f2) and find(f1) != find(f2):
                return False
    return True


for G in (zmod(1), zmod(2), zmod(3), V):
    assert isomorphic_implies_projective(G)
Z4 = zmod(4)
assert not isomorphic_implies_projective(Z4)
factors, find = projectivity_classes(Z4)
assert find((Z4.all, sub(Z4, 2))) != find((sub(Z4, 2), Z4.one))
assert quotient_signature(Z4, Z4.all, sub(Z4, 2)) == quotient_signature(Z4, sub(Z4, 2), Z4.one)
done("grp.series.false-isomorphic-factors-are-projective")

# --- x.grp.series.schreier-refinement.01 (Z/30) ---------------------------------------
Z30 = zmod(30)
u = lambda d: sub(Z30, d)
H, K, hf, kf = grid(Z30, [Z30.all, u(2), u(6), Z30.one], [Z30.all, u(5), u(15), Z30.one])
assert [len(T) for T in H] == [30, 30, 30, 15, 15, 5, 5, 1, 1, 1]
assert [len(T) for T in K] == [30, 30, 30, 6, 6, 2, 2, 1, 1, 1]
assert H[:9] == [Z30.all, Z30.all, Z30.all, u(2), u(2), u(6), u(6), Z30.one, Z30.one]
assert K[:9] == [Z30.all, Z30.all, Z30.all, u(5), u(5), u(15), u(15), Z30.one, Z30.one]
assert hf == ["1", "1", "C2", "1", "C3", "1", "C5", "1", "1"]
assert kf == ["1", "1", "C5", "1", "C3", "1", "C2", "1", "1"]
done("x.grp.series.schreier-refinement.01")

# --- x.grp.series.schreier-refinement.02 (S4) -----------------------------------------
H, K, hf, kf = grid(S4, [S4.all, A4, V4, dt12, S4.one], [S4.all, V4, dt13, S4.one])
assert H == [S4.all, A4, A4, A4, V4, V4, V4, V4, V4, dt12, dt12, S4.one, S4.one]
assert K == [S4.all, A4, V4, V4, V4, V4, V4, V4, dt13, dt13, dt13, S4.one, S4.one]
assert hf == ["C2", "1", "1", "C3", "1", "1", "1", "1", "C2", "1", "C2", "1"]
assert kf == ["C2", "C3", "1", "1", "1", "1", "1", "C2", "1", "1", "C2", "1"]
assert reduce(H) == [S4.all, A4, V4, dt12, S4.one] and reduce(K) == [S4.all, A4, V4, dt13, S4.one]
done("x.grp.series.schreier-refinement.02")

# --- x.grp.series.schreier-refinement.03 (one cell in D4) -----------------------------
H, K, hf, kf = grid(D4, [D4.all, Ls, S_, D4.one], [D4.all, Lrs, RS_, D4.one])
m = n = 3
# cell (1, 1): H_{1,1} = <r^2, s>, H_{1,2} = <s>, K_{1,1} = <r^2, rs>, K_{1,2} = <rs>
assert H[1 * n + 1] == Ls and H[1 * n + 2] == S_
assert K[1 * m + 1] == Lrs and K[1 * m + 2] == RS_
X = Ls & Lrs
Y = D4.prod(S_ & Lrs, Ls & RS_)
assert X == R2 and Y == D4.one
assert Lrs == frozenset([D4.e, r2, rs, r3s])
cosH = {frozenset(D4.mul(x, y) for y in S_) for x in Ls}
cosK = {frozenset(D4.mul(x, y) for y in RS_) for x in Lrs}
assert cosH == {frozenset([D4.e, s]), frozenset([r2, r2s])}
assert cosK == {frozenset([D4.e, rs]), frozenset([r2, r3s])}
assert not (Ls <= Lrs or Lrs <= Ls)        # the two wings are not perspective to each other
assert s not in Lrs
done("x.grp.series.schreier-refinement.03")

# --- x.grp.series.schreier-refinement.07 ----------------------------------------------
# (a) V4: two normal series with no common refinement; (d) C2 >= C2 >= 1 has length 2
assert V.is_normal(Va, V.all) and V.is_normal(Vb, V.all) and not (Va <= Vb or Vb <= Va)
C2g = zmod(2)
assert len(C2g.subgroups()) == 2
print("instance", "x.grp.series.schreier-refinement.07 (witnesses of (a) and (d))")

# --- x.grp.series.schreier-refinement.09 ----------------------------------------------
assert not sub(Z6, 3) <= (Z6.all & sub(Z6, 2))
assert sub(Z6, 2) == frozenset([0, 2, 4]) and sub(Z6, 3) == frozenset([0, 3])
done("x.grp.series.schreier-refinement.09")

# --- x.grp.series.schreier-refinement.12 (cyclic groups) ------------------------------


def lcm(x, y):
    return x * y // gcd(x, y)


def U(G, d):
    """The subgroup of order d of the cyclic group G = Z/N."""
    N = len(G.elements)
    return G.gen([N // d])


def omega(N):
    k, p = 0, 2
    while N > 1:
        while N % p == 0:
            N //= p
            k += 1
        p += 1
    return k


def predicted(N, a, b):
    return lcm(a, b) < N and a % b != 0 and b % a != 0 and gcd(a, b) > 1


found = []
for N in range(2, 49):
    G = zmod(N)
    divs = [d for d in range(2, N) if N % d == 0]
    for a_, b_ in product(divs, repeat=2):
        Hs, Ks, _, _ = grid(G, [G.all, U(G, a_), G.one], [G.all, U(G, b_), G.one])
        none = len(reduce(Hs)) == len(Hs) and len(reduce(Ks)) == len(Ks)
        assert none == predicted(N, a_, b_)
        # U_a + U_b = U_lcm and U_a cap U_b = U_gcd
        assert G.prod(U(G, a_), U(G, b_)) == U(G, lcm(a_, b_)) and (U(G, a_) & U(G, b_)) == U(G, gcd(a_, b_))
        if none:
            found.append((N, a_, b_))
assert min(found)[0] == 24 and {(a_, b_) for (N, a_, b_) in found if N == 24} == {(4, 6), (6, 4)}
# cyclic groups of prime-power order: two series without repetition of lengths >= 2 always give a repetition
for N in (8, 16, 27, 32):
    G = zmod(N)
    ser = [c for c in series_without_repetition(G) if len(c) >= 3]
    for S1 in ser:
        for S2 in ser:
            Hs, Ks, hf_, _ = grid(G, S1, S2)
            assert len(reduce(Hs)) < len(Hs)
            assert sum(f != "1" for f in hf_) <= min(len(S1) + len(S2) - 3, omega(N))
            # (c): the terms of H* are the distinct terms of H and K; non-trivial factors = their number - 1
            assert set(Hs) == set(S1) | set(S2)
            assert sum(f != "1" for f in hf_) == len(set(S1) | set(S2)) - 1
# (c): m = n = k = 3 makes m + n - 1 = 5 exceed k; m = n = 2, k = 5 makes mn = 4 not exceed k
G27 = zmod(27)
S27 = [c for c in series_without_repetition(G27) if len(c) == 4]
assert len(S27) == 1 and 3 + 3 - 1 > omega(27) == 3
S32 = [c for c in series_without_repetition(zmod(32)) if len(c) == 3]
assert S32 and 2 * 2 <= omega(32) == 5 and 2 * 2 > 2 + 2 - 1
done("x.grp.series.schreier-refinement.12")

# --- x.grp.series.schreier-refinement.13 (A5) -----------------------------------------
A5 = perm_group([cyc(5, (1, 2, 3)), cyc(5, (1, 2, 3, 4, 5))], 5, "A5")
A4in5 = A5.gen([cyc(5, (1, 2, 3)), cyc(5, (1, 2), (3, 4))])
C3in5 = A5.gen([cyc(5, (1, 2, 3))])
D5in5 = A5.gen([cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4))])
C5in5 = A5.gen([cyc(5, (1, 2, 3, 4, 5))])
assert len(A5.elements) == 60 and len(A4in5) == 12 and len(D5in5) == 10
subs5 = A5.subgroups()
assert len(subs5) == 59
ch5 = maximal_chains(A5, subs5)
assert [A5.all, A4in5, C3in5, A5.one] in ch5
assert [A5.all, D5in5, C5in5, A5.one] in ch5
assert not any(len(T) in (20, 30) for T in subs5)
idx = lambda c: [len(c[t]) // len(c[t + 1]) for t in range(len(c) - 1)]
assert idx([A5.all, A4in5, C3in5, A5.one]) == [5, 4, 3] and idx([A5.all, D5in5, C5in5, A5.one]) == [6, 2, 5]
S3in5 = A5.gen([cyc(5, (1, 2, 3)), cyc(5, (1, 2), (4, 5))])
assert len(S3in5) == 6 and [A5.all, S3in5, C3in5, A5.one] in ch5
assert idx([A5.all, S3in5, C3in5, A5.one]) == [10, 2, 3]


def same_length_same_indices(G):
    by_length = {}
    for c in maximal_chains(G):
        by_length.setdefault(len(c), set()).add(tuple(sorted(idx(c))))
    return all(len(v) == 1 for v in by_length.values())


assert not same_length_same_indices(A5)
F3vecs = [(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)]


def on_vectors(M):
    return tuple(F3vecs.index(((M[0][0] * v[0] + M[0][1] * v[1]) % 3, (M[1][0] * v[0] + M[1][1] * v[1]) % 3)) for v in F3vecs)


SL23 = perm_group([on_vectors([[1, 1], [0, 1]]), on_vectors([[1, 0], [1, 1]])], 8, "SL2(F3)")
assert len(SL23.elements) == 24
for G in (S4, A4g, direct(A4g, zmod(2)), SL23):
    assert same_length_same_indices(G), G.name
done("x.grp.series.schreier-refinement.13")

# --- x.grp.series.schreier-refinement.16 (the lattice of subgroups of A4) -------------
join = lambda P, Q: A4g.gen(list(P | Q))
a_ch = [A4g.all, C3a, A4g.one]
b_ch = [A4g.all, V4a, C2a, A4g.one]
aij = {(i, j): join(a_ch[i + 1], a_ch[i] & b_ch[j]) for i in range(2) for j in range(4)}
bji = {(j, i): join(b_ch[j + 1], b_ch[j] & a_ch[i]) for j in range(3) for i in range(3)}
astar = [aij[(i, j)] for i in range(2) for j in range(3)] + [A4g.one]
bstar = [bji[(j, i)] for j in range(3) for i in range(2)] + [A4g.one]
assert astar == [A4g.all, A4g.all, A4g.all, C3a, A4g.one, A4g.one, A4g.one]
assert bstar == [A4g.all, A4g.all, V4a, C2a, C2a, A4g.one, A4g.one]
assert sum(astar[t] != astar[t + 1] for t in range(6)) == 2
assert sum(bstar[t] != bstar[t + 1] for t in range(6)) == 3
# cell (0, 1): the a-side step is trivial, the b-side step V4 > C2 is not
assert aij[(0, 1)] == aij[(0, 2)] and bji[(1, 0)] == V4a and bji[(1, 1)] == C2a
# the failing instance of the modular law: C2 <= V4, K = C3
assert join(C2a, C3a & V4a) == C2a and (join(C2a, C3a) & V4a) == V4a
done("x.grp.series.schreier-refinement.16")
