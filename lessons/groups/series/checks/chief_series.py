"""Checks of the concrete claims in 09-chief-series.md.

Run from the cluster directory: python3 checks/chief_series.py
Plain Python, no libraries. A permutation of 0..n-1 is a tuple p with p[i] the image of i.
Points are numbered from 0 here and from 1 in the lesson. Products are composed right to left,
as in the lesson: mul(a, b) applies b first.
"""
from itertools import product


# --- permutations -------------------------------------------------------------------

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


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles, written with the lesson's labels 1..n."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def generate(gens, n):
    e = tuple(range(n))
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
    e = tuple(range(len(x)))
    k, y = 1, x
    while y != e:
        y = mul(y, x)
        k += 1
    return k


class Group:
    """A permutation group given by generators, with its normal subgroups."""

    def __init__(self, n, gens):
        self.n = n
        self.gens = list(gens)
        self.e = tuple(range(n))
        self.elements = generate(self.gens, n)
        self.order = len(self.elements)
        self._normals = None

    def is_normal(self, H):
        return all(conj(g, h) in H for g in self.gens for h in H)

    def normal_closure(self, xs):
        gens = list(xs)
        N = generate(gens, self.n)
        changed = True
        while changed:
            changed = False
            for x in list(gens):
                for g in self.gens:
                    y = conj(g, x)
                    if y not in N:
                        gens.append(y)
                        N = generate(gens, self.n)
                        changed = True
        return N

    def normals(self):
        """All normal subgroups: the joins of normal closures of single elements."""
        if self._normals is None:
            found = {frozenset([self.e])}
            seen = set()
            for x in self.elements:
                if x in seen:
                    continue
                N = self.normal_closure([x])
                # the conjugates of x have the same normal closure: skip them
                cls = {x}
                frontier = [x]
                while frontier:
                    new = []
                    for y in frontier:
                        for g in self.gens:
                            z = conj(g, y)
                            if z not in cls:
                                cls.add(z)
                                new.append(z)
                    frontier = new
                seen |= cls
                found.add(N)
            changed = True
            while changed:
                changed = False
                for A in list(found):
                    for B in list(found):
                        if A <= B or B <= A:
                            continue
                        J = generate(list(A) + list(B), self.n)
                        if J not in found:
                            found.add(J)
                            changed = True
            self._normals = sorted(found, key=lambda s: (len(s), sorted(s)))
        return self._normals

    def normal_orders(self):
        return sorted(len(N) for N in self.normals())

    def chief_factors(self):
        """All pairs (H, K) of normal subgroups K < H with no normal subgroup strictly between."""
        ns = self.normals()
        return [(H, K) for H in ns for K in ns
                if K < H and not any(K < X < H for X in ns)]

    def chief_series(self):
        """All chief series, each as a tuple of normal subgroups from G down to 1."""
        covers = {}
        for H, K in self.chief_factors():
            covers.setdefault(H, []).append(K)
        out = []

        def walk(chain):
            top = chain[-1]
            if len(top) == 1:
                out.append(tuple(chain))
                return
            for K in covers[top]:
                walk(chain + [K])

        walk([self.elements])
        return out

    def minimal_normals(self):
        triv = frozenset([self.e])
        return [H for H, K in self.chief_factors() if K == triv]

    def centraliser(self, H, K):
        """C_G(H/K): the g with g h g^{-1} h^{-1} in K for all h in H."""
        return frozenset(g for g in self.elements
                         if all(mul(conj(g, h), inv(h)) in K for h in H))

    def is_central(self, H, K):
        return all(mul(conj(g, h), inv(h)) in K for g in self.gens for h in H)


# --- factor groups and G-isomorphism ---------------------------------------------------

class Factor:
    """The group H/K, K normal in G, with G acting by conjugation. Cosets are frozensets."""

    def __init__(self, G, H, K):
        self.G, self.H, self.K = G, H, K
        self.coset = {}
        for h in H:
            if h not in self.coset:
                c = frozenset(mul(h, k) for k in K)
                for x in c:
                    self.coset[x] = c
        self.elements = set(self.coset.values())
        self.one = self.coset[G.e]
        self.order = len(self.elements)

    def mul(self, a, b):
        return self.coset[mul(next(iter(a)), next(iter(b)))]

    def act(self, g, a):
        return self.coset[conj(g, next(iter(a)))]

    def power_order(self, a):
        k, y = 1, a
        while y != self.one:
            y = self.mul(y, a)
            k += 1
        return k

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elements for b in self.elements)

    def exponent_orders(self):
        return sorted({self.power_order(a) for a in self.elements})

    def kind(self):
        """A short name: 'C2', 'C3', 'C2^2', ... for elementary abelian factors, else ('order', n)."""
        orders = self.exponent_orders()
        if self.is_abelian() and len(orders) == 2:
            p = orders[1]
            k, m = 0, self.order
            while m % p == 0:
                m //= p
                k += 1
            if m == 1:
                return f"C{p}" if k == 1 else f"C{p}^{k}"
        if self.order == 1:
            return "1"
        return f"order {self.order}, " + ("abelian" if self.is_abelian() else "not abelian")

    def generators(self):
        gens, span = [], {self.one}
        for a in sorted(self.elements, key=lambda c: sorted(c)):
            if a not in span:
                gens.append(a)
                span = self._span(gens)
        return gens

    def _span(self, gens):
        seen = {self.one}
        frontier = [self.one]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(g, x)
                    if y not in seen:
                        seen.add(y)
                        new.append(y)
            frontier = new
        return seen


def g_homomorphisms(A, B, bijective=False):
    """All homomorphisms A -> B of factor groups of one group G that commute with conjugation by G.

    A map is built from the images of a generating list of A, extended along products, and kept only
    if it is well defined, multiplicative on generators and equivariant. Returned as dicts.
    """
    gens = A.generators()
    out = []
    for images in product(sorted(B.elements, key=lambda c: sorted(c)), repeat=len(gens)):
        phi = {A.one: B.one}
        frontier = [A.one]
        ok = True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, im in zip(gens, images):
                    y = A.mul(g, x)
                    v = B.mul(im, phi[x])
                    if y in phi:
                        if phi[y] != v:
                            ok = False
                            break
                    else:
                        phi[y] = v
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if not ok:
            continue
        if any(phi[A.mul(a, b)] != B.mul(phi[a], phi[b]) for a in A.elements for b in A.elements):
            continue
        if any(phi[A.act(g, a)] != B.act(g, phi[a]) for g in A.G.gens for a in A.elements):
            continue
        if bijective and len(set(phi.values())) != B.order:
            continue
        out.append(phi)
    return out


def g_isomorphic(A, B):
    return A.order == B.order and bool(g_homomorphisms(A, B, bijective=True))


def group_isomorphic_small(A, B):
    """Isomorphism as groups, for the factors met here: elementary abelian or of equal 'kind'."""
    return A.order == B.order and A.kind() == B.kind()


def factor_kinds(G, series):
    return [Factor(G, series[i], series[i + 1]).kind() for i in range(len(series) - 1)]


def done(unit):
    print("ok", unit)


# --- the groups -------------------------------------------------------------------------

C12 = Group(12, [cyc(12, list(range(1, 13)))])
r4, s4 = cyc(4, [1, 2, 3, 4]), cyc(4, [2, 4])
D4 = Group(4, [r4, s4])
# Q8 in its regular representation on the elements 1, -1, i, -i, j, -j, k, -k (numbered 1..8)
qi = cyc(8, [1, 3, 2, 4], [5, 8, 6, 7])   # left multiplication by i
qj = cyc(8, [1, 5, 2, 6], [3, 7, 4, 8])   # left multiplication by j
Q8 = Group(8, [qi, qj])
A4 = Group(4, [cyc(4, [1, 2, 3]), cyc(4, [1, 2], [3, 4])])
S4 = Group(4, [cyc(4, [1, 2, 3, 4]), cyc(4, [1, 2])])
S3 = Group(3, [cyc(3, [1, 2, 3]), cyc(3, [1, 2])])
r6, s6 = cyc(6, [1, 2, 3, 4, 5, 6]), cyc(6, [2, 6], [3, 5])
D6 = Group(6, [r6, s6])
S5 = Group(5, [cyc(5, [1, 2, 3, 4, 5]), cyc(5, [1, 2])])
A5xC2 = Group(7, [cyc(7, [1, 2, 3, 4, 5]), cyc(7, [1, 2, 3]), cyc(7, [6, 7])])
S3xC3 = Group(6, [cyc(6, [1, 2, 3]), cyc(6, [1, 2]), cyc(6, [4, 5, 6])])
A4xC2 = Group(6, [cyc(6, [1, 2, 3]), cyc(6, [1, 2], [3, 4]), cyc(6, [5, 6])])
D4xC2 = Group(6, [cyc(6, [1, 2, 3, 4]), cyc(6, [2, 4]), cyc(6, [5, 6])])
D5 = Group(5, [cyc(5, [1, 2, 3, 4, 5]), cyc(5, [2, 5], [3, 4])])
D7 = Group(7, [cyc(7, [1, 2, 3, 4, 5, 6, 7]), cyc(7, [2, 7], [3, 6], [4, 5])])
Dic3 = Group(7, [cyc(7, [1, 2, 3]), cyc(7, [2, 3], [4, 5, 6, 7])])
F20 = Group(5, [cyc(5, [1, 2, 3, 4, 5]), cyc(5, [2, 3, 5, 4])])
S3xS3 = Group(6, [cyc(6, [1, 2, 3]), cyc(6, [1, 2]), cyc(6, [4, 5, 6]), cyc(6, [4, 5])])
C6 = Group(6, [cyc(6, [1, 2, 3, 4, 5, 6])])

assert [G.order for G in (C12, D4, Q8, A4, S4, S3, D6, S5, A5xC2, S3xC3, A4xC2, D4xC2, D5, D7, Dic3, F20)] == \
    [12, 8, 8, 12, 24, 6, 12, 120, 120, 18, 24, 16, 10, 14, 12, 20]
assert order(qi) == 4 and mul(qi, qi) == mul(qj, qj) and mul(qj, qi) == mul(mul(qi, qi), mul(qi, qj))
assert conj(s4, r4) == inv(r4) and conj(s6, r6) == inv(r6)


def sub(G, *gens):
    return generate(gens, G.n)


E4 = frozenset([D4.e])

# --- grp.series.pair-a4-and-d4 ----------------------------------------------------------
V4 = sub(A4, cyc(4, [1, 2], [3, 4]), cyc(4, [1, 3], [2, 4]))
assert A4.normal_orders() == [1, 4, 12]
assert A4.chief_series() == [(A4.elements, V4, frozenset([A4.e]))]
assert not any(A4.is_normal(sub(A4, x)) for x in V4 if x != A4.e)
R, R2 = sub(D4, r4), sub(D4, mul(r4, r4))
assert D4.normal_orders() == [1, 2, 4, 4, 4, 8]
assert (D4.elements, R, R2, E4) in D4.chief_series()
assert factor_kinds(D4, (D4.elements, R, R2, E4)) == ["C2", "C2", "C2"]
assert factor_kinds(A4, A4.chief_series()[0]) == ["C3", "C2^2"]
done("grp.series.pair-a4-and-d4")

# --- grp.series.eg-chief-series-of-standard-groups ---------------------------------------
expected = {
    "C12": (C12, 3, {("C2", "C2", "C3"), ("C2", "C3", "C2"), ("C3", "C2", "C2")}),
    "D4": (D4, 3, {("C2", "C2", "C2")}),
    "Q8": (Q8, 3, {("C2", "C2", "C2")}),
    "A4": (A4, 1, {("C3", "C2^2")}),
    "S4": (S4, 1, {("C2", "C3", "C2^2")}),
    "D6": (D6, 4, {("C2", "C3", "C2"), ("C2", "C2", "C3")}),
    "S5": (S5, 1, {("C2", "order 60, not abelian")}),
    "A5xC2": (A5xC2, 2, {("C2", "order 60, not abelian"), ("order 60, not abelian", "C2")}),
}
for name, (G, count, kinds) in expected.items():
    cs = G.chief_series()
    assert len(cs) == count, (name, len(cs))
    assert {tuple(factor_kinds(G, s)) for s in cs} == kinds, (name, {tuple(factor_kinds(G, s)) for s in cs})
assert C12.normal_orders() == [1, 2, 3, 4, 6, 12]
assert Q8.normal_orders() == [1, 2, 4, 4, 4, 8]
assert S4.normal_orders() == [1, 4, 12, 24]
assert D6.normal_orders() == [1, 2, 3, 6, 6, 6, 12]
assert S5.normal_orders() == [1, 60, 120]
assert A5xC2.normal_orders() == [1, 2, 60, 120]
# D6: one chief series through <r^3>, three through <r^2>
R3, RR = sub(D6, mul(r6, mul(r6, r6))), sub(D6, mul(r6, r6))
assert sorted(1 if s[2] == R3 else 3 for s in D6.chief_series() if s[2] in (R3, RR)) == [1, 3, 3, 3]
assert len([s for s in D6.chief_series() if s[2] == R3]) == 1 and len([s for s in D6.chief_series() if s[2] == RR]) == 3
done("grp.series.eg-chief-series-of-standard-groups")

# --- grp.series.eg-chief-factors-of-s4 ---------------------------------------------------
a, b, c = cyc(4, [1, 2], [3, 4]), cyc(4, [1, 3], [2, 4]), cyc(4, [1, 4], [2, 3])
V = sub(S4, a, b)
A = A4.elements
E = frozenset([S4.e])
assert S4.chief_series() == [(S4.elements, A, V, E)]
assert S4.centraliser(S4.elements, A) == S4.elements
assert S4.centraliser(A, V) == A
assert S4.centraliser(V, E) == V
t, u = cyc(4, [1, 2, 3]), cyc(4, [1, 2])
assert (conj(t, a), conj(t, c), conj(t, b)) == (c, b, a)
assert (conj(u, a), conj(u, b), conj(u, c)) == (a, c, b)
assert mul(conj(u, t), t) in V                      # (1 2) inverts the coset of (1 2 3) modulo V4
assert mul(conj(u, t), inv(t)) not in V
# refinement to a composition series: <a> is normal in V4, not in S4
assert not S4.is_normal(sub(S4, a)) and all(conj(x, a) == a for x in V)
done("grp.series.eg-chief-factors-of-s4")

# --- grp.series.eg-central-and-non-central-chief-factors ----------------------------------
for G in (D4, Q8, D4xC2):
    assert all(G.is_central(H, K) for H, K in G.chief_factors())
A3 = sub(S3, cyc(3, [1, 2, 3]))
E3 = frozenset([S3.e])
assert S3.chief_series() == [(S3.elements, A3, E3)]
assert S3.is_central(S3.elements, A3) and not S3.is_central(A3, E3) and S3.centraliser(A3, E3) == A3
EA = frozenset([A4.e])
assert A4.is_central(A4.elements, V4) and not A4.is_central(V4, EA) and A4.centraliser(V4, EA) == V4
done("grp.series.eg-central-and-non-central-chief-factors")

# --- grp.series.false-every-composition-series-is-a-chief-series --------------------------
S, SR2 = sub(D4, s4), sub(D4, s4, mul(r4, r4))
assert len(SR2) == 4 and len(S) == 2 and S < SR2
assert D4.is_normal(SR2) and not D4.is_normal(S)
assert conj(r4, s4) == mul(mul(r4, r4), s4) and conj(r4, s4) not in S
# S3: the only subgroup of order 3 is A3, so S3 > A3 > 1 is its only composition series
assert [len(N) for N in S3.normals()] == [1, 3, 6]
done("grp.series.false-every-composition-series-is-a-chief-series")

# --- grp.series.false-chief-factors-are-simple --------------------------------------------
assert Factor(A4, V4, EA).kind() == "C2^2"
done("grp.series.false-chief-factors-are-simple")

# --- grp.series.false-isomorphic-chief-factors-are-g-isomorphic ---------------------------
x3, y3, w3 = cyc(6, [1, 2, 3]), cyc(6, [4, 5, 6]), cyc(6, [1, 2])
E18 = frozenset([S3xC3.e])
M1, M2 = sub(S3xC3, x3), sub(S3xC3, y3)
assert S3xC3.minimal_normals() in ([M1, M2], [M2, M1])
F1, F2 = Factor(S3xC3, M1, E18), Factor(S3xC3, M2, E18)
assert F1.kind() == F2.kind() == "C3" and not g_isomorphic(F1, F2)
assert conj(w3, x3) == inv(x3) and S3xC3.is_central(M2, E18) and not S3xC3.is_central(M1, E18)
assert len(S3xC3.centraliser(M1, E18)) == 9
assert len(S3xC3.chief_series()) == 3 and S3xC3.normal_orders() == [1, 3, 3, 6, 9, 18]
# in the non-nilpotent groups of order less than 18, chief factors isomorphic as groups are G-isomorphic
for G in (S3, D5, A4, D6, Dic3, D7):
    fs = [Factor(G, H, K) for H, K in G.chief_factors()]
    for X in fs:
        for Y in fs:
            if group_isomorphic_small(X, Y):
                assert g_isomorphic(X, Y)
# chief factors of order 2 are central, in every group of this file
for G in (C12, D4, Q8, A4, S4, S3, D6, S5, A5xC2, S3xC3, A4xC2, D4xC2, D5, D7, Dic3, F20):
    for H, K in G.chief_factors():
        if len(H) == 2 * len(K):
            assert G.is_central(H, K)
done("grp.series.false-isomorphic-chief-factors-are-g-isomorphic (order 18 is least: instances only)")

# --- grp.series.false-chief-length-equals-composition-length ------------------------------
assert len(A4.chief_series()[0]) - 1 == 2          # chief length 2
# A4 > V4 > <a> > 1 is a composition series of length 3: steps of index 3, 2, 2, each term normal in the one above
Aa = sub(A4, cyc(4, [1, 2], [3, 4]))
assert [len(A4.elements) // len(V4), len(V4) // len(Aa), len(Aa)] == [3, 2, 2]
assert A4.is_normal(V4) and all(conj(v, x) in Aa for v in V4 for x in Aa)
assert len(S4.chief_series()[0]) - 1 == 3
done("grp.series.false-chief-length-equals-composition-length")

# --- grp.series.false-characteristically-simple-factors-make-a-chief-series ---------------
V4g = Group(4, [a, b])
assert V4g.normal_orders() == [1, 2, 2, 2, 4] and len(V4g.chief_series()) == 3
assert all(len(s) == 3 for s in V4g.chief_series())
done("grp.series.false-characteristically-simple-factors-make-a-chief-series")

# --- grp.series.false-equal-centralisers-means-g-isomorphic -------------------------------
ga = cyc(10, [1, 2, 3, 4, 5])
gb = cyc(10, [6, 7, 8, 9, 10])
# gc sends a^i to a^(2i) and b^i to b^(3i): on points, 1+i -> 1+2i and 6+i -> 6+3i (i mod 5)
gc = tuple([(2 * i) % 5 for i in range(5)] + [5 + (3 * i) % 5 for i in range(5)])
G100 = Group(10, [ga, gb, gc])
assert G100.order == 100 and conj(gc, ga) == mul(ga, ga) and conj(gc, gb) == mul(gb, mul(gb, gb))
E100 = frozenset([G100.e])
Ma, Mb = sub(G100, ga), sub(G100, gb)
assert sorted(G100.minimal_normals(), key=sorted) == sorted([Ma, Mb], key=sorted)
Ca, Cb = G100.centraliser(Ma, E100), G100.centraliser(Mb, E100)
assert Ca == Cb == sub(G100, ga, gb) and len(Ca) == 25
assert not g_isomorphic(Factor(G100, Ma, E100), Factor(G100, Mb, E100))
done("grp.series.false-equal-centralisers-means-g-isomorphic")

# --- grp.series.chief-jordan-holder, tested on instances ----------------------------------
for G in (C12, D4, Q8, D6, A5xC2, S3xC3, A4xC2, D4xC2, S3xS3, G100):
    cs = G.chief_series()
    first = [Factor(G, cs[0][i], cs[0][i + 1]) for i in range(len(cs[0]) - 1)]
    for s in cs[1:]:
        assert len(s) == len(cs[0])
        rest = list(first)
        for i in range(len(s) - 1):
            X = Factor(G, s[i], s[i + 1])
            match = next((Y for Y in rest if g_isomorphic(X, Y)), None)
            assert match is not None
            rest.remove(match)
        assert not rest
done("grp.series.chief-jordan-holder (instances only)")

# --- grp.series.chief-factor-centraliser-properties, tested on instances -------------------
for G in (C12, D4, Q8, A4, S4, S3, D6, S5, A5xC2, S3xC3, A4xC2, D4xC2, D5, D7, Dic3, F20, G100):
    for H, K in G.chief_factors():
        C = G.centraliser(H, K)
        F = Factor(G, H, K)
        assert G.is_normal(C) and K <= C
        assert (H <= C) == F.is_abelian()
        if not F.is_abelian():
            assert H & C == K
        if G.is_central(H, K):
            assert C == G.elements and F.order in (2, 3, 5, 7)
        if F.order in (2, 3, 5, 7):
            assert (F.order - 1) % (G.order // len(C)) == 0
assert G100.order // len(Ca) == 4 and F20.order // len(F20.centraliser(sub(F20, cyc(5, [1, 2, 3, 4, 5])), frozenset([F20.e]))) == 4
done("grp.series.chief-factor-centraliser-properties (instances only)")

# --- x.grp.series.chief-series.01 ---------------------------------------------------------
assert not D4.is_normal(S)                                   # (a) not a normal series
assert (S4.elements, A, V, E) in S4.chief_series()           # (b) chief
assert (S4.elements, V, E) not in S4.chief_series()          # (c) A4 can be inserted
assert len(C12.chief_series()[0]) == 4                       # (d) C12 > C4 > 1 is too short
assert (D6.elements, sub(D6, r6), R3, frozenset([D6.e])) in D6.chief_series()   # (e)
done("x.grp.series.chief-series.01")

# --- x.grp.series.chief-series.02 ---------------------------------------------------------
assert len(Q8.chief_series()) == 3 and len(D6.chief_series()) == 4
assert len(sub(D6, mul(r6, r6), s6)) == 6 and len(sub(D6, mul(r6, r6), mul(r6, s6))) == 6
assert D6.is_normal(sub(D6, mul(r6, r6), s6)) and D6.is_normal(sub(D6, mul(r6, r6), mul(r6, s6)))
assert not D6.is_normal(sub(D6, mul(r6, mul(r6, r6)), s6))
done("x.grp.series.chief-series.02")

# --- x.grp.series.chief-series.03 ---------------------------------------------------------
assert A4xC2.normal_orders() == [1, 2, 4, 8, 12, 24] and len(A4xC2.chief_series()) == 3
assert {tuple(factor_kinds(A4xC2, s)) for s in A4xC2.chief_series()} == \
    {("C2", "C3", "C2^2"), ("C3", "C2", "C2^2"), ("C3", "C2^2", "C2")}
assert {tuple(factor_kinds(S3xC3, s)) for s in S3xC3.chief_series()} == {("C2", "C3", "C3"), ("C3", "C2", "C3")}
done("x.grp.series.chief-series.03")

# --- x.grp.series.chief-series.04 ---------------------------------------------------------
rot = sub(D5, cyc(5, [1, 2, 3, 4, 5]))
E5 = frozenset([D5.e])
assert D5.chief_series() == [(D5.elements, rot, E5)]
assert D5.centraliser(rot, E5) == rot and D5.centraliser(D5.elements, rot) == D5.elements
rot20 = sub(F20, cyc(5, [1, 2, 3, 4, 5]))
E20 = frozenset([F20.e])
assert F20.normal_orders() == [1, 5, 10, 20] and len(F20.chief_series()) == 1
assert F20.centraliser(rot20, E20) == rot20
assert [G.is_central(H, K) for G in (F20,) for H, K in zip(F20.chief_series()[0], F20.chief_series()[0][1:])] == [True, True, False]
# S3 x C3: centralisers of the factors of the chief series through A3 x C3 and A3 x 1
N9 = sub(S3xC3, x3, y3)
assert S3xC3.centraliser(S3xC3.elements, N9) == S3xC3.elements
assert S3xC3.centraliser(N9, M1) == S3xC3.elements
assert S3xC3.centraliser(M1, E18) == N9
done("x.grp.series.chief-series.04")

# --- x.grp.series.chief-series.06 (true or false: witnesses) -------------------------------
assert len(V4g.chief_series()[0]) - 1 == 2 and len(A4.chief_series()[0]) - 1 == 2   # (a) V4 > 1 is not chief in V4
assert (D4.elements, SR2, R2, E4) in D4.chief_series()                              # (d) D4 has only simple chief factors
assert all(len(H) == 2 * len(K) for H, K in D4.chief_factors())
EV = frozenset([V4g.e])                                                             # (e) <a>/1 and V4/<b> in V4
assert g_isomorphic(Factor(V4g, sub(V4g, a), EV), Factor(V4g, V4g.elements, sub(V4g, b)))
done("x.grp.series.chief-series.06")

# --- x.grp.series.chief-series.07 (p-groups: instances) ------------------------------------
for G in (D4, Q8, D4xC2):
    for s in G.chief_series():
        assert all(len(s[i]) == 2 * len(s[i + 1]) and G.is_central(s[i], s[i + 1]) for i in range(len(s) - 1))
done("x.grp.series.chief-series.07 (instances only)")

# --- x.grp.series.chief-series.09 (cover or avoid: instances) ------------------------------
for G in (S4, D6, A4xC2, D4xC2, S3xC3, A5xC2):
    for H, K in G.chief_factors():
        for N in G.normals():
            HN = frozenset(mul(h, n) for h in H for n in N)
            KN = frozenset(mul(k, n) for k in K for n in N)
            assert (HN == KN) != (H & N == K & N)
done("x.grp.series.chief-series.09 (instances only)")

# --- x.grp.series.chief-series.10 ----------------------------------------------------------
def cpxcp(p):
    return Group(2 * p, [cyc(2 * p, list(range(1, p + 1))), cyc(2 * p, list(range(p + 1, 2 * p + 1)))])


for p in (2, 3, 5):
    G = cpxcp(p)
    assert G.order == p * p and len(G.chief_series()) == p + 1
assert D4xC2.normal_orders() == [1] + [2] * 3 + [4] * 7 + [8] * 7 + [16]
assert len(D4xC2.chief_series()) == 27
rr = cyc(6, [1, 3], [2, 4])
zz = cyc(6, [5, 6])
E16 = frozenset([D4xC2.e])
Z16 = sub(D4xC2, rr, zz)
assert all(rr in N for N in D4xC2.normals() if len(N) == 4)
assert len([s for s in D4xC2.chief_series() if s[3] == sub(D4xC2, rr)]) == 21
assert len([s for s in D4xC2.chief_series() if s[3] == sub(D4xC2, zz)]) == 3
assert len([s for s in D4xC2.chief_series() if s[3] == sub(D4xC2, mul(rr, zz))]) == 3
assert all(s[2] == Z16 for s in D4xC2.chief_series() if s[3] != sub(D4xC2, rr))
done("x.grp.series.chief-series.10")

# --- x.grp.series.chief-series.11 (example hunt) -------------------------------------------
# F_2^3 with vectors numbered 0..7 by their bits; T is the companion matrix of x^3 + x + 1
vecs = list(product(range(2), repeat=3))


def T(v):
    x, y, z = v                       # v = x + y*t + z*t^2 in F_2[t]/(t^3 + t + 1); multiply by t
    return (z, (x + z) % 2, y)


tperm = tuple(vecs.index(T(v)) for v in vecs)
trans = [tuple(vecs.index(tuple((v[i] + w[i]) % 2 for i in range(3))) for v in vecs) for w in vecs[1:]]
G56 = Group(8, [tperm] + trans[:3])
N8 = generate(trans, 8)
assert order(tperm) == 7 and len(N8) == 8 and G56.order == 56
orbit = {vecs[1]}
v = vecs[1]
for _ in range(7):
    v = T(v)
    orbit.add(v)
assert len(orbit) == 7                                    # one cycle on the seven non-zero vectors
assert G56.normal_orders() == [1, 8, 56]
assert G56.chief_series() == [(G56.elements, N8, frozenset([G56.e]))]
assert Factor(G56, N8, frozenset([G56.e])).kind() == "C2^3"
# W = (A5 x A5) with the swap, on 10 points
tau = cyc(10, [1, 6], [2, 7], [3, 8], [4, 9], [5, 10])
W = Group(10, [cyc(10, [1, 2, 3, 4, 5]), cyc(10, [1, 2, 3]), tau])
assert W.order == 7200 and W.normal_orders() == [1, 3600, 7200]
assert len(W.chief_series()) == 1
done("x.grp.series.chief-series.11")

# --- x.grp.series.chief-series.12 (find the flaw: the witness) -----------------------------
assert len(V4g.chief_series()[0]) - 1 == 2                 # chief length of V4
assert len(A4.chief_series()[0]) - 1 == 2                  # chief length of A4, and A4/V4 has chief length 1
done("x.grp.series.chief-series.12")

# --- x.grp.series.chief-series.15 (intersection of the centralisers of the chief factors) --
def fit(G):
    out = G.elements
    for H, K in G.chief_factors():
        out = out & G.centraliser(H, K)
    return out


def fit_one_series(G, s):
    out = G.elements
    for i in range(len(s) - 1):
        out = out & G.centraliser(s[i], s[i + 1])
    return out


assert fit(S3) == A3 and fit(A4) == V4 and fit(S4) == V and fit(D6) == sub(D6, r6)
for G in (S3, A4, S4, D6, S3xC3, A4xC2, D4xC2, F20, G100, S5, A5xC2):
    F = fit(G)
    assert all(fit_one_series(G, s) == F for s in G.chief_series())
    assert G.is_normal(F)
    # F is nilpotent: the terms F cap G_i of a chief series form a central series of F
    s = G.chief_series()[0]
    for i in range(len(s) - 1):
        assert all(mul(conj(f, h), inv(h)) in s[i + 1] for f in F for h in (F & s[i]))
assert len(fit(S5)) == 1 and len(fit(A5xC2)) == 2 and len(fit(S3xC3)) == 9
done("x.grp.series.chief-series.15 (instances only)")

# --- x.grp.series.chief-series.16 (normal p-subgroups centralise every chief factor) -------
def prime_power(n):
    for p in (2, 3, 5, 7):
        m = n
        while m % p == 0:
            m //= p
        if m == 1 and n > 1:
            return p
    return None


for G in (S4, D6, A4xC2, S3xC3, F20, G100, G56, Dic3, S5, A5xC2):
    for P in G.normals():
        p = prime_power(len(P))
        if p is None:
            continue
        for H, K in G.chief_factors():
            assert P <= G.centraliser(H, K)
done("x.grp.series.chief-series.16 (instances only)")

# --- x.grp.series.chief-series.17 (chief length and composition length) --------------------
def big_omega(n):
    k, p = 0, 2
    while n > 1:
        while n % p == 0:
            n //= p
            k += 1
        p += 1
    return k


for G in (C12, D4, Q8, A4, S4, S3, D6, S3xC3, A4xC2, D4xC2, F20, G100, G56):   # solvable: l(G) = Omega(|G|)
    cl = len(G.chief_series()[0]) - 1
    simple_factors = all(prime_power(len(H) // len(K)) is not None and big_omega(len(H) // len(K)) == 1
                         for H, K in G.chief_factors())
    assert cl <= big_omega(G.order) and (cl == big_omega(G.order)) == simple_factors
assert len(G56.chief_series()[0]) - 1 == 2 and big_omega(56) == 4
done("x.grp.series.chief-series.17 (instances only)")

# --- x.grp.series.chief-series.18 (a third minimal normal subgroup) ------------------------
for G in (cpxcp(2), cpxcp(3), cpxcp(5), S3xC3, C6, D4xC2, S3xS3, G100, A5xC2, C12):
    mins = G.minimal_normals()
    triv = frozenset([G.e])
    for M in mins:
        for N in mins:
            if M == N:
                continue
            MN = frozenset(mul(m, n) for m in M for n in N)
            inside = [D for D in mins if D <= MN]
            FM, FN = Factor(G, M, triv), Factor(G, N, triv)
            assert (len(inside) > 2) == g_isomorphic(FM, FN)
            assert len(inside) == 1 + len(g_homomorphisms(FM, FN))
            if g_isomorphic(FM, FN):
                assert FM.is_abelian() and G.centraliser(M, triv) >= MN
assert len(cpxcp(3).minimal_normals()) == 4 and len(D4xC2.minimal_normals()) == 3
# part (a): V4 has three minimal normal subgroups, S3 x C3 two, C6 two (of orders 2 and 3)
assert len(V4g.minimal_normals()) == 3 and sorted(len(M) for M in C6.minimal_normals()) == [2, 3]
assert len(S3xS3.minimal_normals()) == 2 and len(S3xC3.minimal_normals()) == 2
done("x.grp.series.chief-series.18 (instances only)")

print("all checks passed")
