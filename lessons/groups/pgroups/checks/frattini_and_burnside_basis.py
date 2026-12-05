"""Checks of the concrete claims in 07-frattini-and-burnside-basis.md.

Run from the cluster directory: python3 checks/frattini_and_burnside_basis.py
Plain Python; no third-party package is needed. Groups are built as sets of hashable
elements with an explicit multiplication. Permutations are tuples of images of 0..n-1,
and they compose right to left as in the lesson: (s t)(i) = s(t(i)). Points are numbered
from 0 here and from 1 in the lesson. Commutators follow the library: [x, y] = x y x^-1 y^-1.
"""
from fractions import Fraction
from itertools import combinations, product


# --- a small library of finite groups ------------------------------------------------

class Group:
    def __init__(self, elements, mul, name):
        self.elements = list(elements)
        self.mul = mul
        self.name = name
        self.set = frozenset(self.elements)
        e = [x for x in self.elements if all(mul(x, y) == y and mul(y, x) == y for y in self.elements)]
        assert len(e) == 1, name
        self.e = e[0]
        self._inv = {}
        for x in self.elements:
            for y in self.elements:
                if mul(x, y) == self.e:
                    self._inv[x] = y
                    break
            assert x in self._inv, name
        for x in self.elements:
            for y in self.elements:
                assert mul(x, y) in self.set, name
        if len(self.elements) <= 32:  # associativity, checked in full for every group of order at most 32
            for x in self.elements:
                for y in self.elements:
                    xy = mul(x, y)
                    for z in self.elements:
                        assert mul(xy, z) == mul(x, mul(y, z)), name
        self._subgroups = None
        self._frattini = None

    def __len__(self):
        return len(self.elements)

    def inv(self, x):
        return self._inv[x]

    def m(self, *xs):
        out = self.e
        for x in xs:
            out = self.mul(out, x)
        return out

    def power(self, x, k):
        if k < 0:
            x, k = self.inv(x), -k
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def comm(self, x, y):
        return self.m(x, y, self.inv(x), self.inv(y))

    def gen(self, gens):
        sub = {self.e}
        frontier = [self.e]
        gens = list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in sub:
                        sub.add(y)
                        new.append(y)
            frontier = new
        return frozenset(sub)

    def generates(self, gens):
        return self.gen(gens) == self.set

    def subgroups(self):
        if self._subgroups is None:
            found = {frozenset([self.e])}
            frontier = list(found)
            while frontier:
                new = []
                for H in frontier:
                    for g in self.elements:
                        if g not in H:
                            K = self.gen(list(H) + [g])
                            if K not in found:
                                found.add(K)
                                new.append(K)
                frontier = new
            self._subgroups = found
        return self._subgroups

    def maximal_subgroups(self):
        proper = [H for H in self.subgroups() if H != self.set]
        return {H for H in proper if not any(H < K for K in proper)}

    def frattini(self):
        if self._frattini is None:
            out = self.set
            for M in self.maximal_subgroups():
                out = out & M
            self._frattini = frozenset(out)
        return self._frattini

    def powers(self, p):
        return self.gen({self.power(x, p) for x in self.elements})

    def power_set(self, p):
        return frozenset(self.power(x, p) for x in self.elements)

    def derived(self):
        return self.gen({self.comm(x, y) for x in self.elements for y in self.elements})

    def centre(self):
        return frozenset(z for z in self.elements if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elements for y in self.elements)

    def is_cyclic(self):
        return any(self.order(x) == len(self) for x in self.elements)

    def is_normal(self, H):
        return all(self.m(g, h, self.inv(g)) in H for g in self.elements for h in H)

    def coset(self, x, H):
        return frozenset(self.mul(x, h) for h in H)

    def sub(self, H, name):
        H = list(H)
        return Group(H, self.mul, name)


def log(n, p):
    k = 0
    while n > 1:
        assert n % p == 0
        n, k = n // p, k + 1
    return k


def rank(G, p):
    """d(G) = log_p |G : Phi(G)|."""
    return log(len(G) // len(G.frattini()), p)


def gl_order(d, p):
    out = 1
    for i in range(d):
        out *= p ** d - p ** i
    return out


def perm_group(gens, n, name):
    def mul(a, b):  # a after b
        return tuple(a[b[i]] for i in range(n))
    ident = tuple(range(n))
    els = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in els:
                    els.add(y)
                    new.append(y)
        frontier = new
    return Group(sorted(els), mul, name)


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles (0-based)."""
    img = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            img[a] = c[(i + 1) % len(c)]
    return tuple(img)


def abelian(*ns):
    els = list(product(*[range(n) for n in ns]))
    return Group(els, lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns)),
                 " x ".join(f"C_{n}" for n in ns))


def direct(G, H, name=None):
    els = [(a, b) for a in G.elements for b in H.elements]
    return Group(els, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), name or f"{G.name} x {H.name}")


def dihedral(n):
    """D_n of order 2n: pairs (i, f) for r^i s^f, with s r s^-1 = r^-1."""
    def mul(x, y):
        i, f = x
        j, g = y
        return ((i + (j if f == 0 else -j)) % n, (f + g) % 2)
    return Group([(i, f) for i in range(n) for f in range(2)], mul, f"D_{n}")


def dicyclic(n):
    """Dic_n of order 4n: pairs (i, f) for a^i b^f, |a| = 2n, b^2 = a^n, b a b^-1 = a^-1.
    n = 2 gives Q_8 and n = 4 gives Q_16."""
    N = 2 * n

    def mul(x, y):
        i, f = x
        j, g = y
        if f == 0:
            return ((i + j) % N, g)
        if g == 0:
            return ((i - j) % N, 1)
        return ((i - j + n) % N, 0)
    return Group([(i, f) for i in range(N) for f in range(2)], mul, f"Dic_{n}")


def heisenberg(p):
    """Upper unitriangular 3x3 matrices over F_p as triples: (a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')."""
    def mul(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)
    return Group(list(product(range(p), repeat=3)), mul, f"Heis_{p}")


def g16():
    """The witness of grp.pgroups.false-rank-monotone: triples (i, j, k) for a^i b^j c^k with
    |a| = 4, b central of order 2, c of order 2 and c a c^-1 = a b."""
    def mul(x, y):
        i, j, k = x
        l, m, n = y
        return ((i + l) % 4, (j + m + k * l) % 2, (k + n) % 2)
    return Group(list(product(range(4), range(2), range(2))), mul, "G16")


def f20():
    """The maps x -> a x + b of F_5, a != 0, as pairs (a, b); (a,b)(c,d) = (ac, ad + b) (composition)."""
    def mul(x, y):
        a, b = x
        c, d = y
        return ((a * c) % 5, (a * d + b) % 5)
    return Group([(a, b) for a in range(1, 5) for b in range(5)], mul, "F_20")


def done(unit):
    print("ok", unit)


def check_burnside(G, p):
    """Instances of the theorems of the lesson on one p-group G (not used for any mark)."""
    Phi = G.frattini()
    assert Phi == G.gen(G.powers(p) | G.derived())  # Phi = G^p G'
    d = rank(G, p)
    assert len(G.maximal_subgroups()) == (p ** d - 1) // (p - 1)
    assert all(len(G) // len(M) == p and G.is_normal(M) for M in G.maximal_subgroups())
    # G/Phi elementary abelian: x^p and [x, y] lie in Phi
    assert all(G.power(x, p) in Phi for x in G.elements)
    assert all(G.comm(x, y) in Phi for x in G.elements for y in G.elements)
    if p == 2:
        assert Phi == G.powers(2)
    return Phi, d


# --- the groups ------------------------------------------------------------------------

D4 = dihedral(4)
r, s, e4 = (1, 0), (0, 1), (0, 0)
C4C2 = abelian(4, 2)
a, b = (1, 0), (0, 1)

# --- grp.pgroups.pair-d4-and-c4-times-c2 ------------------------------------------------------
# D_4
assert len(D4) == 8 and D4.order(r) == 4 and D4.order(s) == 2 and D4.m(s, r, D4.inv(s)) == D4.inv(r)
r2, r3 = D4.power(r, 2), D4.power(r, 3)
rs, r2s, r3s = D4.m(r, s), D4.m(r2, s), D4.m(r3, s)
maxD4 = {frozenset([e4, r, r2, r3]), frozenset([e4, r2, s, r2s]), frozenset([e4, r2, rs, r3s])}
assert D4.maximal_subgroups() == maxD4
assert D4.frattini() == frozenset([e4, r2])
assert D4.power_set(2) == frozenset([e4, r2])
assert D4.comm(r, s) == r2 and D4.derived() == frozenset([e4, r2])
assert {D4.comm(x, y) for x in D4.elements for y in D4.elements} == {e4, r2}
PhiD4 = D4.frattini()
cosetsD4 = [PhiD4, frozenset([r, r3]), frozenset([s, r2s]), frozenset([rs, r3s])]
assert {D4.coset(x, PhiD4) for x in D4.elements} == set(cosetsD4)
assert all(D4.m(x, x) in PhiD4 for x in D4.elements)  # every coset squares to Phi: V_4
for M in maxD4:  # each maximal subgroup is Phi together with one non-identity coset
    assert sum(1 for C in cosetsD4[1:] if C <= M) == 1 and PhiD4 <= M
pairs = [(x, y) for x in D4.elements for y in D4.elements if D4.generates([x, y])]
rule = [(x, y) for x in D4.elements for y in D4.elements
        if x not in PhiD4 and y not in PhiD4 and D4.coset(x, PhiD4) != D4.coset(y, PhiD4)]
assert set(pairs) == set(rule) and len(pairs) == 24
# C_4 x C_2
e = (0, 0)
a2, a3, ab, a2b, a3b = (2, 0), (3, 0), (1, 1), (2, 1), (3, 1)
maxC = {frozenset([e, a, a2, a3]), frozenset([e, a2, b, a2b]), frozenset([e, ab, a2, a3b])}
assert C4C2.maximal_subgroups() == maxC
assert C4C2.frattini() == frozenset([e, a2]) == C4C2.power_set(2)
PhiC = C4C2.frattini()
assert {C4C2.coset(x, PhiC) for x in C4C2.elements} == {PhiC, frozenset([a, a3]), frozenset([b, a2b]), frozenset([ab, a3b])}
assert all(C4C2.m(x, x) in PhiC for x in C4C2.elements)
pairs = [(x, y) for x in C4C2.elements for y in C4C2.elements if C4C2.generates([x, y])]
rule = [(x, y) for x in C4C2.elements for y in C4C2.elements
        if x not in PhiC and y not in PhiC and C4C2.coset(x, PhiC) != C4C2.coset(y, PhiC)]
assert set(pairs) == set(rule) and len(pairs) == 24
assert not C4C2.is_cyclic() and not D4.is_cyclic() and not D4.is_abelian() and C4C2.is_abelian()
assert len(PhiD4) ** 2 * gl_order(2, 2) == 24  # 6 ordered bases of F_2^2 times 2^2 choices of preimages
done("grp.pgroups.pair-d4-and-c4-times-c2")

# --- grp.pgroups.eg-frattini-of-small-p-groups ----------------------------------------------
C8 = abelian(8)
C2_3 = abelian(2, 2, 2)
Q8 = dicyclic(2)
D8 = dihedral(8)
Q16 = dicyclic(4)
H27 = heisenberg(3)
table = {}
for G, p in [(C8, 2), (C4C2, 2), (C2_3, 2), (D4, 2), (Q8, 2), (D8, 2), (Q16, 2), (H27, 3)]:
    Phi, d = check_burnside(G, p)
    table[G.name] = (len(G), len(Phi), d, len(G.maximal_subgroups()))
assert table == {
    "C_8": (8, 4, 1, 1), "C_4 x C_2": (8, 2, 2, 3), "C_2 x C_2 x C_2": (8, 1, 3, 7),
    "D_4": (8, 2, 2, 3), "Dic_2": (8, 2, 2, 3), "D_8": (16, 4, 2, 3), "Dic_4": (16, 4, 2, 3),
    "Heis_3": (27, 3, 2, 4)}
assert C8.frattini() == frozenset([(0,), (2,), (4,), (6,)])
assert C8.maximal_subgroups() == {C8.frattini()}
# Q_8 = Dic_2 with a = i, b = j: Phi = {1, -1} = <a^2>; maximal subgroups <i>, <j>, <k>
i_, j_ = (1, 0), (0, 1)
k_ = Q8.m(i_, j_)
assert Q8.frattini() == frozenset([(0, 0), (2, 0)])
assert Q8.m(i_, i_) == Q8.m(j_, j_) == Q8.m(k_, k_) == (2, 0)
assert Q8.maximal_subgroups() == {Q8.gen([i_]), Q8.gen([j_]), Q8.gen([k_])}
# D_8: Phi = <r^2>, maximal <r>, <r^2, s>, <r^2, rs>
R, S = (1, 0), (0, 1)
assert D8.frattini() == D8.gen([D8.power(R, 2)])
assert D8.maximal_subgroups() == {D8.gen([R]), D8.gen([D8.power(R, 2), S]), D8.gen([D8.power(R, 2), D8.m(R, S)])}
# Q_16: Phi = <a^2>; (a^i b)^2 = a^4; maximal <a>, <a^2, b>, <a^2, ab>, the last two copies of Q_8
A, B = (1, 0), (0, 1)
assert Q16.frattini() == Q16.gen([Q16.power(A, 2)])
assert all(Q16.m(x, x) == Q16.power(A, 4) for x in Q16.elements if x[1] == 1)
assert Q16.maximal_subgroups() == {Q16.gen([A]), Q16.gen([Q16.power(A, 2), B]), Q16.gen([Q16.power(A, 2), Q16.m(A, B)])}
for M in Q16.maximal_subgroups() - {Q16.gen([A])}:
    Mg = Q16.sub(M, "M")
    assert len(Mg) == 8 and sum(1 for x in Mg.elements if Mg.order(x) == 2) == 1 and not Mg.is_abelian()
# Heisenberg: exponent 3, [x, y] = (0,0,1), Phi = G' = Z; the four maximal subgroups are b = 0, a = 0, b = a, b = 2a
x_, y_ = (1, 0, 0), (0, 1, 0)
assert all(H27.power(g, 3) == (0, 0, 0) for g in H27.elements)
assert H27.comm(x_, y_) == (0, 0, 1)
Z27 = frozenset((0, 0, c) for c in range(3))
assert H27.frattini() == H27.derived() == H27.centre() == Z27
assert H27.maximal_subgroups() == {frozenset(g for g in H27.elements if g[1] == 0),
                                   frozenset(g for g in H27.elements if g[0] == 0),
                                   frozenset(g for g in H27.elements if g[1] == g[0]),
                                   frozenset(g for g in H27.elements if g[1] == (2 * g[0]) % 3)}
# (a, b, c) -> (a, b) is a homomorphism onto F_3^2 with kernel Phi
assert all(H27.mul(g, h)[:2] == ((g[0] + h[0]) % 3, (g[1] + h[1]) % 3) for g in H27.elements for h in H27.elements)
assert frozenset(g for g in H27.elements if g[:2] == (0, 0)) == H27.frattini()
assert sum(1 for row in table.values() if row[2] == 2) == 6
done("grp.pgroups.eg-frattini-of-small-p-groups")

# --- grp.pgroups.eg-generating-pairs-of-d4 ------------------------------------------------
ordered = [(x, y) for x in D4.elements for y in D4.elements if D4.generates([x, y])]
assert len(ordered) == 24 == len(PhiD4) ** 2 * gl_order(2, 2) and gl_order(2, 2) == 6
unordered = {frozenset(t) for t in ordered}
assert len(unordered) == 12 and all(len(t) == 2 for t in unordered)
rot4 = {r, r3}
refl = {s, r2s, rs, r3s}
type1 = [t for t in unordered if len(t & rot4) == 1 and len(t & refl) == 1]
type2 = [t for t in unordered if t <= refl]
assert len(type1) == 8 and len(type2) == 4 and len(type1) + len(type2) == 12
assert all(not ({s, r2s} <= t) and not ({rs, r3s} <= t) for t in type2)


def minimal_generating_sets(G, largest=4):
    """Generating sets with at most `largest` elements no proper subset of which generates.
    Testing the subsets with one element fewer suffices: a smaller generating subset lies in one of them."""
    gs = []
    for k in range(0, largest + 1):
        for S in combinations(G.elements, k):
            if G.generates(S) and not any(G.generates(T) for T in combinations(S, k - 1)):
                gs.append(frozenset(S))
    return gs


mgsD4 = minimal_generating_sets(D4, largest=8)  # every subset of D_4
assert set(mgsD4) == unordered  # every minimal generating set has 2 elements
outside = set().union(*mgsD4)
assert outside == D4.set - PhiD4 and len(outside) == 6
done("grp.pgroups.eg-generating-pairs-of-d4")

# --- grp.pgroups.eg-minimal-generating-sets-of-s3 --------------------------------------------
S3 = perm_group([cyc(3, (0, 1)), cyc(3, (0, 1, 2))], 3, "S_3")
assert len(S3) == 6
assert S3.frattini() == frozenset([S3.e])
assert len(S3.maximal_subgroups()) == 4
assert sorted(len(M) for M in S3.maximal_subgroups()) == [2, 2, 2, 3]
mgsS3 = minimal_generating_sets(S3, largest=6)  # every subset of S_3
assert len(mgsS3) == 9 and all(len(t) == 2 for t in mgsS3)
transp = [g for g in S3.elements if S3.order(g) == 2]
three = [g for g in S3.elements if S3.order(g) == 3]
assert len([t for t in mgsS3 if t <= set(transp)]) == 3
assert len([t for t in mgsS3 if len(t & set(transp)) == 1 and len(t & set(three)) == 1]) == 6
assert not S3.is_abelian()
done("grp.pgroups.eg-minimal-generating-sets-of-s3")

# --- grp.pgroups.false-minimal-generating-sets-same-size ----------------------------------------
C6 = abelian(6)
assert C6.generates([(1,)])
assert C6.generates([(2,), (3,)]) and not C6.generates([(2,)]) and not C6.generates([(3,)])
assert C6.order((2,)) == 3 and C6.order((3,)) == 2
assert C6.frattini() == frozenset([(0,)])
assert C6.maximal_subgroups() == {frozenset([(0,), (2,), (4,)]), frozenset([(0,), (3,)])}
assert sorted({len(t) for t in minimal_generating_sets(C6)}) == [1, 2]
done("grp.pgroups.false-minimal-generating-sets-same-size")

# --- grp.pgroups.burnside-basis: the note after the theorem (instances; the unit is not marked script)
# C_6: minimal generating sets {1}, {5}, {2, 3}, {3, 4} (sizes differ: part 2 fails), and they cover C_6 - Phi (part 3 holds)
assert set(minimal_generating_sets(C6, largest=6)) == {frozenset([(1,)]), frozenset([(5,)]),
                                                         frozenset([(2,), (3,)]), frozenset([(3,), (4,)])}


def non_generators(G):
    out = set()
    for x in G.elements:
        rest = [y for y in G.elements if y != x]
        if all(G.generates(X) or not G.generates(X + (x,))
               for k in range(len(rest) + 1) for X in combinations(rest, k)):
            out.add(x)
    return frozenset(out)


A4 = perm_group([cyc(4, (0, 1, 2)), cyc(4, (0, 1), (2, 3))], 4, "A_4")
for K in [C6, S3, A4, abelian(12), direct(S3, abelian(2))]:  # parts 1, 3 and 4 in finite groups that are not p-groups
    Phi = K.frattini()
    mg = minimal_generating_sets(K, largest=len(K) if len(K) <= 8 else 4)
    assert set().union(*mg) == K.set - Phi and not any(Phi & t for t in mg)  # part 3
    if len(K) <= 12:
        assert non_generators(K) == Phi  # part 4
    for k in range(3):  # part 1, for subsets of up to 2 elements: S generates iff S Phi generates G
        for S_ in combinations(K.elements, k):
            assert K.generates(S_) == (K.gen(list(S_) + list(Phi)) == K.set)
print("instances", "grp.pgroups.burnside-basis")

# --- grp.pgroups.false-frattini-of-subgroup-in-general ----------------------------------------
S4 = perm_group([cyc(4, (0, 1)), cyc(4, (0, 1, 2, 3))], 4, "S_4")
assert len(S4) == 24
stabs = [frozenset(g for g in S4.elements if g[i] == i) for i in range(4)]
assert all(M in S4.maximal_subgroups() for M in stabs)
inter = stabs[0] & stabs[1] & stabs[2] & stabs[3]
assert inter == frozenset([S4.e]) and S4.frattini() == frozenset([S4.e])
assert cyc(4, (0, 2), (1, 3)) not in stabs[0]
rho, sig = cyc(4, (0, 1, 2, 3)), cyc(4, (0, 2))
D = S4.sub(S4.gen([rho, sig]), "D4 in S4")
assert len(D) == 8 and not D.is_abelian() and not S4.is_normal(D.set)
assert D.frattini() == frozenset([D.e, cyc(4, (0, 2), (1, 3))]) == frozenset([D.e, S4.m(rho, rho)])
C4in = S4.sub(S4.gen([rho]), "C4 in S4")
assert C4in.frattini() == frozenset([S4.e, S4.m(rho, rho)])
F20 = f20()
assert len(F20) == 20
fstabs = [frozenset(g for g in F20.elements if (g[0] * c + g[1]) % 5 == c) for c in range(5)]
assert all(len(M) == 4 and M in F20.maximal_subgroups() for M in fstabs)
assert all(F20.sub(M, "stab").is_cyclic() for M in fstabs)
assert frozenset.intersection(*fstabs) == frozenset([F20.e]) and F20.frattini() == frozenset([F20.e])
C4f = F20.sub(F20.gen([(2, 0)]), "C4 in F20")
assert len(C4f) == 4 and C4f.frattini() == frozenset([(1, 0), (4, 0)])
done("grp.pgroups.false-frattini-of-subgroup-in-general")

# --- grp.pgroups.false-rank-monotone --------------------------------------------------------
G = g16()
ga, gb, gc = (1, 0, 0), (0, 1, 0), (0, 0, 1)
assert len(G) == 16 and G.order(ga) == 4 and G.order(gb) == 2 and G.order(gc) == 2
assert all(G.mul(gb, g) == G.mul(g, gb) for g in G.elements)
assert G.m(gc, ga, G.inv(gc)) == G.m(ga, gb)
assert G.comm(G.inv(ga), gc) == gb  # b = a^-1 c a c^-1
assert G.generates([ga, gc]) and not G.is_cyclic()
assert rank(G, 2) == 2
assert G.frattini() == G.gen([G.power(ga, 2), gb]) == G.powers(2) and len(G.frattini()) == 4
assert all(G.order(x) < 16 for x in G.elements)
assert G.m(gc, G.power(ga, 2), G.inv(gc)) == G.power(ga, 2)
Hset = G.gen([G.power(ga, 2), gb, gc])
H = G.sub(Hset, "H")
assert len(H) == 8 and H.is_abelian() and all(H.order(x) <= 2 for x in H.elements)
assert H.frattini() == frozenset([H.e]) and rank(H, 2) == 3
assert Hset & G.frattini() == G.gen([G.power(ga, 2), gb]) and len(Hset & G.frattini()) == 4  # H meets Phi(G) in <a^2, b>
for K in [C8, C4C2, C2_3, D4, Q8]:  # no witness of order 8
    dK = rank(K, 2)
    for L in K.subgroups():
        assert rank(K.sub(L, "L"), 2) <= dK
done("grp.pgroups.false-rank-monotone")

# --- grp.pgroups.false-frattini-is-p-th-powers ------------------------------------------------
assert all(H27.m(g, g) == ((2 * g[0]) % 3, (2 * g[1]) % 3, (2 * g[2] + g[0] * g[1]) % 3) for g in H27.elements)
assert H27.powers(3) == frozenset([(0, 0, 0)]) and not H27.is_abelian()
assert len(H27.frattini()) == 3 and H27.frattini() == Z27
done("grp.pgroups.false-frattini-is-p-th-powers")

# --- grp.pgroups.false-frattini-inside-centre -------------------------------------------------
assert D8.frattini() == frozenset((2 * i, 0) for i in range(4))
assert D8.centre() == frozenset([(0, 0), (4, 0)])
assert not D8.frattini() <= D8.centre()
assert D8.m(S, D8.power(R, 2), D8.inv(S)) == D8.power(R, -2) != D8.power(R, 2)
done("grp.pgroups.false-frattini-inside-centre")

# --- grp.pgroups.false-cyclic-iff-one-maximal-in-general ----------------------------------------
assert C6.is_cyclic() and len(C6.maximal_subgroups()) == 2
assert S3.derived() == frozenset(three + [S3.e]) and len(S3) // len(S3.derived()) == 2
assert not S3.is_cyclic()
done("grp.pgroups.false-cyclic-iff-one-maximal-in-general")

# --- Exercises -----------------------------------------------------------------------------

# x.grp.pgroups.frattini-and-burnside-basis.01
C4C4, C8C2, C9C3 = abelian(4, 4), abelian(8, 2), abelian(9, 3)
C2D4 = direct(abelian(2), D4, "C_2 x D_4")
res = {}
for G_, p in [(C4C4, 2), (C8C2, 2), (C9C3, 3), (C2D4, 2)]:
    Phi, d = check_burnside(G_, p)
    res[G_.name] = (len(Phi), d, len(G_.maximal_subgroups()))
assert res == {"C_4 x C_4": (4, 2, 3), "C_8 x C_2": (4, 2, 3), "C_9 x C_3": (3, 2, 4), "C_2 x D_4": (2, 3, 7)}
assert C4C4.frattini() == frozenset((2 * i, 2 * j) for i in range(2) for j in range(2))
assert C8C2.frattini() == frozenset((2 * i, 0) for i in range(4))
assert C9C3.frattini() == frozenset((3 * i, 0) for i in range(3))
assert C2D4.frattini() == frozenset([((0,), e4), ((0,), r2)])
done("x.grp.pgroups.frattini-and-burnside-basis.01")

# x.grp.pgroups.frattini-and-burnside-basis.02
C3C3 = abelian(3, 3)
assert gl_order(2, 3) == 48 and gl_order(3, 2) == 168


def count_tuples(G, k):
    return sum(1 for t in product(G.elements, repeat=k) if G.generates(t))


assert count_tuples(Q8, 2) == 24 == 2 ** 2 * 6
assert count_tuples(C3C3, 2) == 48
assert count_tuples(H27, 2) == 432 == 3 ** 2 * 48
assert count_tuples(C2D4, 3) == 1344 == 2 ** 3 * 168
done("x.grp.pgroups.frattini-and-burnside-basis.02")

# x.grp.pgroups.frattini-and-burnside-basis.03 (instances only)
for G_ in [D4, Q8, C4C2, abelian(2, 2)]:
    assert Fraction(count_tuples(G_, 2), len(G_) ** 2) == Fraction(3, 8)
for G_ in [C3C3, H27, C9C3]:
    assert Fraction(count_tuples(G_, 2), len(G_) ** 2) == Fraction(16, 27)
assert count_tuples(D4, 3) == 336 and Fraction(336, 512) == Fraction(21, 32) == (1 - Fraction(1, 8)) * (1 - Fraction(1, 4))
assert count_tuples(C8, 1) == 4 and count_tuples(C8, 2) == 48 and Fraction(48, 64) == 1 - Fraction(1, 4)
assert count_tuples(S3, 2) == 18
print("instances", "x.grp.pgroups.frattini-and-burnside-basis.03")

# x.grp.pgroups.frattini-and-burnside-basis.04
C4 = abelian(4)
C2 = abelian(2)
for q in [2, 3, 5]:  # (b): Z(C_p) = C_p, Phi(C_p) trivial
    Cq = abelian(q)
    assert Cq.centre() == Cq.set and Cq.frattini() == frozenset([(0,)])
assert C2D4.centre() == frozenset((z, w) for z in [(0,), (1,)] for w in [e4, r2])
assert not C2D4.centre() <= C2D4.frattini()
assert C4.frattini() == frozenset([(0,), (2,)]) and frozenset([(0,)]) in C4.subgroups()
assert not C4.frattini() <= frozenset([(0,)])
done("x.grp.pgroups.frattini-and-burnside-basis.04")

# x.grp.pgroups.frattini-and-burnside-basis.07
assert Q16.frattini() == Q16.gen([Q16.power(A, 2)]) and len(Q16.frattini()) == 4
assert Q16.centre() == frozenset([(0, 0), (4, 0)])
assert Q16.m(B, Q16.power(A, 2), Q16.inv(B)) == Q16.power(A, -2) != Q16.power(A, 2)
for K in [C8, C4C2, C2_3, D4, Q8, H27]:  # orders at most p^3: Phi inside the centre
    assert K.frattini() <= K.centre()
for K in [D4, Q8, H27]:  # non-abelian of order p^3: Z = Phi = G'
    assert K.centre() == K.frattini() == K.derived()
assert not C2D4.is_abelian() and not C2D4.centre() <= C2D4.frattini()
done("x.grp.pgroups.frattini-and-burnside-basis.07")

# x.grp.pgroups.frattini-and-burnside-basis.10
assert C6.power_set(2) == frozenset([(0,), (2,), (4,)])  # 2A
# A/2A has order 2; the images of 2 and 3 are 0 and the non-zero element: not independent
assert (2,) in C6.power_set(2) and (3,) not in C6.power_set(2)
assert not C6.generates([(3,)])
done("x.grp.pgroups.frattini-and-burnside-basis.10")

# x.grp.pgroups.frattini-and-burnside-basis.11 (instances only)
for G_, p in [(D4, 2), (Q8, 2), (H27, 3), (C4C2, 2), (D8, 2)]:
    Ms = list(G_.maximal_subgroups())
    assert len(Ms) == p + 1
    assert all(M1 & M2 == G_.frattini() for M1, M2 in combinations(Ms, 2))
    assert set().union(*Ms) == G_.set
print("instances", "x.grp.pgroups.frattini-and-burnside-basis.11")

# x.grp.pgroups.frattini-and-burnside-basis.15 (instances only)
assert all(Q8.sub(M, "M").is_cyclic() for M in Q8.maximal_subgroups())
assert frozenset([e4, r2, s, r2s]) in D4.maximal_subgroups() and not D4.sub(frozenset([e4, r2, s, r2s]), "V").is_cyclic()
assert all(C3C3.sub(M, "M").is_cyclic() for M in C3C3.maximal_subgroups())
for K in [C4C2, C2_3, D8, Q16, H27, C4C4, C8C2, C9C3, G]:
    assert not K.is_cyclic() and not all(K.sub(M, "M").is_cyclic() for M in K.maximal_subgroups())
print("instances", "x.grp.pgroups.frattini-and-burnside-basis.15")

# x.grp.pgroups.frattini-and-burnside-basis.16
Zc = C2D4.centre()
xr, xs = ((0,), r), ((0,), s)
assert len(C2D4.gen([xr, xs])) == 8
assert C2D4.gen(list(Zc) + [xr, xs]) == C2D4.set  # the images generate G/Z(G)
t12 = cyc(3, (0, 1))
assert S3.gen(list(S3.derived()) + [t12]) == S3.set and not S3.generates([t12])
assert C2.gen(list(C2.centre())) == C2.set and not C2.generates([])
done("x.grp.pgroups.frattini-and-burnside-basis.16")
