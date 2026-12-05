"""Checks of the concrete claims in 05-first-isomorphism.md.

Run from the cluster directory: python3 checks/first_isomorphism.py
Needs sympy (pip install sympy), used only for a few exact identities.

Finite groups are held as explicit multiplication tables. Permutations are tuples
p with p[i] the image of i (points numbered from 0 here, from 1 in the lesson), and
after(p, q) applies q first and p second, as the lesson composes them.

A line "ok <unit id>" means every assertion placed under that unit passed. A line
ending "(instances only)" marks a unit whose statement is general or concerns an
infinite group: the script then asserts instances and finite analogues, and the
unit does not carry check=script in the lesson.
"""
from fractions import Fraction
from itertools import product
from math import gcd

import sympy as sp


def done(unit, note=""):
    print("ok", unit, note)


# ---------------------------------------------------------------------------
# A small toolkit for finite groups


class Group:
    def __init__(self, elements, mul, name=""):
        self.elts = list(elements)
        self.set = frozenset(self.elts)
        self.name = name
        self.table = {(a, b): mul(a, b) for a in self.elts for b in self.elts}
        assert all(v in self.set for v in self.table.values()), "not closed"
        ids = [e for e in self.elts if all(self.table[e, x] == x == self.table[x, e] for x in self.elts)]
        assert len(ids) == 1
        self.e = ids[0]
        self.inverse = {}
        for a in self.elts:
            self.inverse[a] = next(b for b in self.elts if self.table[a, b] == self.e)

    def __len__(self):
        return len(self.elts)

    def m(self, *xs):
        out = xs[0]
        for x in xs[1:]:
            out = self.table[out, x]
        return out

    def power(self, a, k):
        out = self.e
        for _ in range(k):
            out = self.table[out, a]
        return out

    def order(self, a):
        k, x = 1, a
        while x != self.e:
            x, k = self.table[x, a], k + 1
        return k

    def generated(self, gens):
        seen, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.table[g, x]
                    if y not in seen:
                        seen.add(y)
                        new.append(y)
            frontier = new
        return frozenset(seen)

    def subgroups(self):
        found = {frozenset([self.e])}
        frontier = list(found)
        while frontier:
            new = []
            for h in frontier:
                for g in self.elts:
                    if g not in h:
                        k = self.generated(list(h) + [g])
                        if k not in found:
                            found.add(k)
                            new.append(k)
            frontier = new
        return found

    def is_subgroup(self, h):
        return self.e in h and all(self.table[a, self.inverse[b]] in h for a in h for b in h)

    def is_normal(self, n):
        return all(self.m(g, x, self.inverse[g]) in n for g in self.elts for x in n)

    def normal_subgroups(self):
        return {h for h in self.subgroups() if self.is_normal(h)}

    def coset(self, a, n):
        return frozenset(self.table[a, x] for x in n)

    def cosets(self, n):
        return {self.coset(a, n) for a in self.elts}

    def sub(self, h, name=""):
        return Group(sorted(h, key=self.elts.index), lambda a, b: self.table[a, b], name)

    def quotient(self, n, name=""):
        """G/N: the elements are the left cosets, the product is the setwise product."""
        assert self.is_normal(n)
        cs = sorted(self.cosets(n), key=lambda c: min(self.elts.index(x) for x in c))

        def mul(c, d):
            p = frozenset(self.table[a, b] for a in c for b in d)
            assert p in cs  # the setwise product of two cosets is a coset
            return p

        return Group(cs, mul, name)

    def is_abelian(self):
        return all(self.table[a, b] == self.table[b, a] for a in self.elts for b in self.elts)

    def centre(self):
        return frozenset(z for z in self.elts if all(self.table[z, x] == self.table[x, z] for x in self.elts))

    def order_profile(self):
        return tuple(sorted(self.order(a) for a in self.elts))

    def generators(self):
        gens, span = [], frozenset([self.e])
        for g in self.elts:
            if g not in span:
                gens.append(g)
                span = self.generated(gens)
        return gens


def homs(G, H):
    """Every homomorphism from G to H, each as a dict."""
    gens = G.generators()
    # write each element of G as (generator index, earlier element), by breadth-first search
    recipe, seen, frontier = [], {G.e}, [G.e]
    while frontier:
        new = []
        for x in frontier:
            for i, g in enumerate(gens):
                y = G.table[g, x]
                if y not in seen:
                    seen.add(y)
                    new.append(y)
                    recipe.append((y, i, x))
        frontier = new
    out = []
    for images in product(H.elts, repeat=len(gens)):
        f = {G.e: H.e}
        for y, i, x in recipe:
            f[y] = H.table[images[i], f[x]]
        # f(g b) = f(g) f(b) for every generator g and every b implies that f is a homomorphism
        if all(f[G.table[g, b]] == H.table[images[i], f[b]] for i, g in enumerate(gens) for b in G.elts):
            assert all(f[G.table[a, b]] == H.table[f[a], f[b]] for a in G.elts for b in G.elts)
            out.append(f)
    return out


def kernel(f, G, H):
    return frozenset(a for a in G.elts if f[a] == H.e)


def image(f):
    return frozenset(f.values())


def is_hom(f, G, H):
    return all(f[G.table[a, b]] == H.table[f[a], f[b]] for a in G.elts for b in G.elts)


def isomorphic(G, H):
    if len(G) != len(H) or G.order_profile() != H.order_profile():
        return False
    return any(len(image(f)) == len(H) for f in homs(G, H))


def cyclic(n, name=None):
    return Group(range(n), lambda a, b: (a + b) % n, name or f"C{n}")


def direct(G, H, name=""):
    return Group([(a, b) for a in G.elts for b in H.elts],
                 lambda x, y: (G.table[x[0], y[0]], H.table[x[1], y[1]]), name)


def after(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def perm(cycles, n):
    """The permutation of n points with the given cycles, written with points 1..n as in the lesson."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def perm_group(gens, name=""):
    n = len(gens[0])
    seen, frontier = {tuple(range(n))}, [tuple(range(n))]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = after(g, x)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return Group(sorted(seen), after, name)


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j, length = p[j], length + 1
            if length % 2 == 0:
                s = -s
    return s


def matmul(a, b, p):
    """2 x 2 matrices as (a, b, c, d) for rows (a, b), (c, d), entries modulo p."""
    return ((a[0] * b[0] + a[1] * b[2]) % p, (a[0] * b[1] + a[1] * b[3]) % p,
            (a[2] * b[0] + a[3] * b[2]) % p, (a[2] * b[1] + a[3] * b[3]) % p)


def det2(m, p):
    return (m[0] * m[3] - m[1] * m[2]) % p


C1, C2, C3, C4, C5, C6, C7, C8 = (cyclic(n) for n in range(1, 9))
C12 = cyclic(12)
V4 = direct(C2, C2, "V4")
C4xC2 = direct(C4, C2, "C4xC2")
C2cubed = direct(V4, C2, "C2xC2xC2")
S3 = perm_group([perm([[1, 2]], 3), perm([[1, 2, 3]], 3)], "S3")
S4 = perm_group([perm([[1, 2]], 4), perm([[1, 2, 3, 4]], 4)], "S4")
A4 = S4.sub([g for g in S4.elts if sign(g) == 1], "A4")
r, s = perm([[1, 2, 3, 4]], 4), perm([[2, 4]], 4)
D4 = perm_group([r, s], "D4")
# Q8 inside SL_2(F_3): i = (0 1; -1 0), j = (1 1; 1 -1)
qi, qj = (0, 1, 2, 0), (1, 1, 1, 2)
_q = {(1, 0, 0, 1)}
while True:
    bigger = _q | {matmul(a, b, 3) for a in _q | {qi, qj} for b in _q | {qi, qj}}
    if bigger == _q:
        break
    _q = bigger
Q8 = Group(sorted(_q), lambda a, b: matmul(a, b, 3), "Q8")
assert len(Q8) == 8 and not Q8.is_abelian() and Q8.order_profile() == (1, 2, 4, 4, 4, 4, 4, 4)
assert len(D4) == 8 and D4.order_profile() == (1, 2, 2, 2, 2, 2, 4, 4)
assert len(S3) == 6 and len(S4) == 24 and len(A4) == 12

UP_TO_7 = [C1, C2, C3, C4, V4, C5, C6, S3, C7]     # grp.classification.order-up-to-7
ORDER_8 = [C8, C4xC2, C2cubed, D4, Q8]             # grp.classification.order-8
SMALL = UP_TO_7 + ORDER_8
# the lists hold pairwise non-isomorphic groups
for i, G in enumerate(SMALL):
    for H in SMALL[i + 1:]:
        assert not isomorphic(G, H)


def iso_type(G):
    names = [H.name for H in SMALL + [A4, C12, S4] if isomorphic(G, H)]
    assert len(names) == 1, names
    return names[0]


def induced(G, N, f):
    """The rule aN -> f(a) as a dict on cosets, or None if it is not well defined."""
    g = {}
    for a in G.elts:
        c = G.coset(a, N)
        if c in g and g[c] != f[a]:
            return None
        g[c] = f[a]
    return g


# ---------------------------------------------------------------------------
# grp.homs.pair-determinant-and-winding
a, b, c, d, e, f_, g_, h_ = sp.symbols("a b c d e f g h")
M1, M2 = sp.Matrix([[a, b], [c, d]]), sp.Matrix([[e, f_], [g_, h_]])
assert sp.expand((M1 * M2).det() - M1.det() * M2.det()) == 0
X, X2, Y = sp.Matrix([[3, 0], [0, 1]]), sp.Matrix([[1, 1], [1, 4]]), sp.Matrix([[0, 2], [1, 0]])
assert X.det() == 3 and X2.det() == 3 and Y.det() == -2
assert (X.inv() * X2).det() == 1                     # X and X2 lie in one coset of SL_2
assert (X * Y).det() == -6 and (X2 * Y).det() == -6  # the coset of the product does not depend on the choice
assert (X.inv() * Y).det() != 1                      # different determinants, different cosets
# a matrix M of determinant t is diag(t, 1) times a matrix of determinant 1
t = sp.symbols("t", nonzero=True)
Dt = sp.Matrix([[t, 0], [0, 1]])
Mt = sp.Matrix([[a, b], [c, d]])
assert sp.simplify((Dt.inv() * Mt).det() - Mt.det() / t) == 0


def e12(k):
    """exp(2 pi i k/12), exactly."""
    return sp.cos(2 * sp.pi * sp.Rational(k, 12)) + sp.I * sp.sin(2 * sp.pi * sp.Rational(k, 12))


for k in range(-12, 25):
    for l in range(0, 12):
        assert sp.expand(e12(k) * e12(l) - e12(k + l)) == 0
    assert (sp.expand(e12(k) - 1) == 0) == (k % 12 == 0)       # value 1 exactly at the integers
assert sp.expand(e12(3) - sp.I) == 0 and sp.expand(e12(6) + 1) == 0 and sp.expand(e12(9) + sp.I) == 0
assert sp.expand(e12(3 + 36) - sp.I) == 0                      # 1/4 and 1/4 + 3 give the same point
assert sp.expand(e12(3) * e12(6) - e12(9)) == 0                # i times -1 is -i
done("grp.homs.pair-determinant-and-winding", "(instances only)")

# ---------------------------------------------------------------------------
# grp.homs.quotient-universal-property, grp.homs.first-isomorphism, grp.homs.order-of-image:
# every clause, for every homomorphism between the groups below.
SOURCES = [C4, V4, C6, S3, C8, C4xC2, D4, Q8, A4, C12]
TARGETS = [C2, C3, C4, V4, C6, S3, D4, Q8]
count_homs = {}
for G in SOURCES:
    normals = G.normal_subgroups()
    for H in TARGETS:
        fs = homs(G, H)
        count_homs[G.name, H.name] = len(fs)
        for f in fs:
            K, I = kernel(f, G, H), image(f)
            assert G.is_normal(K) and H.is_subgroup(I)
            # order-of-image
            assert len(G) == len(K) * len(I) and len(H) % len(I) == 0
            if gcd(len(G), len(H)) == 1:
                assert I == {H.e}
            # the fibres are the cosets of the kernel
            fibres = {frozenset(x for x in G.elts if f[x] == y) for y in I}
            assert fibres == G.cosets(K)
            # setwise product of fibres (proof by transport from the image)
            fib = {y: frozenset(x for x in G.elts if f[x] == y) for y in I}
            for y in I:
                for z in I:
                    assert frozenset(G.table[p, q] for p in fib[y] for q in fib[z]) == fib[H.table[y, z]]
            for N in normals:
                g = induced(G, N, f)
                # the map exists exactly when N lies in the kernel, and then f is constant on cosets
                assert (g is not None) == (N <= K)
                if g is None:
                    continue
                Q = G.quotient(N)
                assert is_hom(g, Q, H)
                assert image(g) == I
                assert kernel(g, Q, H) == {G.coset(k, N) for k in K}
                injective = len(set(g.values())) == len(g)
                assert injective == (N == K)
                if N == K:  # first isomorphism theorem: a bijective homomorphism onto the image
                    assert set(g.values()) == set(I) and len(g) == len(I)
        # part 3: homomorphisms out of G/N correspond to homomorphisms out of G that kill N
        for N in normals:
            assert len(homs(G.quotient(N), H)) == sum(1 for f in fs if N <= kernel(f, G, H))
done("grp.homs.quotient-universal-property", "(instances only)")
done("grp.homs.first-isomorphism", "(instances only)")
done("grp.homs.order-of-image", "(instances only)")

# ---------------------------------------------------------------------------
# grp.homs.quotient-of-product
for H1, H2 in [(C4, C2), (C4, C4), (S3, C4), (D4, C2), (C6, S3)]:
    P = direct(H1, H2)
    for N1 in H1.normal_subgroups():
        for N2 in H2.normal_subgroups():
            N = frozenset((x, y) for x in N1 for y in N2)
            assert P.is_normal(N)
            Q1, Q2 = H1.quotient(N1), H2.quotient(N2)
            T = direct(Q1, Q2)
            p = {(x, y): (H1.coset(x, N1), H2.coset(y, N2)) for (x, y) in P.elts}
            assert is_hom(p, P, T) and image(p) == T.set and kernel(p, P, T) == N
            phi = induced(P, N, p)
            PQ = P.quotient(N)
            assert phi is not None and is_hom(phi, PQ, T) and len(set(phi.values())) == len(PQ) == len(T)
done("grp.homs.quotient-of-product", "(instances only)")

# ---------------------------------------------------------------------------
# grp.homs.eg-cyclic-groups-as-quotients-of-z (the kernel of k -> x^k is nZ, n the order of x)
for G in [C6, C12, C8]:
    for x in G.elts:
        n = G.order(x)
        ker = [k for k in range(-3 * n, 3 * n + 1) if G.power(x, k % n if k >= 0 else (k % n)) == G.e]
        assert ker == [k for k in range(-3 * n, 3 * n + 1) if k % n == 0]   # the kernel of k -> x^k is nZ
done("grp.homs.eg-cyclic-groups-as-quotients-of-z", "(instances only)")

# grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n: k -> h^k on Z is constant on the cosets of nZ
# exactly when h^n = e, and the induced map on Z/nZ is then a homomorphism (instances)
for n in range(1, 9):
    for H in [C4, C6, V4, S3, D4, Q8]:
        for hh in H.elts:
            pw = lambda k: H.power(hh, k % H.order(hh))
            constant = all(pw(k) == pw(k + n) for k in range(0, 2 * n))
            assert constant == (H.power(hh, n) == H.e)
            if constant:
                pbar = {k: pw(k) for k in range(n)}
                assert is_hom(pbar, cyclic(n), H) and pbar[1 % n] == hh     # the induced map sends 1 + nZ to h
done("grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n", "(instances only)")

# ---------------------------------------------------------------------------
# grp.homs.eg-quotients-by-surjections (finite analogues of the rows of the table)
for p in (2, 3, 5):
    GL = [m for m in product(range(p), repeat=4) if det2(m, p)]
    SL = [m for m in GL if det2(m, p) == 1]
    assert {det2(m, p) for m in GL} == set(range(1, p))                       # det is onto
    assert all(det2(matmul(x, y, p), p) == det2(x, p) * det2(y, p) % p for x in GL[:40] for y in GL)
    assert len(GL) == len(SL) * (p - 1)
    for dd in range(1, p):                                                    # fibres are the cosets diag(d,1) SL
        assert {matmul((dd, 0, 0, 1), m, p) for m in SL} == {m for m in GL if det2(m, p) == dd}
for G in (S3, S4):
    sg = {x: (0 if sign(x) == 1 else 1) for x in G.elts}
    assert is_hom(sg, G, C2) and image(sg) == C2.set and 2 * len(kernel(sg, G, C2)) == len(G)
    assert iso_type(G.quotient(kernel(sg, G, C2))) == "C2"
u, v, w, z = sp.symbols("u v w z", real=True)
assert sp.expand(sp.Abs(sp.expand((u + sp.I * v) * (w + sp.I * z))) ** 2 - (u ** 2 + v ** 2) * (w ** 2 + z ** 2)) == 0
for n in range(1, 13):                                                        # Z -> C_n, k -> k mod n
    assert [k for k in range(-2 * n, 2 * n + 1) if k % n == 0] == list(range(-2 * n, 2 * n + 1, n))
done("grp.homs.eg-quotients-by-surjections", "(instances only)")

# grp.homs.eg-circle-as-quotient
th, ph = sp.symbols("theta phi", real=True)
rot = lambda x: sp.Matrix([[sp.cos(x), -sp.sin(x)], [sp.sin(x), sp.cos(x)]])
assert sp.simplify(rot(th) * rot(ph) - rot(th + ph)) == sp.zeros(2, 2)
assert sp.simplify(rot(th).det()) == 1 and sp.simplify(rot(th) * rot(th).T) == sp.eye(2)
assert rot(2 * sp.pi * 3) == sp.eye(2) and rot(2 * sp.pi * sp.Rational(1, 2)) != sp.eye(2)
# the elements of order dividing n in R/Z are the classes of k/n, and they form a cyclic group of order n
for n in range(1, 13):
    classes = {Fraction(k, n) % 1 for k in range(n)}
    assert len(classes) == n
    assert {(n * x) % 1 for x in classes} == {0}
    orders = sorted(min(m for m in range(1, n + 1) if (m * x) % 1 == 0) for x in classes)
    assert orders == sorted(cyclic(n).order(k) for k in range(n))
done("grp.homs.eg-circle-as-quotient", "(instances only)")

# grp.homs.eg-define-on-the-group-not-the-cosets
box = range(-6, 7)
assert {(x, y) for x in box for y in box if x - y == 0} == {(k, k) for k in box}
assert {x - 0 for x in box} == set(box)
done("grp.homs.eg-define-on-the-group-not-the-cosets", "(instances only)")

# grp.homs.eg-reduction-z12-to-z4
red = {x: x % 4 for x in C12.elts}
assert is_hom(red, C12, C4)
N = C12.generated([4])
assert N == {0, 4, 8} and kernel(red, C12, C4) == N and image(red) == C4.set
assert iso_type(C12.quotient(N)) == "C4"
assert all((x % 12) % 4 == x % 4 for x in range(-48, 48))          # 12Z lies in 4Z: the rule is well defined
done("grp.homs.eg-reduction-z12-to-z4")

# grp.homs.eg-homs-out-of-cn
assert count_homs["C4", "S3"] == 4 and len([h for h in S3.elts if S3.power(h, 4) == S3.e]) == 4
assert len(homs(C6, C4)) == 2 and len([h for h in C4.elts if C4.power(h, 6) == C4.e]) == 2
transpositions = {perm([[1, 2]], 3), perm([[1, 3]], 3), perm([[2, 3]], 3)}
assert {h for h in S3.elts if S3.power(h, 4) == S3.e} == {S3.e} | transpositions
assert [S3.order(h) for h in S3.elts].count(3) == 2                     # the two 3-cycles have order 3
assert all(C4.power(h, 4) == C4.e for h in C4.elts)
assert {h for h in C4.elts if C4.power(h, 6) == C4.e} == {h for h in C4.elts if C4.power(h, 2) == C4.e} == {0, 2}
for n in range(1, 9):
    Cn = cyclic(n)
    for H in [C4, C6, V4, S3, D4, Q8]:
        roots = {h for h in H.elts if H.power(h, n) == H.e}
        fs = homs(Cn, H)
        assert {f[1 % n] for f in fs} == roots and len(fs) == len(roots)
        assert all(f[k] == H.power(f[1 % n], k) for f in fs for k in Cn.elts)
done("grp.homs.eg-homs-out-of-cn")

# ---------------------------------------------------------------------------
# grp.homs.false-any-rule-on-cosets
assert 0 % 6 == 6 % 6 and 0 % 4 != 6 % 4 and 6 % 4 == 2 and 6 % 4 != 0   # f(6) = 2 + 4Z, so 6Z is not in 4Z
assert 0 % 2 == 2 % 2 and 0 % 3 != 2 % 3
for m in range(1, 13):
    for n in range(1, 13):
        well_defined = all(len({x % n for x in range(0, m * n * 2) if x % m == c}) == 1 for c in range(m))
        assert well_defined == (m % n == 0)
done("grp.homs.false-any-rule-on-cosets")

# grp.homs.false-quotient-is-codomain
dbl = {x: (2 * x) % 4 for x in C2.elts}
assert is_hom(dbl, C2, C4) and kernel(dbl, C2, C4) == {0} and image(dbl) == {0, 2}
assert not isomorphic(C2.quotient(frozenset([0])), C4)
triv = {0: 0}
assert is_hom(triv, C1, C2) and len(C1.quotient(frozenset([0]))) == 1 != len(C2)
window = range(-50, 51)
assert all(2 * (x + y) == 2 * x + 2 * y for x in window for y in window)        # x -> 2x is additive
assert len({2 * x for x in window}) == len(window) and all((2 * x) % 2 == 0 for x in window)
done("grp.homs.false-quotient-is-codomain")


def subgroup_types(G):
    return {iso_type(G.sub(h)) for h in G.subgroups()}


def quotient_types(G):
    return {iso_type(G.quotient(n)) for n in G.normal_subgroups()}


# grp.homs.false-quotient-embeds
Z = Q8.centre()
assert len(Z) == 2 and iso_type(Q8.quotient(Z)) == "V4"
assert [Q8.order(x) for x in Q8.elts].count(2) == 1
assert "V4" not in subgroup_types(Q8)
for G in SMALL:
    assert (quotient_types(G) <= subgroup_types(G)) == (G.name != "Q8")   # Q8 is the only witness of order <= 8
for n in range(1, 13):   # every quotient of a finite cyclic group is isomorphic to a subgroup
    Cn = cyclic(n)
    sub_profiles = {Cn.sub(h).order_profile() for h in Cn.subgroups()}
    assert all(Cn.quotient(nn).order_profile() in sub_profiles for nn in Cn.normal_subgroups())
    assert all(Cn.quotient(nn).is_abelian() for nn in Cn.normal_subgroups())
cosets_q8 = sorted(Q8.cosets(Z), key=lambda c: sorted(c))
for choice in product(*[sorted(c) for c in cosets_q8]):        # all 16 sets of coset representatives
    assert any(Q8.table[x, y] not in choice for x in choice for y in choice)
assert {Q8.table[x, x] for x in Q8.elts if x not in Z} == {next(z for z in Z if z != Q8.e)}   # i^2 = j^2 = k^2 = -1
assert all(Q8.table[z, z] == Q8.e for z in Z)
done("grp.homs.false-quotient-embeds")

# grp.homs.false-kernel-times-image
sq = {x: (2 * x) % 4 for x in C4.elts}
assert is_hom(sq, C4, C4) and kernel(sq, C4, C4) == {0, 2} and image(sq) == {0, 2}
assert iso_type(direct(C4.sub(kernel(sq, C4, C4)), C4.sub(image(sq)))) == "V4" and not isomorphic(V4, C4)
sg = {x: (perm([[1, 2]], 3) if sign(x) == -1 else S3.e) for x in S3.elts}
assert is_hom(sg, S3, S3) and len(kernel(sg, S3, S3)) == 3 and len(image(sg)) == 2
assert direct(S3.sub(kernel(sg, S3, S3)), S3.sub(image(sg))).is_abelian() and not S3.is_abelian()
assert [h for h in C4.subgroups() if len(h) == 2] == [frozenset({0, 2})]
t12 = perm([[1, 2]], 3)
assert {sg[x] for x in S3.generated([t12])} == image(sg) and len(S3.generated([t12])) == 2
assert any(S3.table[t12, k] != S3.table[k, t12] for k in kernel(sg, S3, S3))
for G in [C1, C2, C3, V4]:
    for K in G.normal_subgroups():
        assert isomorphic(G, direct(G.sub(K), G.quotient(K)))
for G in [C1, C2, C3, V4]:   # groups of order below 4, and the other group of order 4: no witness
    for H in SMALL:
        for f in homs(G, H):
            assert isomorphic(G, direct(G.sub(kernel(f, G, H)), H.sub(image(f))))
done("grp.homs.false-kernel-times-image")

# grp.homs.false-iso-subgroups-iso-quotients and grp.homs.false-iso-quotients-iso-kernels
SQ = C4xC2.generated([(2, 0)])    # <a^2>
SB = C4xC2.generated([(0, 1)])    # <b>
assert len(SQ) == len(SB) == 2 and C4xC2.is_normal(SQ) and C4xC2.is_normal(SB)
assert iso_type(C4xC2.quotient(SQ)) == "V4" and iso_type(C4xC2.quotient(SB)) == "C4"
assert all(C4xC2.table[x, x] in SQ for x in C4xC2.elts)        # every square lies in <a^2>
assert C4xC2.quotient(SB).order(C4xC2.coset((1, 0), SB)) == 4  # the coset of a has order 4
for n in (2, 3):   # Z/nZ has n elements: the cosets of nZ
    assert len({x % n for x in range(-12, 13)}) == n


def witness_same_sub_other_quotient(G):
    ns = list(G.normal_subgroups())
    return any(isomorphic(G.sub(n1), G.sub(n2)) and not isomorphic(G.quotient(n1), G.quotient(n2))
               for n1 in ns for n2 in ns)


def witness_same_quotient_other_sub(G):
    ns = list(G.normal_subgroups())
    return any(isomorphic(G.quotient(n1), G.quotient(n2)) and not isomorphic(G.sub(n1), G.sub(n2))
               for n1 in ns for n2 in ns)


assert not any(witness_same_sub_other_quotient(G) for G in UP_TO_7)
assert witness_same_sub_other_quotient(C4xC2)
done("grp.homs.false-iso-subgroups-iso-quotients")

A_ = C4xC2.generated([(1, 0)])
B_ = C4xC2.generated([(2, 0), (0, 1)])
assert len(A_) == len(B_) == 4
assert iso_type(C4xC2.sub(A_)) == "C4" and iso_type(C4xC2.sub(B_)) == "V4"
assert iso_type(C4xC2.quotient(A_)) == "C2" and iso_type(C4xC2.quotient(B_)) == "C2"
assert not any(witness_same_quotient_other_sub(G) for G in UP_TO_7)
for G in (C4, V4):
    assert any(len(n) == 2 and len(G.quotient(n)) == 2 for n in G.normal_subgroups())
assert not isomorphic(C4, V4)
rot_sub, four = D4.generated([r]), D4.generated([after(r, r), s])
assert iso_type(D4.sub(rot_sub)) == "C4" and iso_type(D4.sub(four)) == "V4"
assert iso_type(D4.quotient(rot_sub)) == "C2" and iso_type(D4.quotient(four)) == "C2"
done("grp.homs.false-iso-quotients-iso-kernels")

# ---------------------------------------------------------------------------
# x.grp.homs.first-isomorphism.01
for p in (2, 3, 5):
    GL = [m for m in product(range(p), repeat=4) if det2(m, p)]
    assert len(GL) == (p * p - 1) * (p * p - p)
    assert len([m for m in GL if det2(m, p) == 1]) == p * (p * p - 1)
assert 3 * (3 * 3 - 1) == 24
done("x.grp.homs.first-isomorphism.01", "(instances only: p = 2, 3, 5)")

# x.grp.homs.first-isomorphism.02
f = {x: (3 * x) % 12 for x in C12.elts}
assert is_hom(f, C12, C12) and kernel(f, C12, C12) == {0, 4, 8} and image(f) == {0, 3, 6, 9}
assert induced(C12, kernel(f, C12, C12), f) == {
    frozenset({0, 4, 8}): 0, frozenset({1, 5, 9}): 3, frozenset({2, 6, 10}): 6, frozenset({3, 7, 11}): 9}
assert iso_type(C12.quotient(kernel(f, C12, C12))) == "C4" and iso_type(C12.sub(image(f))) == "C4"
C4xC6 = direct(C4, C6)
h = lambda x: (x % 4, x % 6)
assert all(h(x + y) == C4xC6.table[h(x), h(y)] for x in range(-24, 24) for y in range(-24, 24))
assert [x for x in range(-36, 37) if h(x) == (0, 0)] == list(range(-36, 37, 12))
img = {h(x) for x in range(12)}
assert img == {h(x) for x in range(-60, 60)} and len(img) == 12
assert img == {(i, j) for i in range(4) for j in range(6) if (i - j) % 2 == 0}
assert len(C4xC6) == 24 and iso_type(C4xC6.sub(img)) == "C12"
C4xC4 = direct(C4, C4)
dif = {(x, y): (x - y) % 4 for (x, y) in C4xC4.elts}
assert is_hom(dif, C4xC4, C4) and image(dif) == C4.set
assert kernel(dif, C4xC4, C4) == {(x, x) for x in range(4)}
assert iso_type(C4xC4.quotient(kernel(dif, C4xC4, C4))) == "C4"
done("x.grp.homs.first-isomorphism.02")

# x.grp.homs.first-isomorphism.03


def rule(m, n, c):
    """x + mZ -> cx + nZ as a dict on Z/m, or None if it is not well defined."""
    out = {}
    for x in range(0, 3 * m * n):
        if x % m in out and out[x % m] != (c * x) % n:
            return None
        out[x % m] = (c * x) % n
    return out


ga = rule(10, 5, 1)
assert ga is not None and is_hom(ga, cyclic(10), C5) and kernel(ga, cyclic(10), C5) == {0, 5} and image(ga) == C5.set
assert rule(5, 10, 1) is None and 0 % 5 == 5 % 5 and 0 % 10 != 5 % 10
gc = rule(5, 10, 2)
assert gc is not None and is_hom(gc, C5, cyclic(10)) and kernel(gc, C5, cyclic(10)) == {0}
assert image(gc) == {0, 2, 4, 6, 8}
gd = rule(6, 9, 3)
assert gd is not None and is_hom(gd, C6, cyclic(9)) and kernel(gd, C6, cyclic(9)) == {0, 3} and image(gd) == {0, 3, 6}
assert rule(6, 9, 2) is None and (2 * 0) % 9 == 0 and (2 * 6) % 9 == 3
for m in range(1, 13):
    for n in range(1, 13):
        for c in range(n):
            assert (rule(m, n, c) is not None) == ((c * m) % n == 0)
done("x.grp.homs.first-isomorphism.03")

# x.grp.homs.first-isomorphism.04
# (b) homomorphisms with the same kernel have isomorphic images (instances)
for G in [C6, S3, C4xC2, D4]:
    for H in [C6, S3, D4]:
        fs = homs(G, H)
        for f1 in fs:
            for f2 in fs:
                if kernel(f1, G, H) == kernel(f2, G, H):
                    assert isomorphic(H.sub(image(f1)), H.sub(image(f2)))
# (c) the identity and inversion on C3: same kernel, same image, different maps
idm, inv = {x: x for x in C3.elts}, {x: (-x) % 3 for x in C3.elts}
assert is_hom(idm, C3, C3) and is_hom(inv, C3, C3) and idm != inv
assert kernel(idm, C3, C3) == kernel(inv, C3, C3) and image(idm) == image(inv)
# (d) the normal subgroups of S3 have orders 1, 3, 6, so no quotient has order 3
assert sorted(len(n) for n in S3.normal_subgroups()) == [1, 3, 6]
assert {h for h in S3.subgroups() if len(h) == 2} == {S3.generated([t]) for t in transpositions}
t13, t23 = perm([[1, 3]], 3), perm([[2, 3]], 3)
assert S3.m(t13, t12, S3.inverse[t13]) == t23 and t23 not in S3.generated([t12])
assert S3.generated([perm([[1, 2, 3]], 3)]) == {x for x in S3.elts if sign(x) == 1}
assert "C3" in subgroup_types(S3) and "C3" not in quotient_types(S3)
assert count_homs["S3", "C3"] == 1
done("x.grp.homs.first-isomorphism.04")

# x.grp.homs.first-isomorphism.05
diagonals = [frozenset({0, 2}), frozenset({1, 3})]
side = lambda i, j: frozenset({i, j})
pairs_of_sides = [frozenset({side(0, 1), side(2, 3)}), frozenset({side(1, 2), side(3, 0)})]


def swaps(g, objects, act):
    moved = [act(g, o) for o in objects]
    assert set(moved) == set(objects)
    return -1 if moved[0] != objects[0] else 1


on_set = lambda g, o: frozenset(g[i] for i in o)
on_pair = lambda g, o: frozenset(on_set(g, sd) for sd in o)
PM = Group([(x, y) for x in (1, -1) for y in (1, -1)], lambda p, q: (p[0] * q[0], p[1] * q[1]), "pm x pm")
F = {g: (swaps(g, diagonals, on_set), swaps(g, pairs_of_sides, on_pair)) for g in D4.elts}
rr = after(r, r)
assert F[r] == (-1, -1) and F[s] == (1, -1) and F[rr] == (1, 1) and F[after(r, s)] == (-1, 1)
assert after(r, s) == perm([[1, 2], [3, 4]], 4) and rr == perm([[1, 3], [2, 4]], 4)
assert is_hom(F, D4, PM) and image(F) == PM.set and kernel(F, D4, PM) == {D4.e, rr}
assert D4.centre() == {D4.e, rr} and iso_type(D4.quotient(D4.centre())) == "V4"
assert iso_type(PM) == "V4"
done("x.grp.homs.first-isomorphism.05")

# x.grp.homs.first-isomorphism.06
assert sorted(len(n) for n in S3.normal_subgroups()) == [1, 3, 6]
assert quotient_types(S3) == {"S3", "C2", "C1"}
assert sorted(len(n) for n in D4.normal_subgroups()) == [1, 2, 4, 4, 4, 8]
assert D4.normal_subgroups() == {frozenset([D4.e]), D4.generated([rr]), D4.generated([r]), D4.generated([rr, s]),
                                 D4.generated([rr, after(r, s)]), D4.set}
assert quotient_types(D4) == {"D4", "V4", "C2", "C1"}
assert {D4.table[x, x] for x in D4.elts} == {D4.e, rr}
assert [D4.order(x) for x in D4.elts].count(2) == 5 and [Q8.order(x) for x in Q8.elts].count(2) == 1
assert sorted(len(n) for n in Q8.normal_subgroups()) == [1, 2, 4, 4, 4, 8]
assert len(Q8.subgroups()) == 6 and Q8.subgroups() == Q8.normal_subgroups()
assert quotient_types(Q8) == {"Q8", "V4", "C2", "C1"}
assert not isomorphic(D4, Q8)
done("x.grp.homs.first-isomorphism.06")

# x.grp.homs.first-isomorphism.07
assert count_homs["S3", "C6"] == 2 and count_homs["D4", "C4"] == 4 and count_homs["A4", "C6"] == 3
assert sorted(len(n) for n in A4.normal_subgroups()) == [1, 4, 12]
assert iso_type(A4.quotient(next(n for n in A4.normal_subgroups() if len(n) == 4))) == "C3"
for G, H in [(S3, C6), (D4, C4), (A4, C6), (Q8, C4), (D4, V4)]:
    by_kernel = sum(sum(1 for g in homs(G.quotient(n), H) if len(set(g.values())) == len(g))
                    for n in G.normal_subgroups())
    assert by_kernel == count_homs[G.name, H.name]
assert sum(1 for g in homs(C3, C6) if len(set(g.values())) == 3) == 2
assert sum(1 for g in homs(C2, C4) if len(set(g.values())) == 2) == 1
assert sum(1 for g in homs(C2, C6) if len(set(g.values())) == 2) == 1
assert [iso_type(D4.quotient(n)) for n in D4.normal_subgroups() if len(n) == 4] == ["C2"] * 3
done("x.grp.homs.first-isomorphism.07")

# x.grp.homs.first-isomorphism.08: aN -> f(a)M is well defined exactly when f(N) lies in M (instances)
for G, H in [(C4xC2, D4), (D4, V4), (S3, S3), (C12, C6), (Q8, D4)]:
    for f in homs(G, H):
        for N in G.normal_subgroups():
            for M in H.normal_subgroups():
                HM = H.quotient(M)
                Fq = {x: H.coset(f[x], M) for x in G.elts}
                gq = induced(G, N, Fq)
                assert (gq is not None) == ({f[x] for x in N} <= M)
                if gq is not None:
                    assert is_hom(gq, G.quotient(N), HM)
done("x.grp.homs.first-isomorphism.08", "(instances only)")

# x.grp.homs.first-isomorphism.09: in the witness, the kernel of G -> G/M is M and is not N
G = C4xC2
proj = {x: G.coset(x, SB) for x in G.elts}
assert kernel(proj, G, G.quotient(SB)) == SB != SQ and isomorphic(G.sub(SQ), G.sub(SB))
assert not isomorphic(G.quotient(SQ), G.quotient(SB))
done("x.grp.homs.first-isomorphism.09")

# x.grp.homs.first-isomorphism.10 (instances)
for G in [C12, D4, S3, C4xC2, A4]:
    for H in [C2, C3, C4, V4, C6, S3]:
        for f in homs(G, H):
            if image(f) == H.set:
                for N in G.normal_subgroups():
                    if N <= kernel(f, G, H) and len(G) // len(N) == len(H):
                        assert N == kernel(f, G, H)
done("x.grp.homs.first-isomorphism.10", "(instances only)")

# x.grp.homs.first-isomorphism.11
for G in [V4, C4xC2, D4, Q8, S3, C6]:
    autos = [f for f in homs(G, G) if len(image(f)) == len(G)]
    for al in autos:
        for n in G.normal_subgroups():
            assert isomorphic(G.quotient(n), G.quotient(frozenset(al[x] for x in n)))
    if G is C4xC2:
        assert len(autos) == 8
        assert not any(frozenset(al[x] for x in SQ) == SB for al in autos)    # none carries <a^2> to <b>
        assert all(al[(2, 0)] == (2, 0) for al in autos)                      # every one fixes a^2
        assert {G.table[x, x] for x in G.elts} == SQ and (0, 1) not in SQ      # a^2 is a square, b is not
    if G is V4:
        twos = [n for n in G.subgroups() if len(n) == 2]
        assert len(twos) == 3 and len(autos) == 6
        assert all(any(frozenset(al[x] for x in n1) == n2 for al in autos) for n1 in twos for n2 in twos)
done("x.grp.homs.first-isomorphism.11", "(part (b) in full; part (a) on instances)")

# x.grp.homs.first-isomorphism.12 (instances)
for G in [S3, C6, D4, A4, C12, S4]:
    subs = G.subgroups()
    for n in G.normal_subgroups():
        index = len(G) // len(n)
        for k in subs:
            if gcd(len(k), index) == 1:
                assert k <= n
        if gcd(len(n), index) == 1:
            assert [k for k in subs if len(k) == len(n)] == [n]
done("x.grp.homs.first-isomorphism.12", "(instances only)")

# x.grp.homs.first-isomorphism.13 (instances)
for G in [C12, S3, D4, C4xC2, A4, C6]:
    ns = list(G.normal_subgroups())
    for m1 in ns:
        for n1 in ns:
            both = m1 & n1
            T = direct(G.quotient(m1), G.quotient(n1))
            diag = {x: (G.coset(x, m1), G.coset(x, n1)) for x in G.elts}
            assert is_hom(diag, G, T) and kernel(diag, G, T) == both
            mn = frozenset(G.table[x, y] for x in m1 for y in n1)
            assert (image(diag) == T.set) == (mn == G.set)
for m_, n_ in [(3, 4), (2, 9), (5, 7), (4, 9)]:
    assert gcd(m_, n_) == 1
    pairs = {(x % m_, x % n_) for x in range(m_ * n_)}
    assert len(pairs) == m_ * n_                                               # x -> (x mod m, x mod n) is onto
    assert [x for x in range(0, 3 * m_ * n_) if (x % m_, x % n_) == (0, 0)] == [0, m_ * n_, 2 * m_ * n_]
assert len({(x % 2, x % 4) for x in range(8)}) == 4 < 8                        # not onto when m, n share a factor
done("x.grp.homs.first-isomorphism.13", "(instances only)")

# x.grp.homs.first-isomorphism.14 (instances: n = 3, 4)
for G in [S3, S4]:
    for H in [C2, C3, C4, V4, C6]:
        for f in homs(G, H):
            assert len(image(f)) <= 2
    alt = frozenset(x for x in G.elts if sign(x) == 1)
    abelian_quotients = {n for n in G.normal_subgroups() if G.quotient(n).is_abelian()}
    assert abelian_quotients == {alt, G.set}
done("x.grp.homs.first-isomorphism.14", "(instances only)")

# x.grp.homs.first-isomorphism.15
f = sg  # S3 -> S3: odd permutations to (1 2), even ones to e
assert all(f[f[x]] == f[x] for x in S3.elts)
K, I = kernel(f, S3, S3), image(f)
assert K == {x for x in S3.elts if sign(x) == 1} and I == {S3.e, perm([[1, 2]], 3)}
assert not isomorphic(S3, direct(S3.sub(K), S3.sub(I))) and not S3.is_normal(I)
for G in [S3, C6, V4, C4, D4, C4xC2, Q8, A4]:
    for f in homs(G, G):
        if all(f[f[x]] == f[x] for x in G.elts):
            K, I = kernel(f, G, G), image(f)
            assert K & I == {G.e}
            prods = [G.table[k, i] for k in K for i in I]
            assert len(set(prods)) == len(prods) == len(G)                     # every element is ki in one way
            assert {G.coset(i, K) for i in I} == G.cosets(K)                   # i -> iK is onto G/K
            if G.is_normal(I):
                assert isomorphic(G, direct(G.sub(K), G.sub(I)))
done("x.grp.homs.first-isomorphism.15")

# x.grp.homs.first-isomorphism.16: an instance of each step
for n in range(1, 9):
    for H in [cyclic(n)]:
        for num in range(-5, 6):
            x = Fraction(num, 7)
            assert n * (x / n) == x                                            # x is n times x/n
        assert all(H.power(y, n) == H.e for y in H.elts)                       # y^n = e in a group of order n
done("x.grp.homs.first-isomorphism.16", "(instances only)")

# x.grp.homs.first-isomorphism.17
zz = sp.symbols("z")
assert set(sp.solve(zz ** 2 - 1, zz)) == {1, -1}
assert sp.simplify((sp.exp(sp.I * th / 2)) ** 2 - sp.exp(sp.I * th)) == 0
assert sp.simplify(sp.Abs(sp.exp(sp.I * th / 2))) == 1
for G in SMALL:   # a finite group is not isomorphic to a quotient by a non-trivial normal subgroup
    assert all(len(G.quotient(n)) < len(G) for n in G.normal_subgroups() if len(n) > 1)
# doubling on Q/Z: onto, with kernel the classes of 0 and 1/2
qz = {Fraction(k, 24) for k in range(24)}
assert {(2 * x) % 1 for x in qz} == {Fraction(k, 12) for k in range(12)}
assert {x for x in qz if (2 * x) % 1 == 0} == {Fraction(0), Fraction(1, 2)}
done("x.grp.homs.first-isomorphism.17", "(instances only)")

# x.grp.homs.first-isomorphism.18


def bezout(x, y):
    """(g, u, v) with u x + v y = g = gcd(x, y) >= 0."""
    if y == 0:
        return (abs(x), (1 if x >= 0 else -1), 0)
    g, u, v = bezout(y, x % y)
    return (g, v, u - (x // y) * v)


box = range(-9, 10)
for (aa, bb) in [(1, 1), (2, 3), (2, 2), (0, 3), (4, 6), (6, 4), (-3, 6), (5, 0), (6, 9), (1, 0)]:
    dd = gcd(aa, bb)
    a1, b1 = aa // dd, bb // dd
    g0, uu, vv = bezout(a1, b1)
    assert g0 == 1 and uu * a1 + vv * b1 == 1
    Fm = lambda x, y: (b1 * x - a1 * y, (uu * x + vv * y) % dd)
    # homomorphism (on a box)
    assert all(Fm(x + x2, y + y2) == (Fm(x, y)[0] + Fm(x2, y2)[0], (Fm(x, y)[1] + Fm(x2, y2)[1]) % dd)
               for x in range(-3, 4) for y in range(-3, 4) for x2 in range(-3, 4) for y2 in range(-3, 4))
    # kernel: exactly the multiples of (a, b)
    ker = {(x, y) for x in box for y in box if Fm(x, y) == (0, 0)}
    mult = {(k * aa, k * bb) for k in range(-9, 10) if k * aa in box and k * bb in box}
    assert ker == mult
    # onto: the preimage given in the solution
    for mm in range(-4, 5):
        for cc in range(dd):
            assert Fm(vv * mm + a1 * cc, -uu * mm + b1 * cc) == (mm, cc)
    # the elements of finite order: the cosets of the multiples of (a1, b1); there are d of them
    assert len({Fm(k * a1, k * b1) for k in range(-12, 13)}) == dd
    assert all(Fm(k * a1, k * b1)[0] == 0 for k in range(-12, 13))
assert (lambda x, y: x - y)(1, 1) == 0 and 3 * 2 - 2 * 3 == 0
done("x.grp.homs.first-isomorphism.18", "(instances only)")
