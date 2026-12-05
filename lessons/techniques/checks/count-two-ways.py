"""Checks of the concrete claims in lessons/techniques/count-two-ways.md.

Run from the repository root:
    python3 lessons/techniques/checks/count-two-ways.py
Plain Python; no packages are needed.

Conventions. A permutation of 1..n is stored as a tuple p on 0..n-1 with p[i] the image
of i, and pmul(p, q) is "p after q": the lesson's product pq, composed right to left.
A finite group is a Group(elements, mul, identity). Every count below is made by brute
force (listing elements, subgroups, classes, fixed points); none uses the formulas the
lesson derives, so the script tests the conclusions of those formulas.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, gcd


def done(unit):
    print("ok", unit)


# --- permutations and groups ----------------------------------------------------------
def perm(n, *cycles):
    """The permutation of 1..n with the given cycles (points written from 1)."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


class Group:
    def __init__(self, elements, mul, e, name=""):
        self.el = list(elements)
        self.mul = mul
        self.e = e
        self.name = name
        self._inv = {}
        for g in self.el:
            for h in self.el:
                if mul(g, h) == e:
                    self._inv[g] = h
                    break

    def inv(self, g):
        return self._inv[g]

    def __len__(self):
        return len(self.el)

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def closure(self, gens):
        seen, todo = {self.e}, [self.e]
        while todo:
            g = todo.pop()
            for x in gens:
                h = self.mul(g, x)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        return frozenset(seen)

    def subgroups(self):
        """All subgroups, built by adding one generator at a time to subgroups already found."""
        if not hasattr(self, "_subs"):
            found = {self.closure([]): []}
            todo = list(found)
            while todo:
                A = todo.pop()
                for g in self.el:
                    if g in A:
                        continue
                    gens = found[A] + [g]
                    B = self.closure(gens)
                    if B not in found:
                        found[B] = gens
                        todo.append(B)
            self._subs = set(found)
        return self._subs

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.el for b in self.el)

    def classes(self):
        left, out = set(self.el), []
        while left:
            x = next(iter(left))
            c = {self.mul(self.mul(g, x), self.inv(g)) for g in self.el}
            out.append(frozenset(c))
            left -= c
        return out

    def centraliser(self, x):
        return {g for g in self.el if self.mul(g, x) == self.mul(x, g)}

    def commuting_pairs(self):
        return sum(1 for a in self.el for b in self.el if self.mul(a, b) == self.mul(b, a))


def perm_group(n, gens, name=""):
    e = tuple(range(n))
    G0 = Group([e], pmul, e)
    els = G0.closure(gens)
    return Group(sorted(els), pmul, e, name)


def sym(n):
    return Group(list(permutations(range(n))), pmul, tuple(range(n)), f"S{n}")


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = p[j], length + 1
        s *= (-1) ** (length - 1)
    return s


def alt(n):
    return Group([p for p in permutations(range(n)) if sign(p) == 1], pmul, tuple(range(n)), f"A{n}")


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0, f"C{n}")


def direct(G, H, name=""):
    els = [(a, b) for a in G.el for b in H.el]
    return Group(els, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e), name)


def dihedral(n):
    """D_n of order 2n: (k, j) stands for r^k s^j; s r s = r^{-1}."""
    def mul(x, y):
        k, j = x
        l, i = y
        return ((k + (-1) ** j * l) % n, (j + i) % 2)
    return Group([(k, j) for j in (0, 1) for k in range(n)], mul, (0, 0), f"D{n}")


def dicyclic(m):
    """Dic_m of order 4m: (k, j) stands for a^k x^j, a^{2m} = e, x^2 = a^m, x a x^{-1} = a^{-1}."""
    n = 2 * m
    def mul(x, y):
        k, j = x
        l, i = y
        extra = m if (j == 1 and i == 1) else 0
        return ((k + (-1) ** j * l + extra) % n, (j + i) % 2)
    return Group([(k, j) for j in (0, 1) for k in range(n)], mul, (0, 0), f"Dic{m}")


def affine(p, units):
    """The maps x -> u x + v of Z/p with u in the given subgroup of units."""
    def mul(f, g):  # f after g
        u1, v1 = f
        u2, v2 = g
        return ((u1 * u2) % p, (u1 * v2 + v1) % p)
    return Group([(u, v) for u in units for v in range(p)], mul, (1, 0), f"AGL1({p})")


def is_associative(G):
    return all(G.mul(G.mul(a, b), c) == G.mul(a, G.mul(b, c)) for a in G.el for b in G.el for c in G.el)


def num_fixed(p):
    return sum(1 for i in range(len(p)) if p[i] == i)


# A list of groups, up to isomorphism, of every order below 12.
SMALL = [
    cyclic(1), cyclic(2), cyclic(3), cyclic(4), direct(cyclic(2), cyclic(2), "V4"), cyclic(5),
    cyclic(6), sym(3), cyclic(7), cyclic(8), direct(cyclic(4), cyclic(2), "C4xC2"),
    direct(direct(cyclic(2), cyclic(2)), cyclic(2), "C2^3"), dihedral(4), dicyclic(2),
    cyclic(9), direct(cyclic(3), cyclic(3), "C3xC3"), cyclic(10), dihedral(5), cyclic(11),
]
for G in (dihedral(4), dicyclic(2), dicyclic(3)):
    assert is_associative(G), G.name
assert [len(G) for G in SMALL] == [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11]
assert dicyclic(2).classes().__len__() == 5 and not dicyclic(2).is_abelian()
assert sum(1 for g in dicyclic(2).el if dicyclic(2).order(g) == 4) == 6  # Q8

ORDER12 = [cyclic(12), direct(cyclic(6), cyclic(2), "C6xC2"), alt(4), dihedral(6), dicyclic(3)]


def sylow_subgroups(G, p):
    n = len(G)
    pk = 1
    while n % (pk * p) == 0:
        pk *= p
    return [H for H in G.subgroups() if len(H) == pk]


def elements_of_order(G, d):
    return [g for g in G.el if G.order(g) == d]


S3, S4 = sym(3), sym(4)

# --- Problem 1 ------------------------------------------------------------------------
subs4 = S4.subgroups()
assert len(subs4) == 30
H8 = [H for H in subs4 if len(H) == 8]
K6 = [K for K in subs4 if len(K) == 6]
assert len(H8) == 3 and len(K6) == 4
for H in H8:
    for K in K6:
        prods = {}
        for h in H:
            for k in K:
                prods.setdefault(pmul(h, k), []).append((h, k))
        assert len(prods) == 24 and all(len(v) == 2 for v in prods.values())
        assert len(H & K) == 2
assert len(S4.closure([perm(4, (1, 2, 3, 4)), perm(4, (1, 3))])) == 8
done("Problem 1")

# --- Problem 2 ------------------------------------------------------------------------
fix4 = {}
for p in permutations(range(4)):
    fix4[num_fixed(p)] = fix4.get(num_fixed(p), 0) + 1
assert fix4 == {4: 1, 2: 6, 1: 8, 0: 9}
for n in range(1, 8):
    assert sum(num_fixed(p) for p in permutations(range(n))) == factorial(n)
done("Problem 2")

# --- Problem 3 ------------------------------------------------------------------------
def fp_space(p, n):
    els = list(product(range(p), repeat=n))
    return Group(els, lambda a, b: tuple((x + y) % p for x, y in zip(a, b)), tuple([0] * n), f"C{p}^{n}")


def subspaces_of_size(E, p, k):
    """All subgroups of order p^k of the elementary abelian p-group E, as spans of k elements."""
    out = set()
    for gens in product(E.el, repeat=k):
        S = E.closure(list(gens))
        if len(S) == p ** k:
            out.add(S)
    return out


E = fp_space(2, 3)
pairs = [(u, v) for u in E.el for v in E.el if u != E.e and v != E.e and u != v]
assert len(pairs) == 42
gen = {}
for u, v in pairs:
    gen.setdefault(E.closure([u, v]), []).append((u, v))
assert all(len(L) == 4 for L in gen) and all(len(v) == 6 for v in gen.values())
assert len(gen) == 7 == len(subspaces_of_size(E, 2, 2))
for p in (2, 3):
    E = fp_space(p, 3)
    assert len(subspaces_of_size(E, p, 2)) == p * p + p + 1
    assert (p ** 3 - 1) * (p ** 3 - p) == (p * p + p + 1) * (p * p - 1) * (p * p - p)
done("Problem 3")

# --- eg-orbit-stabiliser: rotations of the cube on its faces --------------------------
# faces 0..5 = +x, -x, +y, -y, +z, -z
rz = (2, 3, 1, 0, 4, 5)   # +x -> +y -> -x -> -y -> +x
rx = (0, 1, 4, 5, 3, 2)   # +y -> +z -> -y -> -z -> +y
cube = perm_group(6, [rz, rx], "cube rotations")
assert len(cube) == 24
orbit = {g[0] for g in cube.el}
stab = [g for g in cube.el if g[0] == 0]
assert len(orbit) == 6 and len(stab) == 4 and len(orbit) * len(stab) == len(cube)
# the stabiliser of the front face also fixes the back face, and is cyclic of order 4
assert all(g[1] == 1 for g in stab) and max(cube.order(g) for g in stab) == 4
# front face = +x; the vertical axis is z, a horizontal axis is y
ry = (4, 5, 2, 3, 1, 0)   # +x -> +z -> -x -> -z -> +x, a quarter turn about the y axis
assert ry in set(cube.el) and cube.order(ry) == 4


def powers(g):
    out, x = [cube.e], g
    while x != cube.e:
        out.append(x)
        x = pmul(x, g)
    return out


# quarter turns about the vertical axis carry the front face to the four side faces in turn
assert [q[0] for q in powers(rz)] == [0, 2, 1, 3] and {q[0] for q in powers(rz)} == {0, 1, 2, 3}
# quarter turns about a horizontal axis carry it to the top (+z) and the bottom (-z)
assert {4, 5} <= {q[0] for q in powers(ry)}
# the rotations fixing the front face are the four rotations about the front-back axis
assert set(stab) == set(powers(rx)) and len(powers(rx)) == 4
done("tech.count-two-ways.eg-orbit-stabiliser")

# --- eg-orbit-counting: S_3 on ordered pairs ------------------------------------------
X = [(i, j) for i in range(3) for j in range(3)]
fixcounts = {}
for s in S3.el:
    f = sum(1 for (i, j) in X if (s[i], s[j]) == (i, j))
    fixcounts.setdefault(f, 0)
    fixcounts[f] += 1
    if s == S3.e:
        assert f == 9
    elif num_fixed(s) == 1:  # a transposition
        c = next(i for i in range(3) if s[i] == i)
        assert f == 1 and all((s[i], s[j]) != (i, j) or (i, j) == (c, c) for (i, j) in X)
    else:
        assert f == 0
total = sum(f * m for f, m in fixcounts.items())
orbits = {frozenset((s[i], s[j]) for s in S3.el) for (i, j) in X}
assert total == 12 and len(orbits) == 2 and total == len(S3) * len(orbits)
done("tech.count-two-ways.eg-orbit-counting")

# --- eg-totient-sum -------------------------------------------------------------------
def phi(d):
    return sum(1 for k in range(1, d + 1) if gcd(k, d) == 1)


for n in range(1, 301):
    assert sum(phi(d) for d in range(1, n + 1) if n % d == 0) == n
for n in range(1, 61):
    C = cyclic(n)
    for d in range(1, n + 1):
        cnt = sum(1 for g in C.el if C.order(g) == d)
        assert cnt == (phi(d) if n % d == 0 else 0)
assert [phi(d) for d in (1, 2, 3, 4, 6, 12)] == [1, 1, 2, 2, 2, 4]
done("tech.count-two-ways.eg-totient-sum (instances)")

# --- eg-commuting-probability ---------------------------------------------------------
COMMUTE_LIST = [sym(3), dihedral(4), dicyclic(2), dihedral(5), alt(4), dihedral(6), dicyclic(3),
                affine(7, [1, 2, 4]), dihedral(7), dihedral(8), dicyclic(4), sym(4), dihedral(9),
                dihedral(10), dicyclic(5), dihedral(12), direct(cyclic(4), cyclic(2)), cyclic(6)]
equality = []
for G in COMMUTE_LIST:
    k = len(G.classes())
    P = G.commuting_pairs()
    assert P == k * len(G)
    assert P == sum(len(G.centraliser(x)) for x in G.el)
    if not G.is_abelian():
        assert Fraction(P, len(G) ** 2) <= Fraction(5, 8)
        if Fraction(P, len(G) ** 2) == Fraction(5, 8):
            equality.append(G.name)
assert sorted(equality) == ["D4", "Dic2"]  # Dic2 is Q8
assert len(dihedral(4).classes()) == 5 and len(dicyclic(2).classes()) == 5
NONAB = sum(1 for G in COMMUTE_LIST if not G.is_abelian())
done(f"tech.count-two-ways.eg-commuting-probability (instances: {len(COMMUTE_LIST)} groups, {NONAB} not abelian)")


# --- eg-sylow-count-in-gl2 ------------------------------------------------------------
def gl2(p):
    els = [(a, b, c, d) for a, b, c, d in product(range(p), repeat=4) if (a * d - b * c) % p]
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)
    return Group(els, mul, (1, 0, 0, 1), f"GL2(F{p})")


for p in (2, 3, 5):
    G = gl2(p)
    assert len(G) == (p * p - 1) * (p * p - p) == p * (p - 1) ** 2 * (p + 1)
    ordp = elements_of_order(G, p)
    assert len(ordp) == p * p - 1
    nil = [(a, b, c, d) for a, b, c, d in product(range(p), repeat=4)
           if ((a * a + b * c) % p, (a * b + b * d) % p, (c * a + d * c) % p, (c * b + d * d) % p) == (0, 0, 0, 0)]
    assert len(nil) == p * p
    # by Cayley-Hamilton, N^2 = 0 exactly when trace N = 0 and det N = 0
    assert sorted(nil) == sorted((a, b, c, d) for a, b, c, d in product(range(p), repeat=4)
                                 if (a + d) % p == 0 and (a * d - b * c) % p == 0)
    # the count of a^2 + bc = 0: (p - 1) p with b != 0, and p with b = 0
    assert sum(1 for a, b, c in product(range(p), repeat=3) if b and (a * a + b * c) % p == 0) == (p - 1) * p
    assert sum(1 for a, c in product(range(p), repeat=2) if (a * a) % p == 0) == p
    # A has order p exactly when A - I is a non-zero N with N^2 = 0
    assert sorted(ordp) == sorted(((a + 1) % p, b, c, (d + 1) % p) for a, b, c, d in nil if (a, b, c, d) != (0, 0, 0, 0))
    syl = {G.closure([A]) for A in ordp}
    assert len(syl) == p + 1 and all(len(S) == p for S in syl)
    assert len(syl) % p == 1 % p
    # the upper unitriangular matrices form one of them, and the others are its conjugates
    U = frozenset((1, b, 0, 1) for b in range(p))
    assert U in syl
    assert {frozenset(G.mul(G.mul(g, u), G.inv(g)) for u in U) for g in G.el} == syl
done("tech.count-two-ways.eg-sylow-count-in-gl2 (instances p = 2, 3, 5)")


# --- false-double-coset-size ----------------------------------------------------------
def double_coset(G, H, g, K):
    return {G.mul(G.mul(h, g), k) for h in H for k in K}


H = S3.closure([perm(3, (1, 2))])
g = perm(3, (1, 3))
D = double_coset(S3, H, g, H)
assert D == {perm(3, (1, 3)), perm(3, (1, 3, 2)), perm(3, (1, 2, 3)), perm(3, (2, 3))}
assert pmul(perm(3, (1, 2)), perm(3, (1, 3))) == perm(3, (1, 3, 2))
assert pmul(perm(3, (1, 3)), perm(3, (1, 2))) == perm(3, (1, 2, 3))
assert Fraction(len(H) * len(H), len(H & H)) == 2 and len(D) == 4
conj = {pmul(pmul(g, k), pinv(g)) for k in H}
assert conj == set(S3.closure([perm(3, (2, 3))])) and len(H & conj) == 1
for G in (S3, S4):
    subs = list(G.subgroups())
    for A in subs:
        for B in subs:
            for x in G.el:
                xBx = frozenset(G.mul(G.mul(x, b), G.inv(x)) for b in B)
                assert len(double_coset(G, A, x, B)) * len(A & xBx) == len(A) * len(B)
for G in SMALL + [ORDER12[0], ORDER12[1]]:
    if G.is_abelian():
        subs = list(G.subgroups())
        for A in subs:
            for B in subs:
                for x in G.el:
                    assert len(double_coset(G, A, x, B)) * len(A & B) == len(A) * len(B)
assert all(G.is_abelian() for G in SMALL if len(G) < 6)
done("tech.count-two-ways.false-double-coset-size")


# --- false-sylows-share-no-elements ---------------------------------------------------
def sylow_claim(G, p):
    syl = sylow_subgroups(G, p)
    m = sum(1 for g in syl[0] if G.order(g) == p)
    return len(syl) * m == len(elements_of_order(G, p))


D6 = dihedral(6)
syl2 = sylow_subgroups(D6, 2)
assert len(syl2) == 3 and all(len(P) == 4 for P in syl2)
assert {frozenset(P) for P in syl2} == {frozenset({(0, 0), (3, 0), (j, 1), ((j + 3) % 6, 1)}) for j in range(3)}
assert all(sum(1 for x in P if D6.order(x) == 2) == 3 for P in syl2)
assert len(elements_of_order(D6, 2)) == 7 and not sylow_claim(D6, 2)
assert sum(sum(1 for P in syl2 if x in P) for x in elements_of_order(D6, 2)) == 9
assert all(sum(1 for P in syl2 if x in P) == 3 for x in [(3, 0)])
Dic3 = dicyclic(3)
assert len(sylow_subgroups(Dic3, 2)) == 3 and len(elements_of_order(Dic3, 2)) == 1 and not sylow_claim(Dic3, 2)
for G in SMALL:
    for p in (2, 3, 5, 7, 11):
        if len(G) % p == 0:
            assert sylow_claim(G, p), (G.name, p)
done("tech.count-two-ways.false-sylows-share-no-elements")

# --- false-average-over-classes -------------------------------------------------------
reps = [next(iter(c)) for c in S3.classes()]
assert len(reps) == 3
assert sorted(num_fixed(r) for r in reps) == [0, 1, 3]
assert Fraction(sum(num_fixed(r) for r in reps), 3) == Fraction(4, 3)
assert Fraction(sum(num_fixed(s) for s in S3.el), 6) == 1
assert all(len(c) == 1 for G in SMALL if G.is_abelian() for c in G.classes())
assert min(len(G) for G in SMALL if not G.is_abelian()) == 6
done("tech.count-two-ways.false-average-over-classes")

# --- Exercise 1 -----------------------------------------------------------------------
def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = p[j], length + 1
        out.append(length)
    return tuple(sorted(out, reverse=True))


assert sum(1 for p in permutations(range(5)) if cycle_type(p) == (2, 2, 1)) == 15 == 5 * 3
done("x.tech.count-two-ways.01")

# --- Exercise 2 -----------------------------------------------------------------------
S5 = sym(5)


def factor_counts(G, A, B):
    counts = {}
    for a in A:
        for b in B:
            counts[G.mul(a, b)] = counts.get(G.mul(a, b), 0) + 1
    return counts


H5 = frozenset(p for p in S5.el if p[4] == 4)
K5 = S5.closure([perm(5, (1, 2, 3, 4, 5))])
assert len(H5) == 24 and len(K5) == 5 and H5 & K5 == {S5.e}
assert all(S5.order(k) == 5 and k[4] != 4 for k in K5 if k != S5.e)
fc = factor_counts(S5, H5, K5)
assert len(fc) == 120 and set(fc.values()) == {1}
A5 = frozenset(alt(5).el)
assert len(A5) == 60 and perm(5, (1, 2)) not in A5
fc = factor_counts(S5, A5, S5.closure([perm(5, (1, 2))]))
assert len(fc) == 120 and set(fc.values()) == {1}
K5b = S5.closure([perm(5, (1, 2), (3, 4))])
assert len(A5 & K5b) == 2 and set(factor_counts(S5, A5, K5b)) == set(A5)
# the general identity |A||B| = |AB| |A cap B|, for all pairs of subgroups of S4
for A in subs4:
    for B in subs4:
        fc = factor_counts(S4, A, B)
        assert set(fc.values()) == {len(A & B)} and len(fc) * len(A & B) == len(A) * len(B)
done("x.tech.count-two-ways.02")

# --- Exercise 3 -----------------------------------------------------------------------
EVEN = [G for G in SMALL + ORDER12 + [sym(4), dihedral(8), dicyclic(4)] if len(G) % 2 == 0]
assert len(EVEN) == 20
for G in EVEN:
    inv_self = [g for g in G.el if G.inv(g) == g]
    assert len(inv_self) % 2 == 0 and len(elements_of_order(G, 2)) == len(inv_self) - 1
    assert len(elements_of_order(G, 2)) % 2 == 1
done("x.tech.count-two-ways.03")

# --- Exercise 4 -----------------------------------------------------------------------
G5 = gl2(5)
assert len(G5) == 480 == 24 * 20
assert sum(1 for (a, b, c, d) in G5.el if c == 0) == 80
done("x.tech.count-two-ways.04")

# --- Exercise 5 -----------------------------------------------------------------------
S6 = list(permutations(range(6)))
t33 = [p for p in S6 if cycle_type(p) == (3, 3)]
assert len(t33) == 40 == 720 // 18
sigma = perm(6, (1, 2, 3), (4, 5, 6))
cent = {p for p in S6 if pmul(p, sigma) == pmul(sigma, p)}
assert len(cent) == 18
gens = [perm(6, (1, 2, 3)), perm(6, (4, 5, 6)), perm(6, (1, 4), (2, 5), (3, 6))]
assert perm_group(6, gens).el and set(perm_group(6, gens).el) == cent
# successive choices: (1 b c) in 5 * 4 ways, then two three-cycles on the other points
built = set()
for b, c in permutations(range(2, 7), 2):
    d, e, f = sorted(set(range(2, 7)) - {b, c})
    built |= {perm(6, (1, b, c), (d, e, f)), perm(6, (1, b, c), (d, f, e))}
assert len(built) == 40 == 5 * 4 * 2 and built == set(t33)
# the fibre over sigma is {g . s0 : g in the centraliser}, s0 = (1, ..., 6)
fibre = [seq for seq in S6 if perm(6, *[tuple(x + 1 for x in seq[:3]), tuple(x + 1 for x in seq[3:])]) == sigma]
assert len(fibre) == 18 and set(fibre) == {tuple(g[i] for i in range(6)) for g in cent}
# each permutation of type (3,3) arises from exactly 18 sequences
counts = {}
for seq in S6:
    a, b, c, d, e, f = (x + 1 for x in seq)
    q = perm(6, (a, b, c), (d, e, f))
    counts[q] = counts.get(q, 0) + 1
assert len(counts) == 40 and set(counts.values()) == {18}
# S_6 sorted by the conjugate sigma pi sigma^-1: 40 batches, each a left coset of the centraliser
byconj = {}
for g in S6:
    byconj.setdefault(pmul(pmul(g, sigma), pinv(g)), set()).add(g)
assert set(byconj) == set(t33) and len(byconj) == 40
for tau, batch in byconj.items():
    g0 = next(iter(batch))
    assert batch == {pmul(g0, z) for z in cent} and len(batch) == 18
assert 720 == 40 * len(cent)
done("x.tech.count-two-ways.05")

# --- Exercise 6 -----------------------------------------------------------------------
for G in ORDER12:
    assert len(G) == 12
    n3 = len(sylow_subgroups(G, 3))
    n2 = len(sylow_subgroups(G, 2))
    o3 = len(elements_of_order(G, 3))
    assert o3 == 2 * n3
    if n3 == 4:
        assert G.name == "A4" and o3 == 8 and n2 == 1
        P = sylow_subgroups(G, 2)[0]
        assert set(P) == {g for g in G.el if G.order(g) != 3}
    else:
        assert n3 == 1
done("x.tech.count-two-ways.06")

# --- Exercise 7 (instances) -----------------------------------------------------------
for G in (S4, dihedral(6), dicyclic(2), alt(5)):
    found = [(a, b) for a in G.el for b in G.el
             if G.mul(G.mul(a, b), G.inv(a)) == G.mul(b, b) and G.mul(G.mul(b, a), G.inv(b)) == G.mul(a, a)]
    assert found == [(G.e, G.e)], G.name
done("x.tech.count-two-ways.07 (instances)")

# --- Exercise 8 -----------------------------------------------------------------------
F21 = affine(7, [1, 2, 4])
assert len(F21) == 21 and not F21.is_abelian() and is_associative(F21)
assert sorted(len(c) for c in F21.classes()) == [1, 3, 3, 7, 7]
assert [(a, b) for a in range(8) for b in range(4) if 3 * a + 7 * b == 20] == [(2, 2)]
done("x.tech.count-two-ways.08")

# --- Exercise 9 -----------------------------------------------------------------------
K = frozenset(p for p in S4.el if p[3] == 3)
assert len(K) == 6
dcs = {frozenset(double_coset(S4, K, g, K)) for g in S4.el}
assert sorted(len(D) for D in dcs) == [6, 18]
for g in S4.el:
    if g not in K:
        gKg = frozenset(pmul(pmul(g, k), pinv(g)) for k in K)
        assert gKg == frozenset(p for p in S4.el if p[g[3]] == g[3])
        assert len(K & gKg) == 2 and 36 // len(K & gKg) == 18
done("x.tech.count-two-ways.09")

# --- Exercise 10 (instances) ----------------------------------------------------------
for n in range(2, 6):
    Sn = sym(n)
    for A in Sn.subgroups():
        if {p[0] for p in A} == set(range(n)):  # transitive
            assert any(num_fixed(p) == 0 for p in A)
            assert sum(num_fixed(p) for p in A) == len(A)
done("x.tech.count-two-ways.10 (instances)")

# --- Exercise 11 ----------------------------------------------------------------------
# corners 0,1,2,3 anticlockwise; D_4 generated by the quarter turn and a diagonal reflection
r = (1, 2, 3, 0)
s = (0, 3, 2, 1)  # reflection in the diagonal through corners 0 and 2
D4 = perm_group(4, [r, s])
assert len(D4) == 8
colourings = list(product((0, 1), repeat=4))


def act(p, col):
    out = [None] * 4
    for i in range(4):
        out[p[i]] = col[i]
    return tuple(out)


fix = {g: sum(1 for c in colourings if act(g, c) == c) for g in D4.el}
quarter = [g for g in D4.el if D4.order(g) == 4]
half = [g for g in D4.el if g == pmul(r, r)]
diag = [g for g in D4.el if D4.order(g) == 2 and num_fixed(g) == 2]
edge = [g for g in D4.el if D4.order(g) == 2 and num_fixed(g) == 0 and g not in half]
assert fix[D4.e] == 16 and len(quarter) == 2 and all(fix[g] == 2 for g in quarter)
assert all(fix[g] == 4 for g in half) and len(diag) == 2 and all(fix[g] == 8 for g in diag)
assert len(edge) == 2 and all(fix[g] == 4 for g in edge)
assert sum(fix.values()) == 48 and 16 + 2 + 2 + 4 + 4 + 4 + 4 + 4 == 40
orbs = {frozenset(act(g, c) for g in D4.el) for c in colourings}
assert len(orbs) == 6 == 48 // 8
done("x.tech.count-two-ways.11")

# --- Exercise 12 (instances) ----------------------------------------------------------
subs_list = list(subs4)
for Hs in subs_list:
    for Ks in subs_list:
        if Ks <= Hs:
            left_K = {frozenset(pmul(g, k) for k in Ks) for g in S4.el}
            left_H = {frozenset(pmul(g, h) for h in Hs) for g in S4.el}
            for C in left_H:
                assert sum(1 for c in left_K if c <= C) == len(Hs) // len(Ks)
            assert len(left_K) == len(left_H) * (len(Hs) // len(Ks))
done("x.tech.count-two-ways.12 (instances)")

# --- Exercise 13 ----------------------------------------------------------------------
for n in range(3, 13):
    G = dihedral(n)
    P = G.commuting_pairs()
    k = len(G.classes())
    if n % 2:
        assert P == n * (n + 3) and k == (n + 3) // 2
    else:
        assert P == n * (n + 6) and k == (n + 6) // 2
    assert P == k * 2 * n
assert [dihedral(n).commuting_pairs() for n in (3, 4, 5, 6)] == [18, 40, 40, 72]
assert [len(dihedral(n).classes()) for n in (3, 4, 5, 6)] == [3, 5, 4, 6]
half_or_more = [n for n in range(3, 61)
                if Fraction(n * (n + 3) if n % 2 else n * (n + 6), 4 * n * n) >= Fraction(1, 2)]
assert half_or_more == [3, 4, 6]
assert [Fraction(n * (n + 3) if n % 2 else n * (n + 6), 4 * n * n) for n in (3, 4, 6)] == \
    [Fraction(1, 2), Fraction(5, 8), Fraction(1, 2)]
done("x.tech.count-two-ways.13 (instances n = 3..12)")

# --- Exercise 14 (instances) ----------------------------------------------------------
LIST14 = SMALL + ORDER12 + [dihedral(7), cyclic(14), cyclic(15), dihedral(8), dicyclic(4),
                            direct(cyclic(4), cyclic(4)), affine(7, [1, 2, 4]), sym(4), cyclic(16)]
for G in LIST14:
    n = len(G)
    hyp = all(sum(1 for g in G.el if d % G.order(g) == 0) <= d
              for d in range(1, n + 1) if n % d == 0)
    cyc = any(G.order(g) == n for g in G.el)
    assert hyp == cyc, G.name
done(f"x.tech.count-two-ways.14 (instances: {len(LIST14)} groups)")

# --- Exercise 15 (instances) ----------------------------------------------------------
for p, n in ((2, 1), (3, 1), (5, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)):
    E = fp_space(p, n)
    lines = {E.closure([x]) for x in E.el if x != E.e}
    hyper = set()
    for gens in product(E.el, repeat=n - 1):
        S = E.closure(list(gens))
        if len(S) == p ** (n - 1):
            hyper.add(S)
    assert len(lines) == len(hyper) == (p ** n - 1) // (p - 1)
done("x.tech.count-two-ways.15 (instances)")

# --- Near techniques ------------------------------------------------------------------
# tetrahedron: rotations = A_4 acting on the 4 faces
A4 = alt(4)
fcols = list(product((0, 1), repeat=4))
fixA = [sum(1 for c in fcols if act(g, c) == c) for g in A4.el]
assert sorted(fixA) == [4] * 11 + [16] and sum(fixA) == 60
assert len({frozenset(act(g, c) for g in A4.el) for c in fcols}) == 5
# a group of order 21 on 11 points: 21 > 11, and 11 - 7b for b = 0, 1 is 11 or 4, not a multiple of 3
assert [11 - 7 * b for b in range(2)] == [11, 4] and all(x % 3 for x in (11, 4))
assert not [(a, b) for a in range(4) for b in range(2) if 3 * a + 7 * b == 11]
# Problem 3 as orbits: GL_2(F_2) acts freely on the 42 generating pairs by change of basis
E = fp_space(2, 3)
pairs = [(u, v) for u in E.el for v in E.el if u != E.e and v != E.e and u != v]
mats = [M for M in product(range(2), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 2]


def rebase(P, M):
    u, v = P
    a, b, c, d = M
    pick = lambda k, x: x if k else E.e
    return (E.mul(pick(a, u), pick(c, v)), E.mul(pick(b, u), pick(d, v)))


assert len(mats) == 6
I2 = (1, 0, 0, 1)
assert all(rebase(P, I2) == P for P in pairs)
assert all(rebase(rebase(P, M), N) == rebase(P, gl2(2).mul(M, N)) for P in pairs for M in mats for N in mats)
assert all(rebase(P, M) != P for P in pairs for M in mats if M != I2)  # free
u0, v0 = pairs[0]
uv = E.mul(u0, v0)
assert {rebase((u0, v0), M) for M in mats} == {(u0, v0), (v0, u0), (u0, uv), (uv, v0), (v0, uv), (uv, u0)}
rorbits = {frozenset(rebase(P, M) for M in mats) for P in pairs}
assert len(rorbits) == 7 == 42 // 6
assert all(len({E.closure(list(P)) for P in O}) == 1 for O in rorbits)
# each orbit is exactly the set of the 6 generating pairs of one subgroup of order 4
assert rorbits == {frozenset(v) for v in gen.values()}
# 11 points, orbits of size 3 and 7: two orbits of size 7 would make 14 > 11
assert 2 * 7 > 11
# a group of order 8 on 5 points: the number of fixed points is odd, so at least 1
assert all(f % 2 == 1 for f in range(6) for m in range(3) for q in range(2) if f + 2 * m + 4 * q == 5)
# left and right inverse: nothing to count; the order of GL_2(F_p)
for p in (2, 3, 5):
    assert len(gl2(p)) == (p * p - 1) * (p * p - p)
done("Near techniques")
