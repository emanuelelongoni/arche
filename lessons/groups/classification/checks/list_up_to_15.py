"""Checks of the concrete claims in 07-list-up-to-15.md.

Run from anywhere: python3 lessons/groups/classification/checks/list_up_to_15.py
Needs sympy only for the presentations (coset enumeration). Every group is built as a
finite set with an explicit multiplication, its axioms are checked in full, and every
invariant is computed from the multiplication alone.
"""
from itertools import permutations, product
from math import gcd

from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup


def done(unit):
    print("ok", unit)


# ----------------------------------------------------------------------------- groups
class Group:
    def __init__(self, name, elements, mul):
        self.name = name
        self.els = list(elements)
        self.index = {x: i for i, x in enumerate(self.els)}
        n = self.n = len(self.els)
        self.t = [[self.index[mul(a, b)] for b in self.els] for a in self.els]
        ids = [i for i in range(n) if all(self.t[i][j] == j for j in range(n))]
        assert len(ids) == 1, name
        self.e = ids[0]
        for i in range(n):
            assert sorted(self.t[i]) == list(range(n)), name
            assert sorted(self.t[j][i] for j in range(n)) == list(range(n)), name
        for a in range(n):
            ta = self.t[a]
            for b in range(n):
                tab = ta[b]
                for c in range(n):
                    assert self.t[tab][c] == ta[self.t[b][c]], name
        self._orders = [self._order(a) for a in range(n)]

    def m(self, *xs):
        out = self.e
        for x in xs:
            out = self.t[out][x]
        return out

    def inv(self, a):
        return next(b for b in range(self.n) if self.t[a][b] == self.e)

    def pw(self, a, k):
        x = self.e
        for _ in range(k % self.order(a)):
            x = self.t[x][a]
        return x

    def _order(self, a):
        k, x = 1, a
        while x != self.e:
            x = self.t[x][a]
            k += 1
        return k

    def order(self, a):
        return self._orders[a]

    def stats(self):
        """Order statistics without the identity: {d: number of elements of order d}, d > 1."""
        s = {}
        for a in range(self.n):
            if a != self.e:
                s[self.order(a)] = s.get(self.order(a), 0) + 1
        return dict(sorted(s.items()))

    def s(self, d):
        """Number of solutions of x^d = e."""
        return sum(1 for a in range(self.n) if d % self.order(a) == 0)

    def exponent_max(self):
        return max(self._orders)

    def abelian(self):
        return all(self.t[a][b] == self.t[b][a] for a in range(self.n) for b in range(self.n))

    def centre(self):
        return [a for a in range(self.n) if all(self.t[a][b] == self.t[b][a] for b in range(self.n))]

    def classes(self):
        seen, out = set(), []
        for a in range(self.n):
            if a in seen:
                continue
            cl = {self.m(g, a, self.inv(g)) for g in range(self.n)}
            seen |= cl
            out.append(frozenset(cl))
        return out

    def class_equation(self):
        return sorted(len(c) for c in self.classes())

    def closure(self, gens):
        sub, frontier = {self.e}, [self.e]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = self.t[x][g]
                if y not in sub:
                    sub.add(y)
                    frontier.append(y)
        return frozenset(sub)

    def subgroups(self):
        found = {frozenset([self.e])}
        frontier = list(found)
        while frontier:
            h = frontier.pop()
            for g in range(self.n):
                if g not in h:
                    k = self.closure(list(h) + [g])
                    if k not in found:
                        found.add(k)
                        frontier.append(k)
        return found

    def subgroup_orders(self):
        return sorted({len(h) for h in self.subgroups()})

    def normal(self, h):
        return all(self.m(g, x, self.inv(g)) in h for g in range(self.n) for x in h)

    def squares(self):
        return {self.m(a, a) for a in range(self.n)}

    def generators(self):
        gens, cur = [], frozenset([self.e])
        for g in sorted(range(self.n), key=lambda a: -self.order(a)):
            if len(cur) == self.n:
                break
            if g not in cur:
                gens.append(g)
                cur = self.closure(gens)
        return gens


def extend(G, H, gens, imgs):
    """The homomorphism G -> H sending gens to imgs, or None if there is none."""
    f = {G.e: H.e}
    frontier = [G.e]
    while frontier:
        x = frontier.pop()
        for g, h in zip(gens, imgs):
            y, fy = G.t[x][g], H.t[f[x]][h]
            if y in f:
                if f[y] != fy:
                    return None
            else:
                f[y] = fy
                frontier.append(y)
    if len(f) != G.n:
        return None
    for a in range(G.n):
        for b in range(G.n):
            if f[G.t[a][b]] != H.t[f[a]][f[b]]:
                return None
    return f


def isomorphic(G, H):
    if G.n != H.n or G.stats() != H.stats():
        return False
    gens = G.generators()
    cands = [[h for h in range(H.n) if H.order(h) == G.order(g)] for g in gens]
    for imgs in product(*cands):
        f = extend(G, H, gens, imgs)
        if f is not None and len(set(f.values())) == H.n:
            return True
    return False


def automorphisms(G):
    gens = G.generators()
    cands = [[h for h in range(G.n) if G.order(h) == G.order(g)] for g in gens]
    auts = []
    for imgs in product(*cands):
        f = extend(G, G, gens, imgs)
        if f is not None and len(set(f.values())) == G.n:
            auts.append(tuple(f[a] for a in range(G.n)))
    return auts


def compose(f, g):  # (f g)(x) = f(g(x))
    return tuple(f[g[i]] for i in range(len(g)))


def group_of_maps(name, maps):
    return Group(name, maps, compose)


def cyclic(n):
    return Group(f"C{n}", range(n), lambda a, b: (a + b) % n)


def direct(G, H, name=None):
    return Group(name or f"{G.name}x{H.name}", product(range(G.n), range(H.n)),
                 lambda a, b: (G.t[a[0]][b[0]], H.t[a[1]][b[1]]))


def dihedral(n):
    """D_n of order 2n: r^i s^j, s r s^-1 = r^-1."""
    def mul(x, y):
        (i, j), (k, l) = x, y
        return ((i + (k if j == 0 else -k)) % n, (j + l) % 2)
    return Group(f"D{n}", product(range(n), range(2)), mul)


def dicyclic(n):
    """Dic_n of order 4n: a^i b^j, a^(2n) = e, b^2 = a^n, b a b^-1 = a^-1. Dic_2 = Q_8."""
    def mul(x, y):
        (i, j), (k, l) = x, y
        if j == 0:
            return ((i + k) % (2 * n), l)
        if l == 0:
            return ((i - k) % (2 * n), 1)
        return ((i - k + n) % (2 * n), 0)
    return Group(f"Dic{n}", product(range(2 * n), range(2)), mul)


def pcomp(s, t):  # (s t)(i) = s(t(i)), right to left as in the lesson
    return tuple(s[t[i]] for i in range(len(t)))


def perm_group(name, gens):
    idp = tuple(range(len(gens[0])))
    els, frontier = {idp}, [idp]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = pcomp(g, x)
            if y not in els:
                els.add(y)
                frontier.append(y)
    return Group(name, sorted(els), pcomp)


def cyc(n, *cycles):
    """Permutation of 0..n-1 from cycles written 1-based, as in the lesson."""
    p = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a - 1] = b - 1
    return tuple(p)


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        s *= (-1) ** (length - 1)
    return s


A4 = Group("A4", [p for p in permutations(range(4)) if sign(p) == 1], pcomp)
C = {n: cyclic(n) for n in range(1, 17)}
V4 = direct(C[2], C[2], "V4")
D = {n: dihedral(n) for n in (3, 4, 5, 6, 7)}
Q8 = dicyclic(2)
Dic3 = dicyclic(3)

LIST = [
    (1, "1", C[1]), (2, "C2", C[2]), (3, "C3", C[3]),
    (4, "C4", C[4]), (4, "V4", V4),
    (5, "C5", C[5]),
    (6, "C6", C[6]), (6, "S3", D[3]),
    (7, "C7", C[7]),
    (8, "C8", C[8]), (8, "C4xC2", direct(C[4], C[2])), (8, "C2^3", direct(V4, C[2])),
    (8, "D4", D[4]), (8, "Q8", Q8),
    (9, "C9", C[9]), (9, "C3xC3", direct(C[3], C[3])),
    (10, "C10", C[10]), (10, "D5", D[5]),
    (11, "C11", C[11]),
    (12, "C12", C[12]), (12, "C6xC2", direct(C[6], C[2])), (12, "A4", A4),
    (12, "D6", D[6]), (12, "Dic3", Dic3),
    (13, "C13", C[13]),
    (14, "C14", C[14]), (14, "D7", D[7]),
    (15, "C15", C[15]),
]
G = {name: grp for _, name, grp in LIST}

# --- grp.classification.order-up-to-15 ----------------------------------------------
assert len(LIST) == 28
for n, name, grp in LIST:
    assert grp.n == n, name
counts = [sum(1 for n, _, _ in LIST if n == k) for k in range(1, 16)]
assert counts == [1, 1, 1, 2, 1, 2, 1, 5, 2, 2, 1, 5, 1, 2, 1]
assert sum(counts) == 28
# pairwise non-isomorphic within each order, by brute force (independent of the statistics)
for i, (n, a, ga) in enumerate(LIST):
    for m, b, gb in LIST[i + 1:]:
        if n == m:
            gens = ga.generators()
            cands = [[h for h in range(gb.n) if gb.order(h) == ga.order(g)] for g in gens]
            iso = any(
                (f := extend(ga, gb, gens, imgs)) is not None and len(set(f.values())) == gb.n
                for imgs in product(*cands))
            assert not iso, (a, b)
done("grp.classification.order-up-to-15")

# --- grp.classification.eg-table-up-to-15 -------------------------------------------
TABLE = {
    "1": ({}, 1, [1]),
    "C2": ({2: 1}, 2, None), "C3": ({3: 2}, 3, None),
    "C4": ({2: 1, 4: 2}, 4, None), "V4": ({2: 3}, 4, None),
    "C5": ({5: 4}, 5, None),
    "C6": ({2: 1, 3: 2, 6: 2}, 6, None), "S3": ({2: 3, 3: 2}, 1, [1, 2, 3]),
    "C7": ({7: 6}, 7, None),
    "C8": ({2: 1, 4: 2, 8: 4}, 8, None), "C4xC2": ({2: 3, 4: 4}, 8, None),
    "C2^3": ({2: 7}, 8, None), "D4": ({2: 5, 4: 2}, 2, [1, 1, 2, 2, 2]),
    "Q8": ({2: 1, 4: 6}, 2, [1, 1, 2, 2, 2]),
    "C9": ({3: 2, 9: 6}, 9, None), "C3xC3": ({3: 8}, 9, None),
    "C10": ({2: 1, 5: 4, 10: 4}, 10, None), "D5": ({2: 5, 5: 4}, 1, [1, 2, 2, 5]),
    "C11": ({11: 10}, 11, None),
    "C12": ({2: 1, 3: 2, 4: 2, 6: 2, 12: 4}, 12, None),
    "C6xC2": ({2: 3, 3: 2, 6: 6}, 12, None),
    "A4": ({2: 3, 3: 8}, 1, [1, 3, 4, 4]),
    "D6": ({2: 7, 3: 2, 6: 2}, 2, [1, 1, 2, 2, 3, 3]),
    "Dic3": ({2: 1, 3: 2, 4: 6, 6: 2}, 2, [1, 1, 2, 2, 3, 3]),
    "C13": ({13: 12}, 13, None),
    "C14": ({2: 1, 7: 6, 14: 6}, 14, None), "D7": ({2: 7, 7: 6}, 1, [1, 2, 2, 2, 7]),
    "C15": ({3: 2, 5: 4, 15: 8}, 15, None),
}
NONABELIAN = ["S3", "D4", "Q8", "D5", "A4", "D6", "Dic3", "D7"]
for n, name, grp in LIST:
    st, z, ce = TABLE[name]
    assert grp.stats() == st, (name, grp.stats())
    assert len(grp.centre()) == z, name
    assert grp.abelian() == (name not in NONABELIAN), name
    assert grp.class_equation() == (ce if ce is not None else [1] * n), name
# phi(d) elements of order d in C_n
from sympy import totient
for n in range(2, 16):
    assert C[n].stats() == {d: int(totient(d)) for d in range(2, n + 1) if n % d == 0}
# the class equation of D_n, n odd: 1, (n-1)/2 classes of size 2, one of size n;
# n even: 1, 1, (n-2)/2 of size 2, two of size n/2
for n in (3, 5, 7):
    assert D[n].class_equation() == sorted([1] + [2] * ((n - 1) // 2) + [n])
for n in (4, 6):
    assert D[n].class_equation() == sorted([1, 1] + [2] * ((n - 2) // 2) + [n // 2, n // 2])
# in Dic3 and Q8 every element a^i b has square b^2 = a^n, of order 2
for grp, k in ((Q8, 2), (Dic3, 3)):
    b2 = grp.index[(k, 0)]
    for i in range(2 * k):
        x = grp.index[(i, 1)]
        assert grp.m(x, x) == b2 and grp.order(x) == 4
# presentations named in the table give groups of the stated order (coset enumeration)
F, a, b = free_group("a b")
PRES = {
    "S3": [a**3, b**2, b*a*b**-1*a],
    "D4": [a**4, b**2, b*a*b**-1*a],
    "Q8": [a**4, b**2*a**-2, b*a*b**-1*a],
    "D5": [a**5, b**2, b*a*b**-1*a],
    "A4": [a**2, b**3, (a*b)**3],
    "D6": [a**6, b**2, b*a*b**-1*a],
    "Dic3": [a**6, b**2*a**-3, b*a*b**-1*a],
    "D7": [a**7, b**2, b*a*b**-1*a],
}
for name, rels in PRES.items():
    assert FpGroup(F, rels).order() == G[name].n, name
done("grp.classification.eg-table-up-to-15")

# --- grp.classification.order-statistics (definition): s_d sums the counts over divisors
for _, name, grp in LIST:
    st = grp.stats()
    for d in range(1, 17):
        assert grp.s(d) == 1 + sum(c for k, c in st.items() if d % k == 0)
done("grp.classification.order-statistics")

# --- grp.classification.solutions-of-x-to-the-d-in-abelian ---------------------------
for _, name, grp in LIST:
    if grp.abelian():
        for d in range(1, 16):
            sol = frozenset(x for x in range(grp.n) if d % grp.order(x) == 0)
            assert grp.closure(list(sol)) == sol
            assert grp.n % len(sol) == 0
done("grp.classification.solutions-of-x-to-the-d-in-abelian")

# --- grp.classification.order-statistics-complete-up-to-15 and its proofs ------------
for i, (n, a1, g1) in enumerate(LIST):
    for m, b1, g2 in LIST[i + 1:]:
        if n == m:
            assert g1.stats() != g2.stats(), (a1, b1)
done("grp.classification.order-statistics-complete-up-to-15")
done("grp.classification.order-statistics-complete-up-to-15.proof-compare-rows")
# Proof B: a witness d with s_d not dividing n for each non-abelian group but Q8
WIT = {"S3": 2, "D4": 2, "D5": 2, "D6": 2, "D7": 2, "A4": 3, "Dic3": 4}
VALUE = {"S3": 4, "D4": 6, "D5": 6, "D6": 8, "D7": 8, "A4": 9, "Dic3": 8}
for name, d in WIT.items():
    assert G[name].s(d) == VALUE[name] and G[name].n % VALUE[name] != 0, name
assert G["A4"].s(2) == 4 and 12 % 4 == 0
assert [G["Dic3"].s(d) for d in (2, 3)] == [2, 3]
assert [Q8.s(d) for d in (1, 2, 4)] == [1, 2, 8]
assert all(8 % Q8.s(d) == 0 for d in range(1, 17))
assert [G[x].s(2) for x in ("C8", "C4xC2", "C2^3")] == [2, 4, 8] and G["C8"].s(4) == 4
# abelian against abelian: the largest order of an element differs
for names in (("C4", "V4"), ("C8", "C4xC2", "C2^3"), ("C9", "C3xC3"), ("C12", "C6xC2")):
    vals = [G[x].exponent_max() for x in names]
    assert len(set(vals)) == len(vals), names
# non-abelian against non-abelian: involutions
assert (D[4].s(2) - 1, Q8.s(2) - 1) == (5, 1)
assert [G[x].stats().get(2, 0) for x in ("A4", "D6", "Dic3")] == [3, 7, 1]
# C2 x Q8 passes every divisibility test
C2Q8 = direct(C[2], Q8, "C2xQ8")
assert all(16 % C2Q8.s(d) == 0 for d in range(1, 33))
done("grp.classification.order-statistics-complete-up-to-15.proof-abelian-subgroup-test")

# --- grp.classification.pair-two-identifications -------------------------------------
eight = [x for n, x, _ in LIST if n == 8]
inv = {x: G[x].stats().get(2, 0) for x in eight}
assert inv == {"C8": 1, "C4xC2": 3, "C2^3": 7, "D4": 5, "Q8": 1}
assert [x for x in eight if inv[x] == 1 and G[x].exponent_max() < 8] == ["Q8"]
twelve = [x for n, x, _ in LIST if n == 12]
assert [x for x in twelve if G[x].class_equation() == [1, 3, 4, 4]] == ["A4"]
assert [len(G[x].centre()) for x in twelve] == [12, 12, 1, 2, 2]
done("grp.classification.pair-two-identifications")

# --- grp.classification.eg-recognise-from-order-statistics ---------------------------
assert [x for x in twelve if G[x].stats().get(2, 0) == 3 and G[x].stats().get(3, 0) == 8] == ["A4"]
assert [len([h for h in G[x].subgroups() if len(h) == 3]) for x in twelve] == [1, 1, 4, 1, 1]
assert [G[x].stats().get(3, 0) for x in twelve] == [2, 2, 8, 2, 2]
done("grp.classification.eg-recognise-from-order-statistics")

# --- grp.classification.eg-recognise-from-class-equation -----------------------------
assert [x for n, x, _ in LIST if G[x].class_equation() == [1, 2, 2, 5]] == ["D5"]
assert [x for n, x, _ in LIST if G[x].class_equation() == [1, 1, 2, 2, 3, 3]] == ["D6", "Dic3"]
for name, kind in (("D6", 2), ("Dic3", 4)):
    big = [c for c in G[name].classes() if len(c) == 3]
    assert len(big) == 2 and all(G[name].order(x) == kind for c in big for x in c)
sums = {1 + sum(c) for k in range(4) for c in __import__("itertools").combinations([3, 4, 4], k)}
assert sorted(x for x in sums if 12 % x == 0) == [1, 4, 12]
assert [x for x in twelve if any(len(h) == 6 for h in G[x].subgroups())] == ["C12", "C6xC2", "D6", "Dic3"]
done("grp.classification.eg-recognise-from-class-equation")

# --- grp.classification.eg-recognise-from-presentation -------------------------------
F2, x, y = free_group("x y")
assert FpGroup(F, [a**2, b**2, (a*b)**5]).order() == 10
assert FpGroup(F2, [x**2, y**3, (x*y)**3]).order() == 12
# the maps of the example: D5 on the corners 0..4 of a pentagon
rho = (1, 2, 3, 4, 0)                   # x -> x + 1
s5 = (0, 4, 3, 2, 1)                    # x -> -x
D5p = perm_group("D5p", [rho, s5])
assert D5p.n == 10 and isomorphic(D5p, D[5])
A_, B_ = s5, pcomp(s5, rho)             # a -> s, b -> s rho
idp = tuple(range(5))
assert pcomp(A_, A_) == idp and pcomp(B_, B_) == idp
assert pcomp(A_, B_) == rho
# A4: x -> (1 2)(3 4), y -> (1 2 3); xy = (2 4 3)
X, Y = cyc(4, [1, 2], [3, 4]), cyc(4, [1, 2, 3])
XY = pcomp(X, Y)
assert XY == cyc(4, [2, 4, 3])
e4 = tuple(range(4))
assert pcomp(X, X) == e4 and pcomp(Y, pcomp(Y, Y)) == e4 and pcomp(XY, pcomp(XY, XY)) == e4
assert perm_group("XY", [X, Y]).n == 12
# the hand argument: v = y x y^-1 and w = y^-1 x y commute with x, and y permutes x, v, w
Yi = pcomp(Y, Y)
V = pcomp(Y, pcomp(X, Yi))
W = pcomp(Yi, pcomp(X, Y))
assert pcomp(X, pcomp(V, W)) == e4 and pcomp(X, V) == pcomp(V, X) and W == pcomp(V, X)
assert pcomp(Y, pcomp(V, Yi)) == W and pcomp(Y, pcomp(W, Yi)) == X
done("grp.classification.eg-recognise-from-presentation")

# --- grp.classification.false-class-equation-complete --------------------------------
assert C[4].class_equation() == V4.class_equation() == [1, 1, 1, 1]
assert D[4].class_equation() == Q8.class_equation() and not isomorphic(D[4], Q8)
assert D[6].class_equation() == Dic3.class_equation() and not isomorphic(D[6], Dic3)
done("grp.classification.false-class-equation-complete")

# --- grp.classification.false-more-elements-more-groups ------------------------------
drops = [(k, k + 1) for k in range(1, 15) if counts[k] < counts[k - 1]]
assert drops == [(4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15)]
done("grp.classification.false-more-elements-more-groups")

# --- grp.classification.false-statistics-and-class-equation-complete -----------------
C4C4 = direct(C[4], C[4], "C4xC4")


def c4_by_c4():
    def mul(p, q):
        (i, j), (k, l) = p, q
        return ((i + (k if j % 2 == 0 else -k)) % 4, (j + l) % 4)
    return Group("C4:C4", product(range(4), range(4)), mul)


C4sC4 = c4_by_c4()
for H in (C4C4, C2Q8, C4sC4):
    assert H.n == 16 and H.stats() == {2: 3, 4: 12}
assert C2Q8.class_equation() == C4sC4.class_equation() == [1] * 4 + [2] * 6
assert len(C2Q8.centre()) == len(C4sC4.centre()) == 4
assert [len(H.squares()) for H in (C4C4, C4sC4, C2Q8)] == [4, 3, 2]
assert not isomorphic(C2Q8, C4sC4) and not isomorphic(C4C4, C2Q8)
# in C4 x| C4 the squares of a and b differ; b^2 is central; (a^i b)^2 = b^2
a_, b_ = C4sC4.index[(1, 0)], C4sC4.index[(0, 1)]
assert C4sC4.m(a_, a_) != C4sC4.m(b_, b_)
assert C4sC4.m(b_, b_) in C4sC4.centre() and C4sC4.m(a_, a_) in C4sC4.centre()
for i in range(4):
    z = C4sC4.index[(i, 1)]
    assert C4sC4.m(z, z) == C4sC4.m(b_, b_)
# the general argument: non-abelian of order 16 with centre of order 4 has class sizes 1 and 2
done("grp.classification.false-statistics-and-class-equation-complete")

# --- grp.classification.pair-two-identifications, the answer at order 16 --------------
# Q16 = Dic_4: not cyclic, one element of order 2, order statistics 2:1, 4:10, 8:4
Q16 = dicyclic(4)
assert Q16.n == 16 and Q16.stats() == {2: 1, 4: 10, 8: 4} and Q16.exponent_max() < 16
# "three of order 2 and twelve of order 4" holds in C4 x C4, C2 x Q8 and C4 x| C4 (asserted above)
assert C4C4.abelian() and not C2Q8.abelian() and not C4sC4.abelian()
done("grp.classification.pair-two-identifications (order 16)")

# --- grp.classification.false-relations-hold-so-isomorphic ---------------------------
for n in range(3, 9):
    Dn = dihedral(n)
    s_, sr = Dn.index[(0, 1)], Dn.index[(1, 1)]
    assert Dn.order(s_) == 2 and Dn.order(sr) == 2 and Dn.order(Dn.m(s_, sr)) == n
    assert Dn.closure([s_, sr]) == frozenset(range(Dn.n))
assert V4.stats() == {2: 3}
done("grp.classification.false-relations-hold-so-isomorphic")

# =============================================================================== exercises
X15 = "x.grp.classification.list-up-to-15."

# 01: name the group from data
assert [x for n, x, _ in LIST if n == 10 and G[x].stats().get(2, 0) == 5] == ["D5"]
assert [x for n, x, _ in LIST if n == 8 and G[x].stats().get(2, 0) == 5] == ["D4"]
assert [x for x in twelve if G[x].stats().get(2, 0) == 1 and 12 not in G[x].stats()] == ["Dic3"]
assert [x for n, x, _ in LIST if n == 14 and len(G[x].centre()) == 1] == ["D7"]
done(X15 + "01")

# 02: abelian and cyclic groups on the list
assert sum(1 for _, x, g in LIST if g.abelian()) == 20
assert sum(1 for _, x, g in LIST if g.exponent_max() == g.n) == 15
assert len(NONABELIAN) == 8
done(X15 + "02")

# 03: the table fragment: a^2 = b^2 = c != e, c^2 = e, ab != ba
def fragment(H):
    return [(p, q) for p in range(H.n) for q in range(H.n)
            if H.m(p, p) == H.m(q, q) != H.e and H.m(p, p, p, p) == H.e and H.m(p, q) != H.m(q, p)]


assert fragment(Q8) and not fragment(D[4])
assert all(not fragment(G[x]) for x in eight if x != "Q8")
r4 = D[4].index[(1, 0)]
assert [z for z in range(8) if D[4].order(z) == 4] == sorted([r4, D[4].pw(r4, 3)])
done(X15 + "03")

# 04: fill-step, Proof B for Dic3 and A4
assert Dic3.s(4) == 8 and A4.s(3) == 9
# marking: exactly the d with 4 | d and 3 not dividing d fill the step, all with s_d = 8
for d in range(1, 49):
    fills = 12 % Dic3.s(d) != 0
    assert fills == (d % 4 == 0 and d % 3 != 0), d
    if fills:
        assert Dic3.s(d) == 8
done(X15 + "04")

# 05: groups with exactly 4 or 5 conjugacy classes
k4 = [x for _, x, g in LIST if len(g.classes()) == 4]
k5 = [x for _, x, g in LIST if len(g.classes()) == 5]
assert k4 == ["C4", "V4", "D5", "A4"] and k5 == ["C5", "D4", "Q8", "D7"]
done(X15 + "05")

# 06: two presentations; (a) is <x, y | x^4 = e, x^2 = y^2 = (xy)^2>
P6a = [a**4, a**2 * b**-2, a**2 * ((a*b)**2)**-1]
assert FpGroup(F, P6a).order() == 8
# y x y^-1 = x^-1 holds in it: adding that relator does not shrink the group
assert FpGroup(F, P6a + [b*a*b**-1*a]).order() == 8
# y^4 = e holds in it (so y^-1 = y^3 and every element is a positive word)
assert FpGroup(F, P6a + [b**4]).order() == 8
# the quaternion images: i^4 = 1, i^2 = j^2 = (ij)^2 = -1, with i, j as a, b in Q8
qi, qj = Q8.index[(1, 0)], Q8.index[(0, 1)]
assert Q8.pw(qi, 4) == Q8.e and Q8.m(qi, qi) == Q8.m(qj, qj) == Q8.pw(Q8.m(qi, qj), 2) != Q8.e
assert Q8.closure([qi, qj]) == frozenset(range(8))
assert FpGroup(F, [a**2, b**2, (a*b)**6]).order() == 12
r6, s6 = D[6].index[(1, 0)], D[6].index[(0, 1)]
sr6 = D[6].m(s6, r6)
assert D[6].order(sr6) == 2 and D[6].m(s6, sr6) == r6
done(X15 + "06")


# 07 and 08: automorphism groups and inner automorphism groups
def identify(H):
    hits = [x for n, x, g in LIST if g.n == H.n and g.stats() == H.stats()]
    assert len(hits) == 1
    assert isomorphic(H, G[hits[0]])
    return hits[0]


def inner(H):
    return list({tuple(H.m(g, z, H.inv(g)) for z in range(H.n)) for g in range(H.n)})


assert identify(group_of_maps("AutV4", automorphisms(V4))) == "S3"
assert identify(group_of_maps("AutC15", automorphisms(C[15]))) == "C4xC2"
assert identify(group_of_maps("InnQ8", inner(Q8))) == "V4"
assert identify(group_of_maps("InnD6", inner(D[6]))) == "S3"
units15 = [u for u in range(1, 15) if gcd(u, 15) == 1]
assert len(units15) == 8 and [pow(2, k, 15) for k in range(1, 5)] == [2, 4, 8, 1]
assert 14 not in {1, 2, 4, 8}
done(X15 + "07")
AutS3 = group_of_maps("AutS3", automorphisms(D[3]))
AutD4 = group_of_maps("AutD4", automorphisms(D[4]))
assert AutS3.n == 6 and identify(AutS3) == "S3" and len(inner(D[3])) == 6
assert AutD4.n == 8 and identify(AutD4) == "D4" and len(inner(D[4])) == 4
# the automorphism phi: r -> r, s -> r s has order 4 in Aut(D4)
s4 = D[4].index[(0, 1)]
phi = extend(D[4], D[4], [r4, s4], [r4, D[4].m(r4, s4)])
phi = tuple(phi[z] for z in range(8))
idm = tuple(range(8))
assert compose(phi, compose(phi, phi)) != idm and compose(phi, compose(phi, compose(phi, phi))) == idm
done(X15 + "08")

# 09: true-false battery
assert all(g.abelian() for n, _, g in LIST if n % 2 == 1)
assert all((g.n // len(g.centre())) % 2 == 0 for _, x, g in LIST if x in NONABELIAN)
fails = [x for _, x, g in LIST if any(g.n % d == 0 and d not in g.subgroup_orders()
                                       for d in range(1, g.n + 1))]
assert fails == ["A4"]
one_inv = [x for _, x, g in LIST if g.stats().get(2, 0) == 1]
assert one_inv == ["C2", "C4", "C6", "C8", "Q8", "C10", "C12", "Dic3", "C14"]
done(X15 + "09")


# 10: example hunt
def splits(H):
    """H = N x| K with N normal, N and K non-trivial, N cap K = e, |N||K| = |H|."""
    subs = [h for h in H.subgroups() if 1 < len(h) < H.n]
    return any(H.normal(N) and len(N) * len(K) == H.n and N & K == {H.e} for N in subs for K in subs)


assert [x for _, x, g in LIST if x in NONABELIAN and len(g.centre()) == 1][0] == "S3"
assert min(g.n for _, x, g in LIST if x in NONABELIAN and len(g.centre()) > 1) == 8
assert [x for _, x, g in LIST if g.n <= 8 and g.exponent_max() < g.n and not splits(g)] == ["Q8"]
assert not any(6 in g.stats() and len(g.centre()) == 1 for _, _, g in LIST)
assert [x for _, x, g in LIST if 6 in g.stats()] == ["C6", "C12", "C6xC2", "D6", "Dic3"]
done(X15 + "10")

# 11: find-flaw: C6 x C2 has three involutions
assert [x for x in twelve if G[x].stats().get(2, 0) == 3] == ["C6xC2", "A4"]
done(X15 + "11")

# 12: order-lines: eight elements of order 3 in a group of order 12
assert A4.stats()[3] == 8 and len([h for h in A4.subgroups() if len(h) == 3]) == 4
done(X15 + "12")


# 13: direct products of two non-trivial subgroups
def internal_direct(H):
    subs = [h for h in H.subgroups() if 1 < len(h) < H.n and H.normal(h)]
    return any(len(N) * len(K) == H.n and N & K == {H.e} for N in subs for K in subs)


dp = [x for _, x, g in LIST if internal_direct(g)]
assert dp == ["V4", "C6", "C4xC2", "C2^3", "C3xC3", "C10", "C12", "C6xC2", "D6", "C14", "C15"]
assert [x for x in dp if x in NONABELIAN] == ["D6"]
# D4: every subgroup of order 4 contains r^2; Q8: every non-trivial subgroup contains -1
r2 = D[4].pw(r4, 2)
assert all(r2 in h for h in D[4].subgroups() if len(h) == 4)
assert len(D[4].centre()) == 2 and r2 in D[4].centre()
m1 = Q8.index[(2, 0)]
assert all(m1 in h for h in Q8.subgroups() if len(h) > 1)
# D6 = <r^2, s> x <r^3>
H6 = D[6].closure([D[6].pw(r6, 2), s6])
K6 = D[6].closure([D[6].pw(r6, 3)])
assert len(H6) == 6 and len(K6) == 2 and D[6].normal(H6) and D[6].normal(K6) and H6 & K6 == {D[6].e}
r6c = D[6].pw(r6, 3)
assert r6c in D[6].centre() and r6c not in H6
assert len({D[6].m(h, k) for h in H6 for k in K6}) == 12          # HK = D6
H6g = Group("H6", sorted(H6), D[6].m)
assert isomorphic(H6g, D[3]) and isomorphic(D[6], direct(D[3], C[2]))   # D6 = S3 x C2
# (a) D4: the one normal subgroup of order 2 is <r^2>, and K of order 4 contains r^2
norm2 = lambda H: [h for h in H.subgroups() if len(h) == 2 and H.normal(h)]
assert norm2(D[4]) == [frozenset({D[4].e, r2})]
# a normal subgroup of order 2 is central, in every group of the list
for _, x, g in LIST:
    assert all(h <= set(g.centre()) for h in norm2(g)), x
# (b) S3, D5, D7, A4 have trivial centre, hence no normal subgroup of order 2
for x in ("S3", "D5", "D7", "A4"):
    assert len(G[x].centre()) == 1 and not norm2(G[x]), x
# A4: four subgroups of order 3, none normal
t3 = [h for h in A4.subgroups() if len(h) == 3]
assert len(t3) == 4 and not any(A4.normal(h) for h in t3)
# Dic3: Z = <a^3>; the only subgroup of order 6 is <a>, which contains a^3;
# the elements of order 4 are the a^i b; each subgroup of order 4 is
# {e, a^i b, a^3, a^(i+3) b}, and a (a^i b) a^-1 = a^(i+2) b lies outside it
da, da3 = Dic3.index[(1, 0)], Dic3.index[(3, 0)]
assert set(Dic3.centre()) == {Dic3.e, da3}
six = [h for h in Dic3.subgroups() if len(h) == 6]
assert six == [Dic3.closure([da])] and da3 in six[0]
assert sorted(z for z in range(12) if Dic3.order(z) == 4) == sorted(Dic3.index[(i, 1)] for i in range(6))
fours12 = [h for h in Dic3.subgroups() if len(h) == 4]
assert len(fours12) == 3
for i in range(6):
    z = Dic3.index[(i, 1)]
    cz = Dic3.closure([z])
    assert cz == frozenset({Dic3.e, z, da3, Dic3.index[((i + 3) % 6, 1)]}) and cz in fours12
    conj = Dic3.m(da, z, Dic3.inv(da))
    assert conj == Dic3.index[((i + 2) % 6, 1)] and conj not in cz
assert not any(Dic3.normal(h) for h in fours12)
done(X15 + "13")

# 14: orders at which every group is abelian, or cyclic
ab_orders = [k for k in range(1, 16) if all(g.abelian() for n, _, g in LIST if n == k)]
cy_orders = [k for k in range(1, 16) if all(g.exponent_max() == g.n for n, _, g in LIST if n == k)]
assert ab_orders == [1, 2, 3, 4, 5, 7, 9, 11, 13, 15]
assert cy_orders == [1, 2, 3, 5, 7, 11, 13, 15]
assert cy_orders == [k for k in range(1, 16) if gcd(k, int(totient(k))) == 1]
# n = 15: one subgroup of order 3, one of order 5, meeting in e, with |PQ| = 15
P5 = [h for h in C[15].subgroups() if len(h) == 5]
Q3 = [h for h in C[15].subgroups() if len(h) == 3]
assert len(P5) == len(Q3) == 1 and P5[0] & Q3[0] == {C[15].e}
assert len({C[15].m(p, q) for p in P5[0] for q in Q3[0]}) == 15
assert [k for k in range(1, 4) if 3 % k == 0 and k % 5 == 1] == [1]
assert [k for k in range(1, 6) if 5 % k == 0 and k % 3 == 1] == [1]
done(X15 + "14")

# 15: explore order 16
SIXTEEN = {
    "C2xC8": direct(C[2], C[8]), "C2xC4xC2": direct(C[2], direct(C[4], C[2])),
    "C2^4": direct(C[2], direct(V4, C[2])), "C2xD4": direct(C[2], D[4]), "C2xQ8": C2Q8,
    "C4xC4": C4C4, "C4:C4": C4sC4,
}
assert {k: H.stats() for k, H in SIXTEEN.items()} == {
    "C2xC8": {2: 3, 4: 4, 8: 8}, "C2xC4xC2": {2: 7, 4: 8}, "C2^4": {2: 15},
    "C2xD4": {2: 11, 4: 4}, "C2xQ8": {2: 3, 4: 12}, "C4xC4": {2: 3, 4: 12}, "C4:C4": {2: 3, 4: 12}}
names16 = list(SIXTEEN)
for i, p in enumerate(names16):
    for q in names16[i + 1:]:
        assert not isomorphic(SIXTEEN[p], SIXTEEN[q]), (p, q)
assert [len(SIXTEEN[k].squares()) for k in ("C4xC4", "C4:C4", "C2xQ8")] == [4, 3, 2]
# subgroups: the number of subgroups of order 4 and of order 8
sub_counts = {k: {o: sum(1 for h in SIXTEEN[k].subgroups() if len(h) == o) for o in (2, 4, 8)}
              for k in ("C4xC4", "C4:C4", "C2xQ8")}
assert sub_counts == {"C4xC4": {2: 3, 4: 7, 8: 3}, "C4:C4": {2: 3, 4: 7, 8: 3},
                      "C2xQ8": {2: 3, 4: 7, 8: 7}}
# the hand count of (d)
for k, sq_order in (("C4xC4", 4), ("C4:C4", 4), ("C2xQ8", 2)):
    H = SIXTEEN[k]
    invs = [z for z in range(16) if H.order(z) == 2]
    assert len(invs) == 3 and all(z in H.centre() for z in invs)
    assert H.closure(invs) == frozenset(invs) | {H.e}          # one Klein four-group
    fours = [h for h in H.subgroups() if len(h) == 4]
    assert sum(1 for h in fours if any(H.order(z) == 4 for z in h)) == 6   # six cyclic
    S = H.closure(list(H.squares()))
    assert len(S) == sq_order and H.normal(S)
    index2 = [h for h in H.subgroups() if len(h) == 8]
    assert all(S <= h for h in index2)                         # index 2 contains the squares
done(X15 + "15")

# 16: orders at which the class equation is complete
ce_ok = [k for k in range(1, 16)
         if len({tuple(g.class_equation()) for n, _, g in LIST if n == k}) == counts[k - 1]]
assert ce_ok == [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15]
done(X15 + "16")

# the two numbers (involutions, largest element order) separate the groups of each order:
# with the order n in the key, all 28 keys differ (across orders the two numbers alone collide)
pairs = [(n, g.stats().get(2, 0), g.exponent_max()) for n, _, g in LIST]
assert len(set(pairs)) == 28
assert len({p[1:] for p in pairs}) < 28
done("grp.classification.order-statistics-complete-up-to-15.proof-compare-rows (two numbers suffice in each order)")
