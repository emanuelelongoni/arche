"""Checks of the concrete claims in 05-five-groups-of-order-12.md.

Run from the cluster directory: python3 checks/five_groups_order_12.py
Plain Python with sympy (exact complex matrices for the pair, and coset enumeration for
groups given by presentations). Permutations are tuples p with p[i] the image of i (points
numbered from 0 here, from 1 in the lesson) and they compose right to left, as in the
lesson: (p q)(i) = p(q(i)). Each block prints one line naming the unit it checks.
"""
from itertools import product
from math import gcd

import sympy
from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group


# --- a small toolkit ---------------------------------------------------------------
class Group:
    """A finite group given by its elements (hashable) and a product."""

    def __init__(self, elements, mul, name=""):
        self.elements = list(elements)
        self.mul = mul
        self.name = name
        self.e = next(g for g in self.elements if all(mul(g, h) == h for h in self.elements))
        self._inv = {}
        for g in self.elements:
            for h in self.elements:
                if mul(g, h) == self.e:
                    self._inv[g] = h
                    break
        assert len(self._inv) == len(self.elements)

    def __len__(self):
        return len(self.elements)

    def inv(self, g):
        return self._inv[g]

    def conj(self, g, x):
        """g x g^{-1}"""
        return self.mul(self.mul(g, x), self.inv(g))

    def pw(self, g, k):
        k %= self.order(g)
        out = self.e
        for _ in range(k):
            out = self.mul(out, g)
        return out

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x = self.mul(x, g)
            k += 1
        return k

    def stats(self):
        out = {}
        for g in self.elements:
            out[self.order(g)] = out.get(self.order(g), 0) + 1
        return dict(sorted(out.items()))

    def closure(self, gens):
        seen = {self.e}
        frontier = [self.e]
        while frontier:
            new = []
            for g in frontier:
                for s in gens:
                    h = self.mul(g, s)
                    if h not in seen:
                        seen.add(h)
                        new.append(h)
            frontier = new
        return frozenset(seen)

    def subgroups(self):
        """All subgroups: closures of all sets of at most three elements (enough for order at most 24)."""
        subs = set()
        els = self.elements
        for a in els:
            for b in els:
                subs.add(self.closure([a, b]))
        for h in list(subs):
            for c in els:
                subs.add(self.closure(list(h) + [c]))
        return subs

    def is_abelian(self):
        return all(self.mul(g, h) == self.mul(h, g) for g in self.elements for h in self.elements)

    def centre(self):
        return frozenset(z for z in self.elements if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def is_normal(self, h):
        return all(self.conj(g, x) in h for g in self.elements for x in h)

    def derived(self):
        comms = [self.mul(self.mul(g, h), self.mul(self.inv(g), self.inv(h))) for g in self.elements for h in self.elements]
        return self.closure(comms)

    def sub(self, h, name=""):
        return Group(h, self.mul, name)


def quotient(G, N, name=""):
    """G/N as a group of frozensets (cosets)."""
    cosets = {frozenset(G.mul(g, n) for n in N) for g in G.elements}
    rep = {c: next(iter(c)) for c in cosets}

    def mul(c1, c2):
        g = G.mul(rep[c1], rep[c2])
        return next(c for c in cosets if g in c)
    return Group(cosets, mul, name)


def isomorphic(G, H):
    """Brute force: try every image of a generating pair of G (enough for the groups used here)."""
    if len(G) != len(H) or G.stats() != H.stats():
        return False
    els = G.elements
    gens = None
    for a in els:
        for b in els:
            if len(G.closure([a, b])) == len(G):
                gens = (a, b)
                break
        if gens:
            break
    assert gens, G.name
    # express every element of G as a word in gens (breadth first)
    word = {G.e: ()}
    frontier = [G.e]
    while frontier:
        new = []
        for g in frontier:
            for k, s in enumerate(gens):
                h = G.mul(g, s)
                if h not in word:
                    word[h] = word[g] + (k,)
                    new.append(h)
        frontier = new
    for ia in H.elements:
        if H.order(ia) != G.order(gens[0]):
            continue
        for ib in H.elements:
            if H.order(ib) != G.order(gens[1]):
                continue
            img = (ia, ib)
            f = {}
            for g, w in word.items():
                x = H.e
                for k in w:
                    x = H.mul(x, img[k])
                f[g] = x
            if len(set(f.values())) != len(G):
                continue
            if all(f[G.mul(g, h)] == H.mul(f[g], f[h]) for g in els for h in els):
                return True
    return False


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(q)))


def perm(cycles, n):
    """Permutation of 0..n-1 from 1-based cycles."""
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def perm_group(gens, n, name=""):
    e = tuple(range(n))
    seen = {e}
    frontier = [e]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = compose(g, s)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        frontier = new
    return Group(seen, compose, name)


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
        if length % 2 == 0:
            s = -s
    return s


def say(uid, text):
    print(f"{uid}: {text}")


# --- the groups ---------------------------------------------------------------------
# Models in S_7 (lesson 06 uses the same copy of Dic_3).
C12 = perm_group([perm([(1, 2, 3), (4, 5, 6, 7)], 7)], 7, "C12")
C6C2 = perm_group([perm([(1, 2, 3), (4, 5)], 7), perm([(6, 7)], 7)], 7, "C6xC2")
A4 = perm_group([perm([(1, 2, 3)], 4), perm([(1, 2), (3, 4)], 4)], 4, "A4")
r6, s6 = perm([(1, 2, 3, 4, 5, 6)], 6), perm([(2, 6), (3, 5)], 6)  # the hexagon
D6 = perm_group([r6, s6], 6, "D6")
x7, y7 = perm([(1, 2, 3)], 7), perm([(1, 2), (4, 5, 6, 7)], 7)
DIC = perm_group([x7, y7], 7, "Dic3")
FIVE = [C12, C6C2, A4, D6, DIC]

# S_3 x C_4 as pairs (sigma, k), sigma a permutation of 0,1,2 and k mod 4
S3 = perm_group([perm([(1, 2, 3)], 3), perm([(1, 2)], 3)], 3, "S3")
S3C4 = Group([(p, k) for p in S3.elements for k in range(4)],
             lambda u, v: (compose(u[0], v[0]), (u[1] + v[1]) % 4), "S3xC4")
S3C2 = Group([(p, k) for p in S3.elements for k in range(2)],
             lambda u, v: (compose(u[0], v[0]), (u[1] + v[1]) % 2), "S3xC2")

# D_4 and Q_8 for the comparisons with order 8
D4 = perm_group([perm([(1, 2, 3, 4)], 4), perm([(2, 4)], 4)], 4, "D4")
Q8 = perm_group([perm([(1, 2, 3, 4), (5, 6, 7, 8)], 8), perm([(1, 5, 3, 7), (2, 8, 4, 6)], 8)], 8, "Q8")
assert len(D4) == 8 and len(Q8) == 8 and not Q8.is_abelian() and Q8.stats() == {1: 1, 2: 1, 4: 6}

F2, fa, fb = free_group("a b")


def presented_order(rels):
    return FpGroup(F2, rels).order()


def presented_perm_group(rels):
    P, _ = FpGroup(F2, rels)._to_perm_group()
    pts = P.degree
    return perm_group([tuple(g.array_form) for g in P.generators], pts)


# a and b in the S_7 model of Dic_3: a = x^2 y^2, b = y
A7 = DIC.mul(DIC.pw(x7, 2), DIC.pw(y7, 2))
B7 = y7


def dic_word(i, j):
    return DIC.mul(DIC.pw(A7, i), DIC.pw(B7, j))


# --- the pair ------------------------------------------------------------------------
uid = "grp.classification.pair-d6-and-dic3"
# Case 1: the hexagon
a1, b1 = r6, s6
assert D6.order(a1) == 6 and D6.order(b1) == 2 and D6.conj(b1, a1) == D6.pw(a1, 5)
assert len(D6) == 12
inv1 = [g for g in D6.elements if D6.order(g) == 2]
assert len(inv1) == 7
assert all(D6.order(D6.mul(D6.pw(a1, i), b1)) == 2 for i in range(6))
assert [D6.order(D6.pw(a1, i)) for i in range(6)] == [1, 6, 3, 2, 3, 6]
# Case 2: complex matrices
w = sympy.Rational(1, 2) + sympy.sqrt(3) * sympy.I / 2   # e^{i pi/3}
assert sympy.simplify(w**6 - 1) == 0 and sympy.simplify(w**3 + 1) == 0
assert all(sympy.simplify(w**k - 1) != 0 for k in range(1, 6))
am = sympy.Matrix([[w, 0], [0, sympy.conjugate(w)]])
bm = sympy.Matrix([[0, -1], [1, 0]])
I2 = sympy.eye(2)


def simp(M):
    return M.applyfunc(lambda z: sympy.nsimplify(sympy.expand(z)))


assert simp(am**6) == I2 and simp(am**3) == -I2 and simp(bm**2) == -I2
assert simp(bm * am * bm.inv()) == simp(am**5) == simp(am.inv())
mats = [simp(am**i * bm**j) for i in range(6) for j in range(2)]
assert len({tuple(M) for M in mats}) == 12
# closed under products, so a group of order 12
keys = {tuple(M) for M in mats}
assert all(tuple(simp(M * N)) in keys for M in mats for N in mats)
assert all(simp((am**i * bm)**2) == -I2 for i in range(6))
m_orders = []
for M in mats:
    k, P = 1, M
    while simp(P) != I2:
        P, k = simp(P * M), k + 1
    m_orders.append(k)
assert sorted(m_orders) == sorted([1, 2, 3, 3, 6, 6] + [4] * 6)
assert m_orders.count(2) == 1
# every element outside <a> squares to b^2, in both groups
assert all(D6.mul(D6.mul(D6.pw(a1, i), b1), D6.mul(D6.pw(a1, i), b1)) == D6.mul(b1, b1) for i in range(6))
# order 8: D_4 has five involutions, Q_8 one
assert D4.stats()[2] == 5 and Q8.stats()[2] == 1
# instances of the general claim in the answer: in each of the five groups, whenever a has order 6, b inverts a
# and a, b generate, b^2 is e or a^3 (the unit is not marked script: the claim is proved by an argument)
# The check is vacuous in C12 and C6xC2 (nothing inverts an element of order 6) and in A4 (no element of order 6);
# it has content only in D6 and Dic3, as the Check record says.
pairs_in = {}
for G in FIVE:
    pairs_in[G.name] = 0
    for a_ in G.elements:
        if G.order(a_) != 6:
            continue
        for b_ in G.elements:
            if G.conj(b_, a_) == G.inv(a_) and len(G.closure([a_, b_])) == 12:
                assert G.mul(b_, b_) in (G.e, G.pw(a_, 3)), G.name
                pairs_in[G.name] += 1
assert pairs_in["C12"] == pairs_in["C6xC2"] == pairs_in["A4"] == 0
assert pairs_in["D6"] > 0 and pairs_in["Dic3"] > 0
say(uid, "hexagon: 7 involutions; matrices: relations hold, 12 matrices, (a^i b)^2 = -I, 1 involution; D4 5, Q8 1; "
    "instances: b^2 in {e, a^3} in all five groups (vacuous in C12, C6xC2, A4; content in D6, Dic3)")

# --- dic3-two-presentations ----------------------------------------------------------
uid = "grp.classification.dic3-two-presentations"
P1 = [fa**6, fb**2 * fa**-3, fb * fa * fb**-1 * fa**-5]
P2 = [fa**3, fb**4, fb * fa * fb**-1 * fa**-2]   # here a plays x and b plays y
assert presented_order(P1) == 12 and presented_order(P2) == 12
# relations of G_2 in the S_7 model
assert DIC.order(x7) == 3 and DIC.order(y7) == 4 and DIC.conj(y7, x7) == DIC.pw(x7, 2) and len(DIC) == 12
# the substitutions: a = x^2 y^2, b = y satisfy the relations of G_1, and x = a^2
assert DIC.order(A7) == 6 and DIC.pw(A7, 3) == DIC.pw(B7, 2) and DIC.conj(B7, A7) == DIC.pw(A7, 5)
assert DIC.pw(A7, 2) == x7
assert DIC.mul(DIC.pw(A7, 4), DIC.pw(B7, 2)) == A7          # phi(psi(a)) = a^4 b^2 = a
assert DIC.mul(DIC.pw(x7, 2), DIC.pw(y7, 2)) == A7
assert DIC.pw(DIC.mul(DIC.pw(x7, 2), DIC.pw(y7, 2)), 2) == x7   # psi(phi(x)) = (x^2 y^2)^2 = x
# y^2 commutes with x
assert DIC.mul(DIC.pw(y7, 2), x7) == DIC.mul(x7, DIC.pw(y7, 2))
# normal form: the 12 words a^i b^j are distinct
assert len({dic_word(i, j) for i in range(6) for j in range(2)}) == 12
assert len({DIC.mul(DIC.pw(x7, i), DIC.pw(y7, j)) for i in range(3) for j in range(4)}) == 12
# not abelian, one involution a^3, centre {e, a^3}
assert not DIC.is_abelian()
assert [g for g in DIC.elements if DIC.order(g) == 2] == [DIC.pw(A7, 3)]
assert DIC.centre() == frozenset({DIC.e, DIC.pw(A7, 3)})
assert all(DIC.order(dic_word(i, 1)) == 4 and DIC.pw(dic_word(i, 1), 2) == DIC.pw(A7, 3) for i in range(6))
# the model in S_3 x C_4: pairs with sign(sigma) = (-1)^k
M = frozenset(g for g in S3C4.elements if sign(g[0]) == (-1) ** g[1])
X, Y = (perm([(1, 2, 3)], 3), 0), (perm([(1, 2)], 3), 1)
assert len(M) == 12 and S3C4.closure(list(M)) == M and X in M and Y in M
assert S3C4.order(X) == 3 and S3C4.order(Y) == 4 and S3C4.conj(Y, X) == S3C4.pw(X, 2)
assert S3C4.pw(Y, 2) == (S3.e, 2)
assert len({S3C4.mul(S3C4.pw(X, i), S3C4.pw(Y, j)) for i in range(3) for j in range(4)}) == 12
assert S3C4.closure([X, Y]) == M
assert isomorphic(DIC, S3C4.sub(M))
say(uid, "both presentations have order 12; substitutions inverse; normal forms distinct; one involution; centre order 2; S3xC4 model")

uid = "grp.classification.dic3-two-presentations.proof-tietze-and-twist-criterion"
# Part 2: phi(x^i y^j) = a^(2i) b^j = a^(2i+3q) b^j' with j = 2q + j'; the exponents 2i + 3q cover Z/6 once
assert sorted((2 * i + 3 * q) % 6 for i in range(3) for q in range(2)) == list(range(6))
assert {DIC.mul(DIC.pw(A7, 2 * i), DIC.pw(B7, j)) for i in range(3) for j in range(4)} == {dic_word(k, jj) for k in range(6) for jj in range(2)}
say(uid, "instances of the steps: 2i + 3q (i < 3, q < 2) runs over Z/6 once; the images a^(2i) b^j are the twelve a^k b^j'")

# --- order-12-five-distinct and its two proofs --------------------------------------
uid = "grp.classification.order-12-five-distinct"
STATS = {
    "C12": {1: 1, 2: 1, 3: 2, 4: 2, 6: 2, 12: 4},
    "C6xC2": {1: 1, 2: 3, 3: 2, 6: 6},
    "A4": {1: 1, 2: 3, 3: 8},
    "D6": {1: 1, 2: 7, 3: 2, 6: 2},
    "Dic3": {1: 1, 2: 1, 3: 2, 4: 6, 6: 2},
}
for G in FIVE:
    assert len(G) == 12
    assert G.stats() == STATS[G.name], (G.name, G.stats())
assert len({tuple(sorted(s.items())) for s in STATS.values()}) == 5
for G in FIVE:
    for H in FIVE:
        if G is not H:
            assert not isomorphic(G, H)
say(uid, "the five have order 12 and pairwise different order statistics; no two isomorphic")

uid = "grp.classification.order-12-five-distinct.proof-order-statistics"
inv_counts = {G.name: G.stats().get(2, 0) for G in FIVE}
assert inv_counts == {"C12": 1, "C6xC2": 3, "A4": 3, "D6": 7, "Dic3": 1}
assert STATS["C12"][12] == 4 and 12 not in STATS["Dic3"]
assert STATS["C6xC2"][3] == 2 and STATS["A4"][3] == 8
say(uid, "involutions 1,3,3,7,1; C12/Dic3 split by order 12, C6xC2/A4 by order 3")

uid = "grp.classification.order-12-five-distinct.proof-three-questions"
ab = {G.name: G.is_abelian() for G in FIVE}
assert ab == {"C12": True, "C6xC2": True, "A4": False, "D6": False, "Dic3": False}
has4 = {G.name: any(G.order(g) == 4 for g in G.elements) for G in FIVE}
assert has4 == {"C12": True, "C6xC2": False, "A4": False, "D6": False, "Dic3": True}
has12 = {G.name: any(G.order(g) == 12 for g in G.elements) for G in FIVE}
assert has12 == {"C12": True, "C6xC2": False, "A4": False, "D6": False, "Dic3": False}
sub6 = {G.name: sum(1 for h in G.subgroups() if len(h) == 6) for G in FIVE}
assert sub6["A4"] == 0 and sub6["D6"] > 0
assert all(G.order(g) in (1, 2, 3, 6) for G in (C6C2,) for g in G.elements)
say(uid, "abelian: C12, C6xC2; element of order 4: C12, Dic3; subgroup of order 6: D6 yes, A4 no")

# --- examples -------------------------------------------------------------------------
uid = "grp.classification.eg-twist-3-4"
# here fa plays x (order 3) and fb plays y (order 4), as in the lesson
for t in range(6):
    rels = [fa**3, fb**4, fb * fa * fb**-1 * fa**-t]
    n = presented_order(rels)
    assert n == (4 if t % 3 == 0 else 12), (t, n)
    assert (pow(t, 4, 3) == 1) == (t % 3 != 0)
    G = presented_perm_group(rels)
    assert len(G) == n
    if t % 3 == 1:
        assert G.is_abelian() and any(G.order(g) == 12 for g in G.elements)
        assert isomorphic(G, C12)
    if t % 3 == 2:
        assert not G.is_abelian() and isomorphic(G, DIC)
    if t % 3 == 0:
        assert G.is_abelian() and any(G.order(g) == 4 for g in G.elements)
assert pow(2, 3, 3) == 2   # y -> y^3 changes the twist 2 to 2^3 = 2 mod 3
say(uid, "t = 0..5: orders 4,12,12,4,12,12; t=1 gives C12, t=2 gives Dic3, t=0 gives C4")

uid = "grp.classification.eg-five-groups-of-order-12"
TABLE = {
    #        |Z|, Sylow 2 cyclic?, n_3, n_2, subgroups of order 6, all subgroups
    "C12": (12, True, 1, 1, 1),
    "C6xC2": (12, False, 1, 1, 3),
    "A4": (1, False, 4, 1, 0),
    "D6": (2, False, 1, 3, 3),
    "Dic3": (2, True, 1, 3, 1),
}
for G in FIVE:
    subs = G.subgroups()
    syl2 = [h for h in subs if len(h) == 4]
    syl3 = [h for h in subs if len(h) == 3]
    cyc2 = all(any(G.order(g) == 4 for g in h) for h in syl2)
    row = (len(G.centre()), cyc2, len(syl3), len(syl2), sum(1 for h in subs if len(h) == 6))
    assert row == TABLE[G.name], (G.name, row)
# C_6 x C_2 is C_3 x C_2 x C_2
C3C2C2 = Group([(i, j, k) for i in range(3) for j in range(2) for k in range(2)],
               lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1]) % 2, (u[2] + v[2]) % 2))
assert isomorphic(C3C2C2, C6C2)
C3C4 = Group([(i, j) for i in range(3) for j in range(4)], lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1]) % 4))
assert isomorphic(C3C4, C12)
assert isomorphic(D6, S3C2)
# the presentation of A_4: u = (1 2 3), v = (1 2)(3 4), u^3 = v^2 = (uv)^3 = e
u4, v4 = perm([(1, 2, 3)], 4), perm([(1, 2), (3, 4)], 4)
assert A4.order(u4) == 3 and A4.order(v4) == 2 and A4.order(A4.mul(u4, v4)) == 3 and A4.closure([u4, v4]) == frozenset(A4.elements)
assert A4.mul(u4, v4) == perm([(1, 3, 4)], 4)
assert presented_order([fa**3, fb**2, (fa * fb)**3]) == 12
# D_6: the three subgroups of order 4 and the two copies of S_3
r, s = r6, s6
assert {h for h in D6.subgroups() if len(h) == 4} == {frozenset({D6.e, D6.pw(r, 3), D6.mul(D6.pw(r, i), s), D6.mul(D6.pw(r, i + 3), s)}) for i in range(3)}
six = {h for h in D6.subgroups() if len(h) == 6}
assert D6.closure([r]) in six
assert frozenset({D6.e, D6.pw(r, 2), D6.pw(r, 4)} | {D6.mul(D6.pw(r, i), s) for i in (0, 2, 4)}) in six
assert frozenset({D6.e, D6.pw(r, 2), D6.pw(r, 4)} | {D6.mul(D6.pw(r, i), s) for i in (1, 3, 5)}) in six
assert all(D6.conj(r, D6.mul(D6.pw(r, i), s)) == D6.mul(D6.pw(r, i + 2), s) for i in range(6))
assert six == {D6.closure([r]),
               frozenset({D6.e, D6.pw(r, 2), D6.pw(r, 4)} | {D6.mul(D6.pw(r, i), s) for i in (0, 2, 4)}),
               frozenset({D6.e, D6.pw(r, 2), D6.pw(r, 4)} | {D6.mul(D6.pw(r, i), s) for i in (1, 3, 5)})}
assert [g for g in D6.elements if D6.order(g) == 3] and all(g in (D6.pw(r, 2), D6.pw(r, 4)) for g in D6.elements if D6.order(g) == 3)
assert all(D6.mul(D6.mul(D6.pw(r, i), s), D6.pw(r, 3)) == D6.mul(D6.pw(r, 3), D6.mul(D6.pw(r, i), s)) for i in range(6))
# A_4 is not abelian: (1 2 3)(1 2)(3 4) = (1 3 4), (1 2)(3 4)(1 2 3) = (2 4 3)
assert A4.mul(v4, u4) == perm([(2, 4, 3)], 4)
# the S_7 models: (1 2 3)(4 5 6 7) has order 12
assert C12.order(perm([(1, 2, 3), (4, 5, 6, 7)], 7)) == 12
say(uid, "centre, Sylow 2-subgroup, n_3, n_2, subgroups of order 6 for the five; CRT identifications")

uid = "grp.classification.eg-s3-times-c2-is-d6"
rho = (perm([(1, 2, 3)], 3), 1)
sig = (perm([(1, 2)], 3), 0)
assert S3C2.order(rho) == 6 and S3C2.order(sig) == 2
assert S3C2.conj(sig, rho) == S3C2.inv(rho) == S3C2.pw(rho, 5)
powers = {S3C2.pw(rho, k) for k in range(6)}
assert sig not in powers and all(sign(p[0]) == 1 for p in powers)
assert len(powers | {S3C2.mul(p, sig) for p in powers}) == 12
assert S3C2.closure([rho, sig]) == frozenset(S3C2.elements)
assert isomorphic(S3C2, D6) and S3C2.stats() == STATS["D6"]
say(uid, "rho of order 6, sigma of order 2 inverting it, together all 12 elements; S3 x C2 = D6")

uid = "grp.classification.eg-dic3-data"
orders = {(i, j): DIC.order(dic_word(i, j)) for i in range(6) for j in range(2)}
assert [orders[(i, 0)] for i in range(6)] == [1, 6, 3, 2, 3, 6]
assert all(orders[(i, 1)] == 4 for i in range(6))
subs = DIC.subgroups()
by_order = {}
for h in subs:
    by_order[len(h)] = by_order.get(len(h), 0) + 1
assert by_order == {1: 1, 2: 1, 3: 1, 4: 3, 6: 1, 12: 1} and len(subs) == 8
a3 = DIC.pw(A7, 3)
fours = {frozenset({DIC.e, a3, dic_word(i, 1), dic_word(i + 3, 1)}) for i in range(3)}
assert fours == {h for h in subs if len(h) == 4}
assert all(DIC.pw(dic_word(i, 1), 3) == dic_word(i + 3, 1) for i in range(6))
assert all(DIC.conj(A7, dic_word(i, 1)) == dic_word(i + 2, 1) for i in range(6))
assert DIC.mul(B7, DIC.inv(A7)) == DIC.mul(A7, B7)
normal = [h for h in subs if DIC.is_normal(h)]
assert sorted(len(h) for h in normal) == [1, 2, 3, 6, 12]
assert DIC.closure([A7]) in subs and frozenset({DIC.e, DIC.pw(A7, 2), DIC.pw(A7, 4)}) in subs
Qz = quotient(DIC, DIC.centre())
assert len(Qz) == 6 and not Qz.is_abelian() and isomorphic(Qz, S3)
say(uid, "orders of a^i b^j; 8 subgroups (1,1,1,3,1,1 of orders 1,2,3,4,6,12); the order-4 ones not normal; Dic3/Z = S3")

# --- false statements ----------------------------------------------------------------
uid = "grp.classification.false-inverted-cyclic-is-dihedral"
cyc = DIC.closure([A7])
assert len(cyc) == 6 and DIC.is_normal(cyc) and B7 not in cyc
assert DIC.conj(B7, A7) == DIC.inv(A7) and DIC.order(B7) == 4
assert not isomorphic(DIC, D6) and DIC.stats()[2] == 1 and D6.stats()[2] == 7
# n = 2: C_4 = <c>, a = c^2, b = c
C4 = perm_group([perm([(1, 2, 3, 4)], 4)], 4)
c = perm([(1, 2, 3, 4)], 4)
a_ = C4.pw(c, 2)
assert C4.conj(c, a_) == C4.inv(a_) and c not in C4.closure([a_])
V4 = perm_group([perm([(1, 2)], 4), perm([(3, 4)], 4)], 4)
assert not isomorphic(C4, V4)
# n = 4: Q_8 with a of order 4 and b outside inverting it
qa = perm([(1, 2, 3, 4), (5, 6, 7, 8)], 8)
qb = perm([(1, 5, 3, 7), (2, 8, 4, 6)], 8)
assert Q8.order(qa) == 4 and qb not in Q8.closure([qa]) and Q8.conj(qb, qa) == Q8.inv(qa)
assert Q8.is_normal(Q8.closure([qa])) and not isomorphic(Q8, D4)
# odd n: in a group of order 2n with a, b as in the statement, b^2 = e (instances: all such pairs in D_3, D_5, C_6, C_10)
for n in (3, 5):
    Dn = perm_group([perm([tuple(range(1, n + 1))], n), perm([(i, n + 2 - i) for i in range(2, (n + 3) // 2)], n)], n)
    Cn2 = perm_group([perm([tuple(range(1, 2 * n + 1))], 2 * n)], 2 * n)
    for G in (Dn, Cn2):
        assert len(G) == 2 * n
        for x in G.elements:
            if G.order(x) != n:
                continue
            A = G.closure([x])
            for y in G.elements:
                if y not in A and G.conj(y, x) == G.inv(x):
                    assert G.order(y) == 2
say(uid, "Dic3 (n=6), C4 (n=2), Q8 (n=4) satisfy the hypotheses and are not dihedral")

uid = "grp.classification.false-s3-times-c2-is-new"
assert isomorphic(S3C2, D6) and len(S3C2) == 12
say(uid, "S3 x C2 is isomorphic to D6")

uid = "grp.classification.false-twist-4-3"
# fa plays x (order 4) and fb plays y (order 3)
rels = [fa**4, fb**3, fb * fa * fb**-1 * fa**-3]
assert presented_order(rels) == 6
G = presented_perm_group(rels)
assert len(G) == 6 and G.is_abelian() and any(G.order(g) == 6 for g in G.elements)
assert pow(3, 3, 4) == 3 and 3**3 == 27
# in C_6 = <g>: x = g^3, y = g^2 satisfy the relations
C6 = perm_group([perm([(1, 2, 3, 4, 5, 6)], 6)], 6)
g = perm([(1, 2, 3, 4, 5, 6)], 6)
aa, bb = C6.pw(g, 3), C6.pw(g, 2)
assert C6.pw(aa, 4) == C6.e and C6.pw(bb, 3) == C6.e and C6.conj(bb, aa) == C6.pw(aa, 3)
assert C6.closure([aa, bb]) == frozenset(C6.elements)
say(uid, "x^4 = y^3 = e, y x y^-1 = x^3 defines a group of order 6, cyclic; 3^3 = 27 = 3 mod 4")

uid = "grp.classification.false-quotient-by-centre-separates"
QD6 = quotient(D6, D6.centre())
QDic = quotient(DIC, DIC.centre())
assert len(D6.centre()) == 2 and len(DIC.centre()) == 2
assert isomorphic(QD6, S3) and isomorphic(QDic, S3) and not isomorphic(D6, DIC)
assert isomorphic(quotient(D4, D4.centre()), V4) and isomorphic(quotient(Q8, Q8.centre()), V4)
# the coset of s holds two involutions; the coset of b two elements of order 4
zD = D6.pw(r6, 3)
assert D6.centre() == frozenset({D6.e, zD})
assert D6.order(s6) == 2 and D6.order(D6.mul(zD, s6)) == 2
assert DIC.order(B7) == 4 and DIC.order(DIC.mul(a3, B7)) == 4
say(uid, "D6/Z = S3 = Dic3/Z, D4/Z = V4 = Q8/Z; cosets of s and b differ")

# --- exercises -------------------------------------------------------------------------
uid = "x.grp.classification.five-groups-of-order-12.01"
xy = {(i, j): DIC.order(DIC.mul(DIC.pw(x7, i), DIC.pw(y7, j))) for i in range(3) for j in range(4)}
assert [xy[(i, 0)] for i in range(3)] == [1, 3, 3]
assert [xy[(i, 2)] for i in range(3)] == [2, 6, 6]
assert all(xy[(i, j)] == 4 for i in range(3) for j in (1, 3))
assert all(DIC.pw(DIC.mul(DIC.pw(x7, i), DIC.pw(y7, j)), 2) == DIC.pw(y7, 2) for i in range(3) for j in (1, 3))
say(uid, "orders of x^i y^j: 1,3,3 / 4 / 2,6,6 / 4; statistics 2:1, 3:2, 4:6, 6:2")

uid = "x.grp.classification.five-groups-of-order-12.03"
assert DIC.stats()[2] == 1 and not DIC.is_abelian() and C12.stats()[2] == 1
say(uid, "Dic3 has one involution and is not cyclic")

uid = "x.grp.classification.five-groups-of-order-12.04"


def has_sub(G, H):
    return any(len(h) == len(H) and isomorphic(G.sub(h), H) for h in G.subgroups())


C6 = perm_group([perm([(1, 2, 3, 4, 5, 6)], 6)], 6)
TAB4 = {"C12": (1, 1, 0, 0), "C6xC2": (0, 1, 1, 0), "A4": (0, 0, 1, 0), "D6": (0, 1, 1, 1), "Dic3": (1, 1, 0, 0)}
for G in FIVE:
    row = tuple(int(has_sub(G, H)) for H in (C4, C6, V4, S3))
    assert row == TAB4[G.name], (G.name, row)
assert TAB4["C12"] == TAB4["Dic3"] and len(set(TAB4.values())) == 4
assert frozenset({D6.e, zD, s6, D6.mul(zD, s6)}) in D6.subgroups()
say(uid, "subgroups C4, C6, V4, S3 in the five; C12 and Dic3 have the same row")

uid = "x.grp.classification.five-groups-of-order-12.05"


def classes(G):
    out, seen = [], set()
    for u in G.elements:
        if u not in seen:
            c = frozenset(G.conj(g, u) for g in G.elements)
            seen |= c
            out.append(c)
    return out


pairs = {G.name: (len(classes(G)), G.stats().get(2, 0)) for G in FIVE}
assert pairs == {"C12": (12, 1), "C6xC2": (12, 3), "A4": (4, 3), "D6": (6, 7), "Dic3": (6, 1)}
assert len(set(pairs.values())) == 5
assert len({p[0] for p in pairs.values()}) == 3 and len({p[1] for p in pairs.values()}) == 3
# the classes named in the solution
P6 = lambda k: D6.pw(r6, k)
assert set(classes(D6)) == {frozenset({D6.e}), frozenset({P6(3)}), frozenset({P6(1), P6(5)}), frozenset({P6(2), P6(4)}),
                            frozenset(D6.mul(P6(i), s6) for i in (0, 2, 4)), frozenset(D6.mul(P6(i), s6) for i in (1, 3, 5))}
assert set(classes(DIC)) == {frozenset({DIC.e}), frozenset({a3}), frozenset({A7, DIC.pw(A7, 5)}), frozenset({DIC.pw(A7, 2), DIC.pw(A7, 4)}),
                             frozenset(dic_word(i, 1) for i in (0, 2, 4)), frozenset(dic_word(i, 1) for i in (1, 3, 5))}
c3 = perm([(1, 2, 3)], 4)
assert frozenset(g for g in A4.elements if A4.mul(g, c3) == A4.mul(c3, g)) == A4.closure([c3])
assert sorted(len(c) for c in classes(A4)) == [1, 3, 4, 4]
assert A4.conj(c3, perm([(2, 3), (1, 4)], 4)) == perm([(3, 1), (2, 4)], 4)
assert A4.centre() == frozenset({A4.e})
say(uid, "(classes, involutions) = (12,1),(12,3),(4,3),(6,7),(6,1): all different; neither number alone separates "
    "(unit not marked script: its solution proves the invariance of the class number)")

uid = "x.grp.classification.five-groups-of-order-12.06"
assert A4.centre() == frozenset({A4.e})
# the direct argument: a 3-cycle c fixes exactly one point k, a product v of two disjoint transpositions fixes none,
# and v c v^-1 fixes only v(k) != k, so v and c do not commute
fixed = lambda p: [i for i in range(4) if p[i] == i]
threes = [g for g in A4.elements if A4.order(g) == 3]
twos = [g for g in A4.elements if A4.order(g) == 2]
assert len(threes) == 8 and len(twos) == 3
for c_ in threes:
    assert len(fixed(c_)) == 1
    for v_ in twos:
        assert fixed(v_) == [] and fixed(A4.conj(v_, c_)) == [v_[fixed(c_)[0]]]
        assert A4.mul(v_, c_) != A4.mul(c_, v_)
T = presented_perm_group(P2)
assert len(T) == 12 and isomorphic(T, DIC)
# in the S_7 copy (x7, y7 are the x and y of the exercise): y^2 central and not e; <y> cyclic of order 4
assert DIC.pw(y7, 2) in DIC.centre() and DIC.pw(y7, 2) != DIC.e and len(DIC.closure([y7])) == 4
assert zD in D6.centre() and zD != D6.e
P = frozenset({D6.e, zD, s6, D6.mul(zD, s6)})
assert P in D6.subgroups() and isomorphic(D6.sub(P), V4)
assert all(isomorphic(D6.sub(h), V4) for h in D6.subgroups() if len(h) == 4)
assert all(isomorphic(DIC.sub(h), C4) for h in DIC.subgroups() if len(h) == 4)
say(uid, "Z(A4) trivial (no 3-cycle commutes with a double transposition); y^2 central in T, r^3 central in D6; Sylow 2: cyclic in T, V4 in D6")

uid = "x.grp.classification.five-groups-of-order-12.08"
# reason W does not belong: the elements of order 6 in D6 are r, r^5, with cube r^3, and nothing in D6 squares to r^3
assert {g for g in D6.elements if D6.order(g) == 6} == {r6, D6.pw(r6, 5)} and D6.pw(D6.pw(r6, 5), 3) == zD
assert not any(D6.mul(g, g) == zD for g in D6.elements)
say(uid, "instances only: no element of D6 squares to r^3, the cube of each element of order 6")

uid = "x.grp.classification.five-groups-of-order-12.09"
subs = [h for h in DIC.subgroups() if 1 < len(h) < 12]
assert not any(len(H) * len(K) == 12 and len(H & K) == 1 and DIC.is_normal(H) and DIC.is_normal(K)
               and all(DIC.mul(h, k) == DIC.mul(k, h) for h in H for k in K) for H in subs for K in subs)
assert not any(len(H) * len(K) == 12 and len(H & K) == 1 for H in subs for K in subs if len(H) % 2 == 0 and len(K) % 2 == 0)
# it is a semidirect product: <a^2> normal, <b> of order 4, trivial intersection
assert DIC.is_normal(DIC.closure([DIC.pw(A7, 2)])) and len(DIC.closure([DIC.pw(A7, 2)]) & DIC.closure([B7])) == 1
assert DIC.mul(B7, DIC.pw(A7, 2)) != DIC.mul(DIC.pw(A7, 2), B7)
say(uid, "Dic3 is not an internal direct product of two proper non-trivial subgroups; <a^2> x| <b>")

uid = "x.grp.classification.five-groups-of-order-12.10"
auts = 0
order6 = [g for g in DIC.elements if DIC.order(g) == 6]
order4 = [g for g in DIC.elements if DIC.order(g) == 4]
assert len(order6) == 2 and len(order4) == 6
word = {}
for i in range(6):
    for j in range(2):
        word[dic_word(i, j)] = (i, j)
for u in order6:
    for v in order4:
        ok = DIC.pw(u, 3) == DIC.pw(v, 2) and DIC.conj(v, u) == DIC.pw(u, 5)
        if not ok:
            continue
        f = {g: DIC.mul(DIC.pw(u, i), DIC.pw(v, j)) for g, (i, j) in word.items()}
        assert len(set(f.values())) == 12
        assert all(f[DIC.mul(g, h)] == DIC.mul(f[g], f[h]) for g in DIC.elements for h in DIC.elements)
        auts += 1
assert auts == 12
inner = {tuple(DIC.conj(g, h) for h in DIC.elements) for g in DIC.elements}
assert len(inner) == 6
say(uid, "Dic3 has 12 automorphisms, 6 of them inner")

uid = "x.grp.classification.five-groups-of-order-12.11"
twelves = [h for h in S3C4.subgroups() if len(h) == 12]
assert len(twelves) == 3
kinds = sorted(n for h in twelves for n, G in (("C12", C12), ("D6", D6), ("Dic3", DIC)) if isomorphic(S3C4.sub(h), G))
assert kinds == ["C12", "D6", "Dic3"]
assert frozenset((p, k) for p in S3.elements for k in (0, 2)) in twelves
assert frozenset((p, k) for p in S3.elements for k in range(4) if sign(p) == 1) in twelves
# Dic_3 x C_2 has three involutions; D_6 x C_2 has no element of order 4
DC2 = Group([(g, k) for g in DIC.elements for k in range(2)], lambda p, q: (DIC.mul(p[0], q[0]), (p[1] + q[1]) % 2))
assert DC2.stats()[2] == 3
D6C2 = Group([(g, k) for g in D6.elements for k in range(2)], lambda p, q: (D6.mul(p[0], q[0]), (p[1] + q[1]) % 2))
assert 4 not in D6C2.stats()
say(uid, "S3 x C4 has three subgroups of order 12: C12, D6, Dic3")

uid = "x.grp.classification.five-groups-of-order-12.12"
assert len(DIC) == 12   # the copy in S_7, orbits {1,2,3} and {4,5,6,7}
orbit1 = {g[0] for g in DIC.elements}
orbit4 = {g[3] for g in DIC.elements}
assert orbit1 == {0, 1, 2} and orbit4 == {3, 4, 5, 6}
# no copy in S_6: no x of order 3 and y of order 4 with y x y^-1 = x^2
S6 = perm_group([perm([(1, 2)], 6), perm([(1, 2, 3, 4, 5, 6)], 6)], 6)
assert len(S6) == 720
o3 = [p for p in S6.elements if S6.order(p) == 3]
o4 = [p for p in S6.elements if S6.order(p) == 4]
assert not any(S6.conj(q, p) == S6.mul(p, p) for p in o3 for q in o4)
# normal subgroups of Dic3: 1, <a^3>, <a^2>, <a>, Dic3; only the trivial one avoids both a^3 and a^2
norm = [h for h in DIC.subgroups() if DIC.is_normal(h)]
assert [h for h in norm if a3 not in h and DIC.pw(A7, 2) not in h] == [frozenset({DIC.e})]
# subgroups of odd order are 1 and <a^2>; those without a^2 have order 1, 2 or 4
odd = sorted(len(h) for h in DIC.subgroups() if len(h) % 2 == 1)
assert odd == [1, 3]
no_a2 = sorted(len(h) for h in DIC.subgroups() if DIC.pw(A7, 2) not in h)
assert no_a2 == [1, 2, 4, 4, 4]
assert DIC.pw(y7, 2) == perm([(4, 6), (5, 7)], 7) and DIC.pw(A7, 3) == DIC.pw(y7, 2)
assert sorted(len(h) for h in DIC.subgroups() if a3 not in h) == [1, 3]
say(uid, "Dic3 sits in S7 with orbits of sizes 3 and 4; no copy in S6")

uid = "x.grp.classification.five-groups-of-order-12.13"
for G in FIVE:
    subs = G.subgroups()
    if all(any(G.order(g) == 4 for g in h) for h in subs if len(h) == 4):
        assert sum(1 for h in subs if len(h) == 3) == 1
say(uid, "instances: C12 and Dic3 (cyclic Sylow 2-subgroups) have a normal Sylow 3-subgroup")

uid = "x.grp.classification.five-groups-of-order-12.14"
AB = {"C12": (1, 12, True), "C6xC2": (1, 12, False), "A4": (4, 3, True), "D6": (3, 4, False), "Dic3": (3, 4, True)}
for G in FIVE:
    Dg = G.derived()
    Q = quotient(G, Dg)
    cyclic = any(Q.order(q) == len(Q) for q in Q.elements)
    assert (len(Dg), len(Q), cyclic) == AB[G.name], (G.name, len(Dg), len(Q), cyclic)
    # no smaller normal subgroup has an abelian quotient
    for h in G.subgroups():
        if G.is_normal(h) and quotient(G, h).is_abelian():
            assert Dg <= h
assert D6.derived() == D6.closure([D6.pw(r6, 2)])
assert DIC.derived() == DIC.closure([DIC.pw(A7, 2)])
assert D6.mul(D6.mul(r6, s6), D6.mul(D6.inv(r6), D6.inv(s6))) == D6.pw(r6, 2)
assert DIC.mul(DIC.mul(B7, A7), DIC.mul(DIC.inv(B7), DIC.inv(A7))) == DIC.pw(A7, 4)
cA, vA = perm([(1, 2, 3)], 4), perm([(1, 2), (3, 4)], 4)
assert A4.conj(cA, vA) == perm([(2, 3), (1, 4)], 4)
assert A4.mul(A4.conj(cA, vA), A4.inv(vA)) == perm([(1, 3), (2, 4)], 4)
assert A4.derived() == A4.closure([perm([(1, 2), (3, 4)], 4), perm([(1, 3), (2, 4)], 4)])
assert len(set(AB.values())) == 5
say(uid, "largest abelian quotients: C12, C6xC2, C3, V4, C4 (unit not marked script: its solution argues general facts)")

uid = "x.grp.classification.five-groups-of-order-12.15"


def dicyclic(n):
    """Dic_n as pairs (i, j) for a^i b^j, i mod 2n, j in {0, 1}."""
    def mul(u, v):
        i, j = u
        k, l = v
        if j == 0:
            return ((i + k) % (2 * n), l)
        if l == 0:
            return ((i - k) % (2 * n), 1)
        return ((i - k + n) % (2 * n), 0)   # b^2 = a^n
    return Group([(i, j) for i in range(2 * n) for j in range(2)], mul, f"Dic{n}")


for n in range(2, 9):
    G = dicyclic(n)
    assert len(G) == 4 * n and G.stats().get(2, 0) == 1 and not G.is_abelian()
    assert G.conj((0, 1), (1, 0)) == G.inv((1, 0)) and G.mul((0, 1), (0, 1)) == (n, 0)
    subs = G.subgroups() if n <= 6 else None
    if subs is not None:
        cyc_normal_n = [h for h in subs if len(h) == n and G.is_normal(h) and any(G.order(g) == n for g in h)]
        cyc4 = [h for h in subs if len(h) == 4 and any(G.order(g) == 4 for g in h)]
        split = any(len(N & C) == 1 for N in cyc_normal_n for C in cyc4)
        assert split == (n % 2 == 1), n
    if n % 2 == 1:
        N = G.closure([(2, 0)])
        assert len(N) == n and G.is_normal(N) and (n, 0) not in N
assert isomorphic(dicyclic(2), Q8) and isomorphic(dicyclic(3), DIC)
say(uid, "Dic_n, n = 2..8: order 4n, one involution; split over C_n by C_4 exactly for odd n (checked n <= 6)")

print("all checks passed")
