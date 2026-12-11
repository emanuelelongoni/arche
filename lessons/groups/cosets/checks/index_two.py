"""Checks of the concrete claims in 10-index-two.md.

Run from anywhere: python3 checks/index_two.py
Plain Python, no libraries. A finite group is a triple (elements, mul, e). Permutations are
tuples p with p[i] the image of i, on points numbered from 0 here and from 1 in the lesson;
they compose right to left, as in the lesson: mul(p, q) applies q first. Every product of
permutations written in the lesson is recomputed here.
"""
from itertools import combinations, product


def done(unit):
    print("ok", unit)


# --- generic finite groups ---------------------------------------------------------
def closure(gens, mul, e):
    S, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return frozenset(S)


class Grp:
    def __init__(self, name, gens, mul, e):
        self.name, self.mul, self.e, self.gens = name, mul, e, list(gens)
        self.el = closure(self.gens, mul, e)
        self._inv = {}
        for x in self.el:
            for y in self.el:
                if mul(x, y) == e:
                    self._inv[x] = y
                    break
        self._subs = None

    def inv(self, x):
        return self._inv[x]

    def gen(self, gens):
        return closure(list(gens), self.mul, self.e)

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(x, y), k + 1
        return k

    def power(self, x, k):
        y = self.e
        for _ in range(k):
            y = self.mul(x, y)
        return y

    def left(self, g, H):
        return frozenset(self.mul(g, h) for h in H)

    def right(self, H, g):
        return frozenset(self.mul(h, g) for h in H)

    def left_cosets(self, H):
        return {self.left(g, H) for g in self.el}

    def right_cosets(self, H):
        return {self.right(H, g) for g in self.el}

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.el for h in H)

    def subgroups(self):
        """All subgroups: start from the cyclic ones and add joins until nothing new appears."""
        if self._subs is None:
            subs = {self.gen([g]) for g in self.el}
            changed = True
            while changed:
                changed = False
                cur = list(subs)
                for A, B in combinations(cur, 2):
                    C = self.gen(A | B)
                    if C not in subs:
                        subs.add(C)
                        changed = True
            self._subs = subs
        return self._subs

    def index_two(self):
        return {H for H in self.subgroups() if 2 * len(H) == len(self.el)}

    def squares(self):
        return frozenset(self.mul(g, g) for g in self.el)

    def classes(self, within=None):
        W = self.el if within is None else within
        return {frozenset(self.conj(g, x) for g in W) for x in (self.el if within is None else within)}


def homs_to_c2(G):
    """All homomorphisms from G to the group {1, -1}, found without the lesson's theory:
    every assignment of signs to the generators is extended along words and then tested on
    all pairs of elements."""
    out = []
    for signs in product((1, -1), repeat=len(G.gens)):
        phi, frontier, ok = {G.e: 1}, [G.e], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, sg in zip(G.gens, signs):
                    y = G.mul(g, x)
                    v = sg * phi[x]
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
        if ok and all(phi[G.mul(a, b)] == phi[a] * phi[b] for a in G.el for b in G.el):
            out.append(phi)
    return out


# --- permutations --------------------------------------------------------------------
def pmul(p, q):
    return tuple(p[i] for i in q)


def P(cycles, n):
    img = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            img[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def perm_group(name, gens, n):
    return Grp(name, gens, pmul, tuple(range(n)))


def sign(p):
    seen, s = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = p[j], length + 1
        if length % 2 == 0:
            s = -s
    return s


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


def sym(n):
    gens = [P([[1, 2]], n), P([list(range(1, n + 1))], n)] if n > 2 else [P([[1, 2]], n)]
    return perm_group(f"S{n}", gens, n) if n > 1 else perm_group("S1", [tuple(range(1))], 1)


def alt(n):
    gens = [P([[1, 2, i]], n) for i in range(3, n + 1)]
    return perm_group(f"A{n}", gens, n)


# --- abstract small groups ---------------------------------------------------------
def cyclic(n):
    return Grp(f"C{n}", [1 % n], lambda a, b: (a + b) % n, 0)


def dprod(*gs):
    name = "x".join(g.name for g in gs)
    e = tuple(g.e for g in gs)
    gens = []
    for i, g in enumerate(gs):
        for x in g.gens:
            t = list(e)
            t[i] = x
            gens.append(tuple(t))
    return Grp(name, gens, lambda a, b: tuple(g.mul(x, y) for g, x, y in zip(gs, a, b)), e)


def dihedral(n):
    """D_n of order 2n: (k, f) stands for r^k s^f, with s r s^{-1} = r^{-1}."""
    def mul(a, b):
        return ((a[0] + (-1) ** a[1] * b[0]) % n, a[1] ^ b[1])
    return Grp(f"D{n}", [(1, 0), (0, 1)], mul, (0, 0))


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


Q8 = Grp("Q8", [(0, 1, 0, 0), (0, 0, 1, 0)], qmul, (1, 0, 0, 0))


def dic3():
    """C3 semidirect C4: (x, y) with (x1, y1)(x2, y2) = (x1 + (-1)^y1 x2, y1 + y2)."""
    return Grp("Dic3", [(1, 0), (0, 1)], lambda a, b: ((a[0] + (-1) ** a[1] * b[0]) % 3, (a[1] + b[1]) % 4), (0, 0))


def matmul(a, b, p):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) % p for j in range(2)) for i in range(2))


SL23 = Grp("SL(2,3)", [((1, 1), (0, 1)), ((1, 0), (1, 1))], lambda a, b: matmul(a, b, 3), ((1, 0), (0, 1)))
assert len(SL23.el) == 24 and all((m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 3 == 1 for m in SL23.el)


def small_groups():
    """One group of each isomorphism type of order at most 12 (24 groups), following the list
    grp.classification.order-up-to-15; the orders and order profiles are checked below."""
    out = [Grp("C1", [0], lambda a, b: 0, 0)]
    for n in range(2, 13):
        out.append(cyclic(n))
    out += [dprod(cyclic(2), cyclic(2)), sym(3), dprod(cyclic(4), cyclic(2)),
            dprod(cyclic(2), cyclic(2), cyclic(2)), dihedral(4), Q8, dprod(cyclic(3), cyclic(3)),
            dihedral(5), dprod(cyclic(6), cyclic(2)), alt(4), dihedral(6), dic3()]
    return out


SMALL = small_groups()
assert len(SMALL) == 24
profiles = [(len(G.el), tuple(sorted(G.order(x) for x in G.el)),
             all(G.mul(a, b) == G.mul(b, a) for a in G.el for b in G.el)) for G in SMALL]
assert len(set(profiles)) == 24                                     # pairwise non-isomorphic
counts = {}
for n, _, _ in profiles:
    counts[n] = counts.get(n, 0) + 1
assert counts == {1: 1, 2: 1, 3: 1, 4: 2, 5: 1, 6: 2, 7: 1, 8: 5, 9: 2, 10: 2, 11: 1, 12: 5}
# for every small group, the index-2 subgroups found by search are the kernels of the
# surjective homomorphisms to {1, -1}, found independently
for G in SMALL:
    kers = {frozenset(x for x in G.el if phi[x] == 1) for phi in homs_to_c2(G) if -1 in phi.values()}
    assert kers == G.index_two(), G.name
BY = {G.name: G for G in SMALL}

# --- grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3 ---------------------
D4p = perm_group("D4p", [P([[1, 2, 3, 4]], 4), P([[2, 4]], 4)], 4)
e4 = tuple(range(4))
r, s = P([[1, 2, 3, 4]], 4), P([[2, 4]], 4)
r2, r3 = pmul(r, r), pmul(r, pmul(r, r))
assert r2 == P([[1, 3], [2, 4]], 4) and r3 == P([[1, 4, 3, 2]], 4)
assert pmul(r, s) == P([[1, 2], [3, 4]], 4) and pmul(r2, s) == P([[1, 3]], 4) and pmul(r3, s) == P([[1, 4], [2, 3]], 4)
R = frozenset([e4, r, r2, r3])
refl = D4p.el - R
assert len(D4p.el) == 8 and len(refl) == 4
assert D4p.left_cosets(R) == {R, refl} == D4p.right_cosets(R)
assert D4p.left(s, R) == refl == D4p.right(R, s)
for a in D4p.el:
    for b in D4p.el:
        assert (pmul(a, b) in R) == ((a in R) == (b in R))
assert pmul(s, pmul(r, s)) == r3 and pmul(s, P([[1, 2], [3, 4]], 4)) == P([[1, 4, 3, 2]], 4)
assert D4p.squares() == {e4, r2} and D4p.squares() <= R
assert pmul(r, r) == r2 and pmul(r3, r3) == r2 and pmul(r2, r2) == e4
assert all(pmul(x, x) == e4 for x in refl)
S3 = sym(3)
e3 = tuple(range(3))
A3 = frozenset([e3, P([[1, 2, 3]], 3), P([[1, 3, 2]], 3)])
T = frozenset([P([[1, 2]], 3), P([[1, 3]], 3), P([[2, 3]], 3)])
assert S3.el == A3 | T
assert pmul(P([[1, 2]], 3), P([[1, 2, 3]], 3)) == P([[2, 3]], 3)
assert pmul(P([[1, 2]], 3), P([[1, 3, 2]], 3)) == P([[1, 3]], 3)
assert S3.left(P([[1, 2]], 3), A3) == T == S3.right(A3, P([[1, 2]], 3))
assert S3.left_cosets(A3) == {A3, T} == S3.right_cosets(A3)
assert pmul(P([[1, 2]], 3), P([[1, 3]], 3)) == P([[1, 3, 2]], 3)
for a in S3.el:
    for b in S3.el:
        assert (pmul(a, b) in A3) == ((a in A3) == (b in A3))
assert pmul(P([[1, 2, 3]], 3), P([[1, 2, 3]], 3)) == P([[1, 3, 2]], 3)
assert S3.squares() == A3
assert pmul(P([[1, 3, 2]], 3), P([[1, 3, 2]], 3)) == P([[1, 2, 3]], 3)
assert S3.is_normal(A3) and D4p.is_normal(R)
done("grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3")

# --- grp.cosets.eg-index-two-in-v4-d4-q8 ----------------------------------------------
V4 = BY["C2xC2"]
assert len(V4.index_two()) == 3 and all(len(H) == 2 for H in V4.index_two())
D4 = BY["D4"]                       # (k, f) = r^k s^f
rot = frozenset((k, 0) for k in range(4))
H1 = frozenset([(0, 0), (2, 0), (0, 1), (2, 1)])        # e, r^2, s, r^2 s
H2 = frozenset([(0, 0), (2, 0), (1, 1), (3, 1)])        # e, r^2, rs, r^3 s
assert D4.index_two() == {rot, H1, H2}
assert H1 & H2 & rot == frozenset([(0, 0), (2, 0)])
assert D4.squares() == {(0, 0), (2, 0)}
one, mone = (1, 0, 0, 0), (-1, 0, 0, 0)
qi, qj, qk = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
assert qmul(qi, qj) == qk
neg = lambda x: tuple(-c for c in x)
assert Q8.index_two() == {frozenset([one, mone, x, neg(x)]) for x in (qi, qj, qk)}
assert Q8.squares() == {one, mone}
# in each of the three groups, the three subgroups of index 2 meet in a subgroup of index 4,
# and every element outside that intersection lies in exactly one of the three
for G in (V4, D4, Q8):
    Hs = list(G.index_two())
    D = Hs[0] & Hs[1]
    assert Hs[0] & Hs[1] == Hs[0] & Hs[2] == Hs[1] & Hs[2] and 4 * len(D) == len(G.el)
    assert all(sum(x in H for H in Hs) == 1 for x in G.el - D)
    for i in range(3):
        A, B = [Hs[j] for j in range(3) if j != i]
        assert Hs[i] == frozenset(x for x in G.el if (x in A) == (x in B))
    assert G.squares() == D
assert len(V4.el) == 4 and len(D4.el) == len(Q8.el) == 8
assert sorted(D4.order(x) for x in D4.el) != sorted(Q8.order(x) for x in Q8.el)   # not isomorphic
done("grp.cosets.eg-index-two-in-v4-d4-q8")

# --- grp.cosets.false-index-three-normal ----------------------------------------------
t12, t13, t23 = P([[1, 2]], 3), P([[1, 3]], 3), P([[2, 3]], 3)
c123, c132 = P([[1, 2, 3]], 3), P([[1, 3, 2]], 3)
K = frozenset([e3, t12])
assert len(S3.left_cosets(K)) == 3 and not S3.is_normal(K)
assert pmul(t13, pmul(t12, t13)) == t23                   # (1 3)(1 2)(1 3)^{-1} = (2 3)
assert S3.left(t13, K) == frozenset([t13, c123]) and S3.right(K, t13) == frozenset([t13, c132])
assert pmul(t13, t12) == c123 and pmul(t12, t13) == c132
# no group of order less than 6 has a subgroup of index 3 that is not normal
for G in SMALL:
    if len(G.el) < 6:
        assert all(G.is_normal(H) for H in G.subgroups())
done("grp.cosets.false-index-three-normal")

# --- grp.cosets.false-index-three-meets-subgroup --------------------------------------
L = frozenset([e3, t13])
assert L & K == {e3} and len(L) // len(L & K) == 2 and not L <= K
done("grp.cosets.false-index-three-meets-subgroup")

# --- grp.cosets.false-even-order-has-index-two ----------------------------------------
A4 = BY["A4"]
assert len(A4.el) == 12 and A4.index_two() == set()
assert not any(len(H) == 6 for H in A4.subgroups())
three_cycles = {x for x in A4.el if cycle_type(x) == (3, 1)}
assert len(three_cycles) == 8 and three_cycles <= A4.squares()
assert P([[1, 2, 3]], 4) == pmul(P([[1, 3, 2]], 4), P([[1, 3, 2]], 4))
assert A4.squares() == three_cycles | {tuple(range(4))}
assert len(A4.squares()) == 9 > 6
for G in SMALL:
    if len(G.el) % 2 == 0 and len(G.el) < 12:
        assert G.index_two(), G.name
done("grp.cosets.false-even-order-has-index-two")

# --- grp.cosets.false-index-two-unique ------------------------------------------------
assert len(V4.index_two()) == 3
for G in SMALL:
    if len(G.el) < 4:
        assert len(G.index_two()) <= 1
done("grp.cosets.false-index-two-unique")

# --- grp.cosets.false-index-two-splits-off --------------------------------------------
C4 = BY["C4"]
H = frozenset([0, 2])
assert C4.index_two() == {H}
assert [x for x in C4.el if C4.order(x) == 2] == [2]      # the only element of order 2 lies in H
assert not any(C4.order(x) <= 2 for x in C4.el - H)
assert all(V4.order(x) <= 2 for x in V4.el) and C4.order(1) == 4   # C2 x C2 is not cyclic
assert any(pmul(a, b) != pmul(b, a) for a in S3.el for b in S3.el)  # S_3 is not abelian, unlike A_3 x C_2
for G in SMALL:
    if len(G.el) < 4:
        for H in G.index_two():
            assert any(G.order(x) == 2 for x in G.el - H)
done("grp.cosets.false-index-two-splits-off")

# --- grp.cosets.false-contains-squares-means-index-two --------------------------------
assert V4.squares() == {V4.e} and len(V4.el) // 1 == 4
for name, k in (("C2", 1), ("C2xC2", 2), ("C2xC2xC2", 3)):     # C_2^k: Q = {e} has index 2^k
    assert BY[name].squares() == {BY[name].e} and len(BY[name].el) == 2 ** k
for G in SMALL:                                                  # any Q containing the squares has 2-power index
    for Hs in G.subgroups():
        if G.squares() <= Hs:
            idx = len(G.el) // len(Hs)
            assert idx & (idx - 1) == 0 and (len(G.el) // len(G.gen(G.squares()))) % idx == 0
for G in SMALL:
    if len(G.el) < 4:
        for Hs in G.subgroups():
            if G.squares() <= Hs and Hs != G.el:
                assert 2 * len(Hs) == len(G.el)
done("grp.cosets.false-contains-squares-means-index-two")


# --- exercises --------------------------------------------------------------------------
# x.grp.cosets.index-two.01: subgroups of S_4 against A_4
S4 = sym(4)
A4p = frozenset(x for x in S4.el if sign(x) == 1)
assert len(A4p) == 12 and S4.index_two() == {A4p}
D8 = S4.gen([P([[1, 2, 3, 4]], 4), P([[1, 3]], 4)])
V = frozenset([tuple(range(4)), P([[1, 2], [3, 4]], 4), P([[1, 3], [2, 4]], 4), P([[1, 4], [2, 3]], 4)])
assert len(D8) == 8 and D8 & A4p == V
assert D8 == frozenset([tuple(range(4)), P([[1, 2, 3, 4]], 4), P([[1, 3], [2, 4]], 4), P([[1, 4, 3, 2]], 4),
                      P([[1, 3]], 4), P([[2, 4]], 4), P([[1, 2], [3, 4]], 4), P([[1, 4], [2, 3]], 4)])
C3 = S4.gen([P([[1, 2, 3]], 4)])
assert C3 <= A4p
St4 = frozenset(x for x in S4.el if x[3] == 3)
assert len(St4) == 6 and St4 & A4p == S4.gen([P([[1, 2, 3]], 4)])
C4c = S4.gen([P([[1, 2, 3, 4]], 4)])
assert C4c & A4p == frozenset([tuple(range(4)), P([[1, 3], [2, 4]], 4)])
assert V <= A4p
S12 = S4.gen([P([[1, 2]], 4), P([[3, 4]], 4)])
assert len(S12) == 4 and S12 & A4p == frozenset([tuple(range(4)), P([[1, 2], [3, 4]], 4)])
for X in (D8, C3, St4, C4c, V, S12):
    assert X <= A4p or 2 * len(X & A4p) == len(X)
done("x.grp.cosets.index-two.01")

# x.grp.cosets.index-two.06: Z/2 x Z/4, S_4, A_4 x C_2
G24 = BY["C4xC2"]                    # elements (a, b), a mod 4, b mod 2
two_g = frozenset(G24.mul(x, x) for x in G24.el)
assert two_g == {(0, 0), (2, 0)}
expected = {frozenset([(0, 0), (2, 0), (0, 1), (2, 1)]),      # the coset of (0,1) added
            frozenset([(0, 0), (1, 0), (2, 0), (3, 0)]),      # the coset of (1,0)
            frozenset([(0, 0), (2, 0), (1, 1), (3, 1)])}      # the coset of (1,1)
assert G24.index_two() == expected
sq4 = S4.squares()
assert sq4 == A4p                                               # the squares of S_4 are exactly the even permutations
assert {x for x in A4p} == {x for x in S4.el if cycle_type(x) in ((1, 1, 1, 1), (3, 1), (2, 2))}
assert all(x in sq4 for x in A4p)                               # every even permutation of S_4 is a square
assert pmul(P([[1, 2, 3, 4]], 4), P([[1, 2, 3, 4]], 4)) == P([[1, 3], [2, 4]], 4)
assert pmul(P([[1, 3, 2, 4]], 4), P([[1, 3, 2, 4]], 4)) == P([[1, 2], [3, 4]], 4)
assert pmul(P([[1, 2, 4, 3]], 4), P([[1, 2, 4, 3]], 4)) == P([[1, 4], [2, 3]], 4)
assert all(pmul(P([[a, c, b]], 4), P([[a, c, b]], 4)) == P([[a, b, c]], 4) for a, b, c in [(1, 2, 3), (1, 2, 4), (2, 3, 4), (1, 3, 4)])
A4xC2 = dprod(alt(4), cyclic(2))
assert len(A4xC2.el) == 24
assert A4xC2.index_two() == {frozenset(x for x in A4xC2.el if x[1] == 0)}
assert len(homs_to_c2(alt(4))) == 1
done("x.grp.cosets.index-two.06")

# x.grp.cosets.index-two.09: the flawed proof for index 3, in S_3
assert S3.left(t13, K) == frozenset([t13, c123]) and S3.right(K, t13) == frozenset([t13, c132])
assert S3.el - K == frozenset([t13, t23, c123, c132])
assert S3.left(t13, K) != S3.right(K, t13)
assert S3.left(t13, K) <= S3.el - K and S3.right(K, t13) <= S3.el - K and len(S3.el - K) == 4
done("x.grp.cosets.index-two.09")

# x.grp.cosets.index-two.12: A_5 and the symmetric groups
A5 = alt(5)
assert len(A5.el) == 60
odd = [x for x in A5.el if A5.order(x) % 2 == 1]
assert len(odd) == 45 and sum(1 for x in odd if A5.order(x) == 3) == 20 and sum(1 for x in odd if A5.order(x) == 5) == 24
assert 45 > 30
assert [phi for phi in homs_to_c2(A5) if -1 in phi.values()] == []
for n in range(2, 6):
    Sn = sym(n)
    nontrivial = [phi for phi in homs_to_c2(Sn) if -1 in phi.values()]
    assert len(nontrivial) == 1 and all(nontrivial[0][x] == sign(x) for x in Sn.el)
done("x.grp.cosets.index-two.12 (instances only)")

# x.grp.cosets.index-two.13: squares in A_4
assert P([[1, 2], [3, 4]], 4) not in A4.squares()
done("x.grp.cosets.index-two.13 (the claim about A_4 only)")

# x.grp.cosets.index-two.14: example hunt
D6 = BY["D6"]
P4 = frozenset([(0, 0), (3, 0), (0, 1), (3, 1)])               # e, r^3, s, r^3 s
assert P4 in D6.subgroups() and len(D6.el) // len(P4) == 3 and not D6.is_normal(P4)
conjs = {frozenset(D6.conj(g, x) for x in P4) for g in D6.el}
assert len(conjs) == 3
rP = frozenset([(0, 0), (3, 0), (2, 1), (5, 1)])                # e, r^3, r^2 s, r^5 s
r2P = frozenset([(0, 0), (3, 0), (4, 1), (1, 1)])               # e, r^3, r^4 s, r s
assert frozenset(D6.conj((1, 0), x) for x in P4) == rP and frozenset(D6.conj((2, 0), x) for x in P4) == r2P
assert conjs == {P4, rP, r2P}
assert all(frozenset(D6.conj(D6.mul(D6.power((1, 0), j), p), x) for x in P4) ==
           frozenset(D6.conj(D6.power((1, 0), j), x) for x in P4) for j in range(3) for p in P4)
assert D6.el == frozenset(D6.mul(D6.power((1, 0), j), p) for j in range(3) for p in P4)
assert len(St4) == 6 and len(S4.el) // len(St4) == 4 and not S4.is_normal(St4)
assert D6.mul((3, 0), (0, 1)) == D6.mul((0, 1), (3, 0)) and D6.conj((1, 0), (0, 1)) == (2, 1)
t34 = P([[3, 4]], 4)
assert pmul(t34, pmul(P([[1, 2, 3]], 4), t34)) == P([[1, 2, 4]], 4) and P([[1, 2, 4]], 4)[3] != 3
St3 = frozenset(x for x in S4.el if x[2] == 2)
assert frozenset(pmul(t34, pmul(x, t34)) for x in St4) == St3 != St4
assert SL23.index_two() == set()
# the orders found from the trace by Cayley-Hamilton, x^2 - (tr x) x + I = 0
I2 = ((1, 0), (0, 1))
minus = ((2, 0), (0, 2))
tr = lambda x: (x[0][0] + x[1][1]) % 3
neg3 = lambda x: tuple(tuple((-c) % 3 for c in row) for row in x)
assert all(matmul(x, x, 3) == tuple(tuple(((tr(x) * x[i][j]) - I2[i][j]) % 3 for j in range(2)) for i in range(2))
           for x in SL23.el)
# the direct 2 x 2 check x^2 - (a + d) x + (ad - bc) I = 0, for all 81 matrices over F_3 (round 2)
for a, b, c, d in product(range(3), repeat=4):
    x = ((a, b), (c, d))
    x2 = matmul(x, x, 3)
    assert all((x2[i][j] - (a + d) * x[i][j] + (a * d - b * c) * I2[i][j]) % 3 == 0
               for i in range(2) for j in range(2))
byt = {t: [x for x in SL23.el if tr(x) == t] for t in range(3)}
assert len(byt[0]) == 6 and len(byt[1]) == 9 and len(byt[2]) == 9
assert all(matmul(x, x, 3) == minus and SL23.order(x) == 4 for x in byt[0])
assert all(matmul(x, matmul(x, x, 3), 3) == I2 for x in byt[2]) and tr(I2) == 2
assert all(matmul(x, matmul(x, x, 3), 3) == minus for x in byt[1]) and tr(minus) == 1
assert [x for x in byt[1] if SL23.order(x) == 2] == [minus] and [x for x in byt[2] if SL23.order(x) == 1] == [I2]
assert sorted(neg3(x) for x in byt[1]) == sorted(byt[2])
assert sum(1 for a in range(3) for b in range(3) if (a, b) != (0, 0)) == 8
assert all(sum(1 for c in range(3) for d in range(3) if (a * d - b * c) % 3 == 1) == 3
           for a in range(3) for b in range(3) if (a, b) != (0, 0))
orders = {}
for x in SL23.el:
    orders[SL23.order(x)] = orders.get(SL23.order(x), 0) + 1
assert orders == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
sq = SL23.squares()
assert sq == {x for x in SL23.el if SL23.order(x) in (1, 2, 3)} and len(sq) == 10
forced = sq | {matmul(minus, x, 3) for x in sq}
assert len(forced) == 18 > 12
assert {x for x in SL23.el if SL23.order(x) == 6} == {matmul(minus, x, 3) for x in SL23.el if SL23.order(x) == 3}
done("x.grp.cosets.index-two.14")

# x.grp.cosets.index-two.15: true or false
Kp = frozenset([(0, 0), (0, 1)])                                # {e, s}
assert D4.is_normal(H1) and Kp <= H1 and 2 * len(Kp) == len(H1) and not D4.is_normal(Kp)
assert all(D4.conj(h, x) in Kp for h in H1 for x in Kp) and D4.conj((1, 0), (0, 1)) == (2, 1)
assert {x for x in S3.el if S3.order(x) == 2} == T and len(S3.index_two()) == 1
for G in SMALL:
    if G.index_two():
        assert any(G.order(x) == 2 for x in G.el)
        for H in G.index_two():
            assert all(x in H for x in G.el if G.order(x) == 3)
done("x.grp.cosets.index-two.15")

# x.grp.cosets.index-two.17: classes in a subgroup of index 2
def class_of(G, x, W):
    return frozenset(G.conj(g, x) for g in W)


S5 = sym(5)
A5p = frozenset(x for x in S5.el if sign(x) == 1)
assert A5p == A5.el
for G, Hh in ((S4, A4p), (S5, A5p)):
    for x in Hh:
        CG = frozenset(g for g in G.el if G.conj(g, x) == x)
        big = class_of(G, x, G.el)
        small = class_of(G, x, Hh)
        if CG <= Hh:
            assert 2 * len(small) == len(big)
            g = next(iter(G.el - Hh))
            other = class_of(G, G.conj(g, x), Hh)
            assert small | other == big and not (small & other)
        else:
            assert small == big
c5 = P([[1, 2, 3, 4, 5]], 5)
assert len(class_of(S5, c5, S5.el)) == 24 and len(class_of(S5, c5, A5p)) == 12
c3 = P([[1, 2, 3]], 5)
assert len(class_of(S5, c3, S5.el)) == 20 and len(class_of(S5, c3, A5p)) == 20
assert P([[4, 5]], 5) in frozenset(g for g in S5.el if S5.conj(g, c3) == c3)
c3_4 = P([[1, 2, 3]], 4)
assert len(class_of(S4, c3_4, S4.el)) == 8 and len(class_of(S4, c3_4, A4p)) == 4
v = P([[1, 2], [3, 4]], 4)
assert len(class_of(S4, v, S4.el)) == 3 == len(class_of(S4, v, A4p))
assert P([[1, 2]], 4) in frozenset(g for g in S4.el if S4.conj(g, v) == v)
assert frozenset(g for g in S4.el if S4.conj(g, c3_4) == c3_4) <= A4p
assert frozenset(g for g in S4.el if S4.conj(g, c3_4) == c3_4) == S4.gen([c3_4])
assert frozenset(g for g in S5.el if S5.conj(g, c5) == c5) == S5.gen([c5]) and S5.gen([c5]) <= A5p
assert sign(P([[4, 5]], 5)) == -1 and sign(P([[1, 2]], 4)) == -1
done("x.grp.cosets.index-two.17")

# x.grp.cosets.index-two.18: the table for orders up to 12
table = {G.name: len(G.index_two()) for G in SMALL}
assert table == {"C1": 0, "C2": 1, "C3": 0, "C4": 1, "C5": 0, "C6": 1, "C7": 0, "C8": 1, "C9": 0,
                 "C10": 1, "C11": 0, "C12": 1, "C2xC2": 3, "S3": 1, "C4xC2": 3, "C2xC2xC2": 7,
                 "D4": 3, "Q8": 3, "C3xC3": 0, "D5": 1, "C6xC2": 3, "A4": 0, "D6": 3, "Dic3": 1}
for G in SMALL:
    if len(G.el) % 2 == 1:
        assert table[G.name] == 0
    Q = G.gen(G.squares())
    idx = len(G.el) // len(Q)
    assert table[G.name] == idx - 1 and idx & (idx - 1) == 0           # 2^k - 1, with 2^k = [G : squares]
Qof = {G.name: G.gen(G.squares()) for G in SMALL}
assert Qof["C4xC2"] == {(0, 0), (2, 0)} and Qof["D4"] == {(0, 0), (2, 0)} and Qof["Q8"] == {one, mone}
assert Qof["D6"] == {(0, 0), (2, 0), (4, 0)} and len(Qof["C6xC2"]) == 3
assert all(BY["C6xC2"].order(x) in (1, 3) for x in Qof["C6xC2"])
assert Qof["S3"] == A3
assert Qof["D5"] == {(k, 0) for k in range(5)} and Qof["C2xC2xC2"] == {BY["C2xC2xC2"].e}
dic = BY["Dic3"]
assert len(Qof["Dic3"]) == 6 and Qof["Dic3"] == dic.gen([(1, 0), (0, 2)])
assert dic.order((1, 0)) == 3 and dic.order((0, 1)) == 4 and dic.conj((0, 1), (1, 0)) == dic.inv((1, 0))
assert Qof["A4"] == BY["A4"].el and Qof["C3xC3"] == BY["C3xC3"].el
done("x.grp.cosets.index-two.18")

# x.grp.cosets.index-two.19: a normal subgroup of H and its conjugate
N = Kp
assert all(D4.conj(h, x) in N for h in H1 for x in N)                 # N normal in H1
r_el = (1, 0)
gN = frozenset(D4.conj(r_el, x) for x in N)
assert gN == frozenset([(0, 0), (2, 1)])                              # {e, r^2 s}
assert all(D4.conj(h, x) in gN for h in H1 for x in gN)
assert N & gN == {D4.e}
done("x.grp.cosets.index-two.19")

# x.grp.cosets.index-two.20: instances of the count 2^k - 1 (the general claim is proved, not checked)
for G in SMALL + [A4xC2, SL23, dihedral(7), dihedral(8)]:
    Q = G.gen(G.squares())
    assert G.is_normal(Q)
    idx = len(G.el) // len(Q)
    assert (len(G.index_two()) == 0) == (Q == G.el)
    assert len(G.index_two()) == idx - 1
done("x.grp.cosets.index-two.20 (instances only)")

# x.grp.cosets.index-two.21: where the proofs fail for index 3, in S_3
assert S3.left(t13, K) == frozenset([t13, c123])
assert pmul(t13, pmul(t12, t13)) == t23 and t23 not in K and t23 not in S3.left(t13, K)
assert S3.left(t13, K) == frozenset([t13, c123]) and t23 in S3.left(t23, K)
assert len(S3.left_cosets(K)) == 3 and S3.left(t13, K) != S3.el - K   # gK is not the complement
assert S3.left_cosets(K) == {K, frozenset([t13, c123]), frozenset([t23, c132])}   # Proof A: three cosets
assert S3.right(K, t13) == frozenset([t13, c132]) != S3.left(t13, K)                 # Kg is the other half
# the action of S_3 on its three cosets of K: (1 2) fixes K and moves the two other cosets
cos = list(S3.left_cosets(K))
moved = [C for C in cos if S3.left(t12, C) != C]
assert len(cos) == 3 and len(moved) == 2
assert S3.left(t23, K) == frozenset([t23, c132]) and pmul(t12, t13) == c132 and S3.left(c132, K) == S3.left(t23, K)
for n in (3, 4, 5):
    Sn = sym(n)
    Stn = frozenset(x for x in Sn.el if x[n - 1] == n - 1)
    swap = P([[1, n]], n)
    assert len(Sn.el) // len(Stn) == n and not Sn.is_normal(Stn)
    assert frozenset(Sn.conj(swap, x) for x in Stn) == frozenset(x for x in Sn.el if x[0] == 0)
done("x.grp.cosets.index-two.21")

# x.grp.cosets.index-two.05: the subgroups of index 2 of D_n, for 3 <= n <= 12 (instances only)
for n in range(3, 13):
    Dn = dihedral(n)
    rotn = frozenset((k, 0) for k in range(n))
    if n % 2:
        assert Dn.index_two() == {rotn}
    else:
        A = frozenset((k, f) for k in range(0, n, 2) for f in (0, 1))
        B = frozenset([(k, 0) for k in range(0, n, 2)] + [(k, 1) for k in range(1, n, 2)])
        assert Dn.index_two() == {rotn, A, B}
done("x.grp.cosets.index-two.05 (instances only)")

# x.grp.cosets.index-two.16: instances of order 2m, m odd (the general claim is proved, not checked)
for G in [BY["C2"], BY["C6"], BY["S3"], BY["C10"], BY["D5"], dihedral(7), dihedral(9), cyclic(14)]:
    els = sorted(G.el, key=repr)
    pos = {x: i for i, x in enumerate(els)}
    t = next(x for x in els if G.order(x) == 2)
    lam = tuple(pos[G.mul(t, x)] for x in els)
    assert all(lam[i] != i for i in range(len(els))) and sign(lam) == -1
    assert G.index_two()
done("x.grp.cosets.index-two.16 (instances only)")
