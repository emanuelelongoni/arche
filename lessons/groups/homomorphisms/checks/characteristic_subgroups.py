"""Checks of the concrete claims in 11-characteristic-subgroups.md.

Run from the cluster directory: python3 checks/characteristic_subgroups.py
Plain Python, no libraries. Permutations are tuples on the points 1..n and compose
right to left, as in the lesson: mul(p, q) applies q first, then p.

Every group is turned into a Cayley table on the indices 0..|G|-1. Automorphisms and
endomorphisms are found by brute force over the images of a generating set, so every
count below is a count of all of them, not a sample.
"""
from itertools import product

# ---------------------------------------------------------------------------
# Permutations


def ident(n):
    return tuple(range(1, n + 1))


def mul(p, q):
    """p after q: (pq)(i) = p(q(i))."""
    return tuple(p[q[i] - 1] for i in range(len(q)))


def cyc(n, *cycles):
    """The product of the given cycles on the points 1..n."""
    p = ident(n)
    for c in cycles:
        q = list(ident(n))
        for i, a in enumerate(c):
            q[a - 1] = c[(i + 1) % len(c)]
        p = mul(p, tuple(q))
    return p


def closure(gens, n):
    e = ident(n)
    elts, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul(g, x)
            if y not in elts:
                elts.add(y)
                frontier.append(y)
    return sorted(elts)


# ---------------------------------------------------------------------------
# Groups as Cayley tables


class Group:
    def __init__(self, name, elts, mulf, e):
        self.name = name
        self.elts = list(elts)
        self.index = {x: i for i, x in enumerate(self.elts)}
        self.n = len(self.elts)
        self.t = [[self.index[mulf(a, b)] for b in self.elts] for a in self.elts]
        self.e = self.index[e]
        self.inv = [next(j for j in range(self.n) if self.t[i][j] == self.e) for i in range(self.n)]
        self.gens = self._generators()
        self._subs = None

    @classmethod
    def perm(cls, name, n, gens):
        return cls(name, closure(gens, n), mul, ident(n))

    def el(self, x):
        return self.index[x]

    def m(self, *xs):
        out = self.e
        for x in xs:
            out = self.t[out][x]
        return out

    def power(self, x, k):
        out = self.e
        for _ in range(k % self.order(x) if self.order(x) else k):
            out = self.t[out][x]
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.t[y][x], k + 1
        return k

    def gen(self, xs):
        s, frontier = {self.e}, [self.e]
        xs = list(xs)
        while frontier:
            y = frontier.pop()
            for x in xs:
                z = self.t[x][y]
                if z not in s:
                    s.add(z)
                    frontier.append(z)
        return frozenset(s)

    def _generators(self):
        gens, cur = [], frozenset([self.e])
        while len(cur) < self.n:
            best = max((x for x in range(self.n) if x not in cur), key=lambda x: (len(self.gen(gens + [x])), -x))
            gens.append(best)
            cur = self.gen(gens)
        return gens

    def subgroups(self):
        if self._subs is None:
            subs = {self.gen([x]) for x in range(self.n)}
            changed = True
            while changed:
                changed = False
                for a in list(subs):
                    for b in list(subs):
                        c = self.gen(a | b)
                        if c not in subs:
                            subs.add(c)
                            changed = True
            self._subs = sorted(subs, key=lambda s: (len(s), sorted(s)))
        return self._subs

    def conj(self, g, x):
        return self.m(g, x, self.inv[g])

    def is_normal(self, h, within=None):
        within = range(self.n) if within is None else within
        return all(self.conj(g, x) in h for g in within for x in h)

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.t[z][g] == self.t[g][z] for g in range(self.n)))

    def centraliser(self, h):
        return frozenset(g for g in range(self.n) if all(self.t[g][x] == self.t[x][g] for x in h))

    def normaliser(self, h):
        return frozenset(g for g in range(self.n) if frozenset(self.conj(g, x) for x in h) == h)

    def is_abelian(self):
        return all(self.t[a][b] == self.t[b][a] for a in range(self.n) for b in range(self.n))


def homs(G, H):
    """All homomorphisms G -> H, each as a tuple of images indexed by the elements of G."""
    out = []
    for imgs in product(range(H.n), repeat=len(G.gens)):
        f = {G.e: H.e}
        frontier, ok = [G.e], True
        while frontier and ok:
            x = frontier.pop()
            for g, a in zip(G.gens, imgs):
                y, v = G.t[g][x], H.t[a][f[x]]
                if y in f:
                    if f[y] != v:
                        ok = False
                        break
                else:
                    f[y] = v
                    frontier.append(y)
        if not ok:
            continue
        f = tuple(f[i] for i in range(G.n))
        if all(f[G.t[a][b]] == H.t[f[a]][f[b]] for a in range(G.n) for b in range(G.n)):
            out.append(f)
    return out


def ends(G):
    if not hasattr(G, "_ends"):
        G._ends = homs(G, G)
        G._auts = [f for f in G._ends if len(set(f)) == G.n]
    return G._ends


def auts(G):
    ends(G)
    return G._auts


def image(f, s):
    return frozenset(f[x] for x in s)


def characteristic(G, h):
    return all(image(f, h) <= h for f in auts(G))


def fully_invariant(G, h):
    return all(image(f, h) <= h for f in ends(G))


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# The groups of order at most 12, and S_4

def cyclic(n):
    return Group.perm(f"C{n}", n, [cyc(n, tuple(range(1, n + 1)))])


C = {n: cyclic(n) for n in range(1, 13)}
V4 = Group.perm("V4", 4, [cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4))])
S3 = Group.perm("S3", 3, [cyc(3, (1, 2, 3)), cyc(3, (1, 2))])
C2C4 = Group.perm("C2xC4", 6, [cyc(6, (1, 2)), cyc(6, (3, 4, 5, 6))])
C2C2C2 = Group.perm("C2^3", 6, [cyc(6, (1, 2)), cyc(6, (3, 4)), cyc(6, (5, 6))])
r4, s4 = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = Group.perm("D4", 4, [r4, s4])
qi, qj = cyc(8, (1, 2, 3, 4), (5, 6, 7, 8)), cyc(8, (1, 5, 3, 7), (2, 8, 4, 6))
Q8 = Group.perm("Q8", 8, [qi, qj])
C3C3 = Group.perm("C3xC3", 6, [cyc(6, (1, 2, 3)), cyc(6, (4, 5, 6))])
D5 = Group.perm("D5", 5, [cyc(5, (1, 2, 3, 4, 5)), cyc(5, (2, 5), (3, 4))])
C2C6 = Group.perm("C2xC6", 8, [cyc(8, (1, 2)), cyc(8, (3, 4, 5, 6, 7, 8))])
A4 = Group.perm("A4", 4, [cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))])
# C_2 x S_3: the factor C_2 on the points 1, 2 and S_3 on the points 3, 4, 5
C2S3 = Group.perm("C2xS3", 5, [cyc(5, (1, 2)), cyc(5, (3, 4, 5)), cyc(5, (3, 4))])
D6 = Group.perm("D6", 6, [cyc(6, (1, 2, 3, 4, 5, 6)), cyc(6, (2, 6), (3, 5))])
DIC3 = Group.perm("Dic3", 7, [cyc(7, (1, 2, 3)), cyc(7, (2, 3), (4, 5, 6, 7))])
S4 = Group.perm("S4", 4, [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))])

UP_TO_12 = [C[1], C[2], C[3], C[4], V4, C[5], C[6], S3, C[7], C[8], C2C4, C2C2C2, D4, Q8,
            C[9], C3C3, C[10], D5, C[11], C[12], C2C6, A4, C2S3, DIC3]


def profile(G):
    return (G.n, G.is_abelian(), tuple(sorted(G.order(x) for x in range(G.n))))


# The list has the right orders and no two of its groups are isomorphic (different
# order profiles or abelian against non-abelian); that it is complete is the
# classification of the groups of order at most 12, which the lesson cites.
assert [G.n for G in UP_TO_12] == [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 12, 12, 12]
assert len({profile(G) for G in UP_TO_12}) == len(UP_TO_12)
assert Q8.n == 8 and sum(1 for x in range(8) if Q8.order(x) == 2) == 1 and not Q8.is_abelian()
assert DIC3.n == 12 and sum(1 for x in range(12) if DIC3.order(x) == 2) == 1 and not DIC3.is_abelian()
# C_2 x S_3 is D_6: an isomorphism exists
assert any(len(set(f)) == 12 for f in homs(C2S3, D6))
print("ok model: the 24 groups of order at most 12 are pairwise non-isomorphic; C2 x S3 is isomorphic to D6")

# ---------------------------------------------------------------------------
# Names of elements used in the lesson

d = D4.el
R, S, E4 = d(r4), d(s4), D4.e
R2, R3 = D4.m(R, R), D4.m(R, R, R)
RS, R2S, R3S = D4.m(R, S), D4.m(R2, S), D4.m(R3, S)
ALL4 = frozenset(range(8))
ROT = frozenset([E4, R, R2, R3])
KLEIN1 = frozenset([E4, R2, S, R2S])
KLEIN2 = frozenset([E4, R2, RS, R3S])
ZD4 = frozenset([E4, R2])
TRIV4 = frozenset([E4])


def d4_map(img_r, img_s, among=None):
    """The endomorphism of D4 with r -> img_r, s -> img_s, if there is one."""
    for f in (ends(D4) if among is None else among):
        if f[R] == img_r and f[S] == img_s:
            return f
    return None


def sub(G, h):
    """The subgroup h of G as a group in its own right."""
    return Group(G.name + "-sub", sorted(h), lambda x, y: G.t[x][y], G.e)


sol = lambda G, m: frozenset(x for x in range(G.n) if G.power(x, m) == G.e)
squares = lambda G: frozenset(G.power(x, 2) for x in range(G.n))


def power_subgroup(G, k):
    return G.gen([G.power(x, k) for x in range(G.n)])


s3 = S3.el
T12, T13, T23 = s3(cyc(3, (1, 2))), s3(cyc(3, (1, 3))), s3(cyc(3, (2, 3)))
C123 = s3(cyc(3, (1, 2, 3)))
A3 = S3.gen([C123])

# --- grp.homs.pair-rotations-and-cubes -----------------------------------------
orders = {x: D4.order(x) for x in range(8)}
assert orders[E4] == 1 and orders[R] == orders[R3] == 4 and orders[R2] == 2
assert all(orders[x] == 2 for x in (S, RS, R2S, R3S))
assert [h for h in D4.subgroups() if len(h) == 4 and any(D4.order(x) == 4 for x in h)] == [ROT]
assert len(auts(D4)) == 8 and all(f[R] in (R, R3) and image(f, ROT) == ROT for f in auts(D4))
tau = d4_map(R, RS, auts(D4))
assert tau is not None
assert image(tau, frozenset([E4, S])) == frozenset([E4, RS])
assert image(tau, KLEIN1) == KLEIN2 and D4.is_normal(KLEIN1)
assert sol(S3, 3) == A3 and A3 == frozenset([S3.e, C123, S3.m(C123, C123)])
assert all(S3.power(t, 3) == t != S3.e for t in (T12, T13, T23))
assert all(image(f, A3) <= A3 for f in auts(S3))
assert S3.conj(T13, T12) == T23
done("grp.homs.pair-rotations-and-cubes")

# --- grp.homs.eg-six-small-groups ------------------------------------------------
table = {}
for G in [V4, C[4], S3, D4, Q8, A4]:
    subs = G.subgroups()
    nor = [h for h in subs if G.is_normal(h)]
    ch = [h for h in subs if characteristic(G, h)]
    fi = [h for h in subs if fully_invariant(G, h)]
    table[G.name] = (len(auts(G)), len(subs), len(nor), len(ch), len(fi), sorted(len(h) for h in ch))
assert table == {
    "V4": (6, 5, 5, 2, 2, [1, 4]),
    "C4": (2, 3, 3, 3, 3, [1, 2, 4]),
    "S3": (6, 6, 3, 3, 3, [1, 3, 6]),
    "D4": (8, 10, 6, 4, 3, [1, 2, 4, 8]),
    "Q8": (24, 6, 6, 3, 3, [1, 2, 8]),
    "A4": (24, 10, 3, 3, 3, [1, 4, 12]),
}, table
assert set(h for h in D4.subgroups() if characteristic(D4, h)) == {TRIV4, ZD4, ROT, ALL4}
assert set(h for h in D4.subgroups() if fully_invariant(D4, h)) == {TRIV4, ZD4, ALL4}
assert set(h for h in D4.subgroups() if D4.is_normal(h)) == {TRIV4, ZD4, ROT, KLEIN1, KLEIN2, ALL4}
assert D4.centre() == ZD4 == squares(D4)
assert Q8.centre() == squares(Q8) and len(Q8.centre()) == 2
for n_ in (1, 2, 4):
    assert sol(C[4], n_) in C[4].subgroups() and len(sol(C[4], n_)) == n_
assert all(len([h for h in C[4].subgroups() if len(h) == k]) == 1 for k in (1, 2, 4))
assert [h for h in S3.subgroups() if len(h) == 3] == [A3]
VA4 = frozenset(x for x in range(12) if A4.power(x, 2) == A4.e)
assert len(VA4) == 4 and VA4 in A4.subgroups() and power_subgroup(A4, 3) == VA4
# the A_4 row: subgroups by order 1, 3 of order 2, 4 of order 3, 1 of order 4, none of order 6, A_4
assert sorted(len(h) for h in A4.subgroups()) == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12]
assert all(len(h) != 3 or len([x for x in h if A4.order(x) == 3]) == 2 for h in A4.subgroups())
three = [x for x in range(12) if A4.order(x) == 3]
assert len(three) == 8 and all(A4.power(A4.power(x, 2), 2) == x for x in three)
_a4 = A4.el
_c123, _c132, _c142 = _a4(cyc(4, (1, 2, 3))), _a4(cyc(4, (1, 3, 2))), _a4(cyc(4, (1, 4, 2)))
assert A4.conj(_a4(cyc(4, (1, 2), (3, 4))), _c123) == _c142 and _c142 not in A4.gen([_c123])
assert A4.gen([_c123]) == frozenset([A4.e, _c123, _c132])
assert all(not A4.is_normal(h) for h in A4.subgroups() if len(h) in (2, 3))
# the count of automorphisms of S_3: the transpositions generate, the conjugations are distinct
trans3 = [x for x in range(6) if S3.order(x) == 2]
assert len(trans3) == 3 and S3.gen(trans3) == frozenset(range(6)) and len(S3.centre()) == 1
assert len({tuple(S3.conj(g, x) for x in range(6)) for g in range(6)}) == 6
# the count of automorphisms of A_4: two generators, at most 8 * 3 images, 24 distinct conjugations from S_4
_g3, _g2 = _c123, _a4(cyc(4, (1, 2), (3, 4)))
assert A4.gen([_g3, _g2]) == frozenset(range(12))
assert len([x for x in range(12) if A4.order(x) == 2]) == 3
_A4in4 = frozenset(S4.el(p_) for p_ in A4.elts)
assert all(frozenset(S4.conj(g, x) for x in _A4in4) == _A4in4 for g in range(24))
assert len({tuple(S4.conj(g, x) for x in sorted(_A4in4)) for g in range(24)}) == 24
_s123, _s124 = S4.el(cyc(4, (1, 2, 3))), S4.el(cyc(4, (1, 2, 4)))
assert S4.centraliser([_s123]) == S4.gen([_s123]) and len(S4.centraliser([_s123])) == 3
assert len([x for x in range(24) if S4.order(x) == 3]) == 8
assert S4.centraliser([_s123]) & S4.centraliser([_s124]) == frozenset([S4.e])
done("grp.homs.eg-six-small-groups")

# --- grp.homs.eg-dihedral-and-quaternion ----------------------------------------
assert image(tau, KLEIN2) == KLEIN1 and image(tau, ROT) == ROT
assert tau[RS] == R2S and tau[R3S] == S and tau[R2S] == R3S and tau[R2] == R2
assert D4.is_normal(KLEIN2) and not characteristic(D4, KLEIN1) and not characteristic(D4, KLEIN2)
qn = Q8.el
I, J = qn(qi), qn(qj)
K = Q8.m(I, J)
MINUS = Q8.m(I, I)
assert Q8.order(J) == 4 and Q8.m(K, K) == Q8.m(J, J) == MINUS
assert Q8.conj(K, J) == Q8.inv[J] == Q8.m(MINUS, J)
assert Q8.gen([J, K]) == frozenset(range(8))
rot = [f for f in auts(Q8) if f[I] == J and f[J] == K]
assert len(rot) == 1 and rot[0][K] == I
cyc4 = [Q8.gen([x]) for x in (I, J, K)]
f = rot[0]
assert image(f, cyc4[0]) == cyc4[1] and image(f, cyc4[1]) == cyc4[2] and image(f, cyc4[2]) == cyc4[0]
assert all(Q8.is_normal(h) for h in cyc4) and len(auts(Q8)) == 24
done("grp.homs.eg-dihedral-and-quaternion")

# --- grp.homs.eg-alternating-four -----------------------------------------------
a = A4.el
c123 = a(cyc(4, (1, 2, 3)))
x1, x2, x3 = a(cyc(4, (1, 2), (3, 4))), a(cyc(4, (1, 3), (2, 4))), a(cyc(4, (1, 4), (2, 3)))
assert VA4 == frozenset([A4.e, x1, x2, x3])
assert sum(1 for x in range(12) if A4.order(x) == 3) == 8
assert [h for h in A4.subgroups() if len(h) == 4] == [VA4]
assert A4.conj(c123, x1) == x3 and A4.conj(c123, x3) == x2 and A4.conj(c123, x2) == x1
assert all(not A4.is_normal(frozenset([A4.e, x])) for x in (x1, x2, x3))
assert A4.centraliser(VA4) == VA4 and len(auts(V4)) == 6
done("grp.homs.eg-alternating-four")

# --- grp.homs.eg-n-over-c-in-d4 -------------------------------------------------
S2 = frozenset([E4, S])
rows = {}
for nm, h in (("rot", ROT), ("Z", ZD4), ("s", S2), ("K1", KLEIN1)):
    N, Cc = D4.normaliser(h), D4.centraliser(h)
    assert Cc <= N
    rows[nm] = (N, Cc, len(N) // len(Cc), len(auts(sub(D4, h))))
assert rows["rot"] == (ALL4, ROT, 2, 2)
assert rows["Z"] == (ALL4, ALL4, 1, 1)
assert rows["s"] == (KLEIN1, KLEIN1, 1, 1)
assert rows["K1"] == (ALL4, KLEIN1, 2, 6)
assert all(D4.m(R, x) != D4.m(x, R) for x in (S, RS, R2S, R3S))
assert D4.conj(S, R) == R3 and D4.conj(R, R2) == R2 and D4.conj(R, S) == R2S
done("grp.homs.eg-n-over-c-in-d4")

# --- grp.homs.false-normal-is-characteristic ------------------------------------
for G in UP_TO_12:
    if G.n < 4:
        assert all(characteristic(G, h) for h in G.subgroups())
assert all(characteristic(C[4], h) for h in C[4].subgroups())
v = V4.el
y1, y2, y3 = v(cyc(4, (1, 2), (3, 4))), v(cyc(4, (1, 3), (2, 4))), v(cyc(4, (1, 4), (2, 3)))
swap = [f for f in auts(V4) if f[y1] == y2 and f[y2] == y1]
assert len(swap) == 1 and swap[0][y3] == y3
assert V4.is_normal(frozenset([V4.e, y1])) and image(swap[0], frozenset([V4.e, y1])) == frozenset([V4.e, y2])
assert len(auts(V4)) == 6 and all(len({f[x] for x in range(4)}) == 4 for f in auts(V4))
done("grp.homs.false-normal-is-characteristic")

# --- grp.homs.false-normality-transitive ----------------------------------------
assert KLEIN1.issuperset(S2) and sub(D4, KLEIN1).is_normal(frozenset(sub(D4, KLEIN1).el(x) for x in S2))
assert D4.is_normal(KLEIN1) and not D4.is_normal(S2) and D4.conj(R, S) == R2S


def has_nn_witness(G):
    for h in G.subgroups():
        if not G.is_normal(h):
            continue
        for k in G.subgroups():
            if k <= h and G.is_normal(k, within=h) and not G.is_normal(k):
                return True
    return False


wit = [G.name for G in UP_TO_12 if G.n <= 8 and has_nn_witness(G)]
assert wit == ["D4"], wit
done("grp.homs.false-normality-transitive")

# --- grp.homs.false-normal-in-characteristic ------------------------------------
Kx = frozenset([A4.e, x1])
assert characteristic(A4, VA4) and A4.is_normal(Kx, within=VA4) and not A4.is_normal(Kx)
assert image([A4.conj(c123, z) for z in range(12)], Kx) == frozenset([A4.e, x3])
witness = []
for G in UP_TO_12:
    if any(k <= h and G.is_normal(k, within=h) and not G.is_normal(k)
           for h in G.subgroups() if characteristic(G, h) for k in G.subgroups()):
        witness.append((G.n, G.name))
assert min(witness)[0] == 12 and (12, "A4") in witness
# the argument that nothing smaller works
assert {G.name for G in UP_TO_12 if G.n < 12 and not G.is_abelian()} == {"S3", "D4", "Q8", "D5"}
assert all(Q8.is_normal(h) for h in Q8.subgroups())
for G in (S3, D4, D5):
    rot = next(h for h in G.subgroups() if len(h) == G.n // 2 and any(G.order(x) == G.n // 2 for x in h))
    assert all(h <= rot for h in G.subgroups() if characteristic(G, h) and h != frozenset(range(G.n)))
    refl = [x for x in range(G.n) if x not in rot]
    assert all(G.order(x) == 2 for x in refl)
    assert all(not G.is_normal(G.gen([x])) for x in refl)
# in D_5 a subgroup containing a reflection is generated by it or is D_5
rot5 = next(h for h in D5.subgroups() if len(h) == 5)
assert all(len(h) in (2, 10) for h in D5.subgroups() if not h <= rot5)
# conjugation by (1 2 3) restricted to V is not the identity
assert any(A4.conj(c123, z) != z for z in VA4)
done("grp.homs.false-normal-in-characteristic")

# --- grp.homs.false-characteristic-through-normal -------------------------------
Ha = frozenset([V4.e, y1])
assert characteristic(sub(V4, Ha), frozenset(range(2))) and V4.is_normal(Ha) and not characteristic(V4, Ha)
done("grp.homs.false-characteristic-through-normal")

# --- grp.homs.false-characteristic-is-fully-invariant ---------------------------
first = [G.name for G in UP_TO_12 if any(characteristic(G, h) and not fully_invariant(G, h) for h in G.subgroups())]
assert all(G.n >= 8 for G in UP_TO_12 if G.name in first)
assert [G.name for G in UP_TO_12 if G.n == 8 and G.name in first] == ["D4"]
phi = d4_map(S, S)
assert phi is not None and R not in KLEIN2 and S not in KLEIN2
assert {x for x in range(8) if phi[x] == E4} == KLEIN2
assert image(phi, ROT) == S2 and not image(phi, ROT) <= ROT
# the centre of C2 x S3
bad = [G.name for G in UP_TO_12 if not fully_invariant(G, G.centre())]
assert bad == ["C2xS3"], bad
# the argument that nothing smaller works: the centre is G, trivial, or generated by the squares
for G in UP_TO_12:
    if G.n < 12:
        Z = G.centre()
        assert Z == frozenset(range(G.n)) or len(Z) == 1 or Z == power_subgroup(G, 2), G.name
        if not G.is_abelian():
            assert (len(Z) == 1) == (G.name in ("S3", "D5")), G.name
assert {G.name for G in UP_TO_12 if G.n == 8 and not G.is_abelian()} == {"D4", "Q8"}
c2s3 = C2S3.el
t = c2s3(cyc(5, (1, 2)))
tau12, tau13 = c2s3(cyc(5, (3, 4))), c2s3(cyc(5, (3, 5)))
assert C2S3.centre() == frozenset([C2S3.e, t])
S3part = C2S3.gen([c2s3(cyc(5, (3, 4, 5))), tau12])
psi = [f for f in ends(C2S3) if f[t] == tau12 and all(f[x] == C2S3.e for x in S3part)]
assert len(psi) == 1 and psi[0][t] not in C2S3.centre()
assert C2S3.m(tau12, tau13) != C2S3.m(tau13, tau12)
assert set(psi[0]) == {C2S3.e, tau12} and tau13 not in set(psi[0])
assert all(C2S3.m(psi[0][t], y) == C2S3.m(y, psi[0][t]) for y in set(psi[0]))
done("grp.homs.false-characteristic-is-fully-invariant")

# --- grp.homs.false-coprime-without-normal ---------------------------------------
assert len(S3.gen([T12])) == 2 and S3.n // 2 == 3 and not S3.is_normal(S3.gen([T12]))
assert len([h for h in S3.subgroups() if len(h) == 2]) == 3
prod = {S3.m(x, y) for x in S3.gen([T12]) for y in S3.gen([T13])}
assert len(prod) == 4
CB = C[4]
b2 = frozenset(CB.power(x, 2) for x in range(4))
assert len(b2) == 2 and characteristic(CB, b2)
done("grp.homs.false-coprime-without-normal")

# --- grp.homs.false-n-over-c-is-aut -----------------------------------------------
full = frozenset(range(4))
assert V4.normaliser(full) == full and V4.centraliser(full) == full and len(auts(V4)) == 6
done("grp.homs.false-n-over-c-is-aut")

# --- x.grp.homs.characteristic-subgroups.01 ----------------------------------------
assert sol(D4, 2) == frozenset([E4, R2, S, RS, R2S, R3S]) and sol(D4, 2) not in D4.subgroups()
assert D4.m(RS, S) == R
assert sol(Q8, 2) == frozenset([Q8.e, MINUS]) and sol(Q8, 2) in Q8.subgroups() and characteristic(Q8, sol(Q8, 2))
c = C2C4.el
ga, gb = c(cyc(6, (1, 2))), c(cyc(6, (3, 4, 5, 6)))
gb2 = C2C4.m(gb, gb)
OMEGA = frozenset([C2C4.e, ga, gb2, C2C4.m(ga, gb2)])
assert sol(C2C4, 2) == OMEGA and OMEGA in C2C4.subgroups() and characteristic(C2C4, OMEGA)
done("x.grp.homs.characteristic-subgroups.01")

# --- x.grp.homs.characteristic-subgroups.04 ----------------------------------------
subs = C2C4.subgroups()
assert len(subs) == 8
B2 = frozenset([C2C4.e, gb2])
ch = {h for h in subs if characteristic(C2C4, h)}
assert ch == {frozenset([C2C4.e]), B2, OMEGA, frozenset(range(8))}
assert ch == {h for h in subs if fully_invariant(C2C4, h)}
assert B2 == squares(C2C4)
assert {x for x in range(8) if C2C4.order(x) == 4} == {gb, C2C4.power(gb, 3), C2C4.m(ga, gb), C2C4.m(ga, C2C4.power(gb, 3))}
f1 = [f for f in auts(C2C4) if f[ga] == ga and f[gb] == C2C4.m(ga, gb)]
assert len(f1) == 1 and image(f1[0], C2C4.gen([gb])) == C2C4.gen([C2C4.m(ga, gb)])
assert image(f1[0], C2C4.gen([C2C4.m(ga, gb)])) == C2C4.gen([gb])
f2 = [f for f in auts(C2C4) if f[ga] == C2C4.m(ga, gb2) and f[gb] == gb]
assert len(f2) == 1 and image(f2[0], C2C4.gen([ga])) == C2C4.gen([C2C4.m(ga, gb2)])
assert image(f2[0], C2C4.gen([C2C4.m(ga, gb2)])) == C2C4.gen([ga])
done("x.grp.homs.characteristic-subgroups.04")

# --- x.grp.homs.characteristic-subgroups.07 ----------------------------------------
s = S4.el
Vs4 = frozenset(s(p) for p in (ident(4), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))))
assert S4.normaliser(Vs4) == frozenset(range(24)) and S4.centraliser(Vs4) == Vs4
assert len(auts(sub(S4, Vs4))) == 6
H4 = S4.gen([s(cyc(4, (1, 2, 3, 4)))])
N4, C4c = S4.normaliser(H4), S4.centraliser(H4)
assert len(N4) == 8 and C4c == H4 and s(cyc(4, (1, 3))) in N4
assert N4 == S4.gen([s(cyc(4, (1, 2, 3, 4))), s(cyc(4, (1, 3)))])
assert sum(1 for x in range(24) if S4.order(x) == 4) == 6
assert len({S4.gen([x]) for x in range(24) if S4.order(x) == 4}) == 3
H3 = S4.gen([s(cyc(4, (1, 2, 3)))])
N3, C3c = S4.normaliser(H3), S4.centraliser(H3)
assert len(N3) == 6 and C3c == H3 and all(S4.elts[x][3] == 4 for x in N3)
assert sum(1 for x in range(24) if S4.order(x) == 3) == 8
assert len({S4.gen([x]) for x in range(24) if S4.order(x) == 3}) == 4
done("x.grp.homs.characteristic-subgroups.07")

# --- x.grp.homs.characteristic-subgroups.09 ----------------------------------------
assert psi[0][t] == tau12 and C2S3.m(psi[0][t], tau13) != C2S3.m(tau13, psi[0][t])
done("x.grp.homs.characteristic-subgroups.09")

# --- x.grp.homs.characteristic-subgroups.14 ----------------------------------------
nc = [G for G in UP_TO_12 if any(G.is_normal(h) and not characteristic(G, h) for h in G.subgroups())]
assert min(G.n for G in nc) == 4 and [G.name for G in nc if G.n == 4] == ["V4"]
cf = [G for G in UP_TO_12 if any(characteristic(G, h) and not fully_invariant(G, h) for h in G.subgroups())]
assert min(G.n for G in cf) == 8 and [G.name for G in cf if G.n == 8] == ["D4"]
assert {G.name for G in UP_TO_12 if G.n < 8} == {"C1", "C2", "C3", "C4", "V4", "C5", "C6", "S3", "C7"}
for n_ in range(1, 9):
    G = C[n_]
    for h in G.subgroups():
        assert h == sol(G, len(h)) and fully_invariant(G, h)
assert [h for h in C2C2C2.subgroups() if characteristic(C2C2C2, h)] == [frozenset([C2C2C2.e]), frozenset(range(8))]
# E = C_2^3: every generating triple is the image of (a, b, c) under exactly one automorphism;
# Aut(E) is transitive on the 7 subgroups of order 2 and on the 7 of order 4
e8 = C2C2C2.el
A_, B_, C_ = e8(cyc(6, (1, 2))), e8(cyc(6, (3, 4))), e8(cyc(6, (5, 6)))
assert all(C2C2C2.order(x) == 2 for x in range(8) if x != C2C2C2.e)
bases = [(x, y, z) for x in range(8) for y in range(8) for z in range(8) if len(C2C2C2.gen([x, y, z])) == 8]
assert sorted((f[A_], f[B_], f[C_]) for f in auts(C2C2C2)) == sorted(bases) and len(bases) == 168
for k in (2, 4):
    subs_k = [h for h in C2C2C2.subgroups() if len(h) == k]
    assert len(subs_k) == 7
    start = subs_k[0]
    assert {image(f, start) for f in auts(C2C2C2)} == set(subs_k)
assert sorted({len(h) for h in C2C2C2.subgroups()}) == [1, 2, 4, 8]
assert set(h for h in Q8.subgroups() if characteristic(Q8, h)) == {frozenset([Q8.e]), Q8.centre(), frozenset(range(8))}
assert Q8.centre() == power_subgroup(Q8, 2)
done("x.grp.homs.characteristic-subgroups.14")

# --- x.grp.homs.characteristic-subgroups.15 ----------------------------------------
got = {G.name: (len(power_subgroup(G, 2)), len(power_subgroup(G, 3))) for G in (S3, D4, Q8, A4, S4)}
assert got == {"S3": (3, 6), "D4": (2, 8), "Q8": (2, 8), "A4": (12, 4), "S4": (12, 24)}, got
issub = {G.name: squares(G) in G.subgroups() for G in (S3, D4, Q8, A4, S4)}
assert issub == {"S3": True, "D4": True, "Q8": True, "A4": False, "S4": True}, issub
assert squares(S3) == A3 and squares(D4) == ZD4 and squares(Q8) == Q8.centre() and len(squares(A4)) == 9
evenS4 = frozenset(i for i, p in enumerate(S4.elts) if sum(1 for x in range(4) for y in range(x + 1, 4) if p[x] > p[y]) % 2 == 0)
assert squares(S4) == evenS4 and len(evenS4) == 12
assert power_subgroup(A4, 3) == VA4 and power_subgroup(S4, 2) == evenS4
quot = {G.name: G.n // len(power_subgroup(G, 2)) for G in (S3, D4, Q8, S4)}
assert quot == {"S3": 2, "D4": 4, "Q8": 4, "S4": 2}
assert all(D4.power(x, 2) in ZD4 for x in range(8)) and all(Q8.power(x, 2) in Q8.centre() for x in range(8))
done("x.grp.homs.characteristic-subgroups.15")

# ---------------------------------------------------------------------------
# Instances of general statements (do not earn the mark script)
from math import gcd
for G in UP_TO_12:
    for h in G.subgroups():
        if G.is_normal(h) and gcd(len(h), G.n // len(h)) == 1:
            assert h == sol(G, len(h))
            assert all(k <= h for k in G.subgroups() if len(h) % len(k) == 0)
            assert characteristic(G, h) and fully_invariant(G, h)
print("ok instances: grp.homs.normal-hall-characteristic and x.grp.homs.characteristic-subgroups.10 on all groups of order at most 12")

for G in UP_TO_12:
    for k in range(1, 7):
        P = power_subgroup(G, k)
        assert fully_invariant(G, P) and G.is_normal(P)
        for h in G.subgroups():
            if G.is_normal(h) and all(G.power(x, k) in h for x in range(G.n)):
                assert P <= h
print("ok instances: grp.homs.power-subgroup-fully-invariant and the conjecture of x.grp.homs.characteristic-subgroups.15, n <= 6, order <= 12")

for G in UP_TO_12:
    if G.is_abelian():
        cyclic_ = any(G.order(x) == G.n for x in range(G.n))
        assert cyclic_ == all(characteristic(G, h) for h in G.subgroups()), G.name
print("ok instances: x.grp.homs.characteristic-subgroups.16 on the abelian groups of order at most 12")
