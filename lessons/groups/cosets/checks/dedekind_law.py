"""Checks of the concrete claims in 06-dedekind-law.md.

Run from the cluster directory: python3 checks/dedekind_law.py
Plain Python, no libraries. Permutations are tuples p with p[i] the image of i, on the
points 0, ..., n-1 here and 1, ..., n in the lesson. Products are composed RIGHT TO LEFT,
as in the lesson: (s t)(i) = s(t(i)). Subgroups of Z are handled through their
positive generators: mZ + nZ = gcd(m, n)Z and mZ meet nZ = lcm(m, n)Z.
"""
from itertools import product
from math import gcd


def lcm(a, b):
    return a * b // gcd(a, b)


def done(unit, note=""):
    print("ok", unit, note)


# ---------------------------------------------------------------------------
# Permutations, with the lesson's conventions.

def comp(s, t):
    """The lesson's product s t: apply t first, then s."""
    return tuple(s[t[i]] for i in range(len(t)))


def cyc(cycles, n):
    """A permutation of 0..n-1 from cycles written with the lesson's points 1..n."""
    p = list(range(n))
    for c in cycles:
        c = [x - 1 for x in c]
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def P(n, *cycles):
    return cyc([list(c) for c in cycles], n)


def generate(gens):
    n = len(gens[0])
    e = tuple(range(n))
    seen, frontier = {e}, [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = comp(g, x)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return frozenset(seen)


def prod(A, B):
    """The product set AB = {ab}."""
    return frozenset(comp(a, b) for a in A for b in B)


class Group:
    """A finite permutation group with its full list of subgroups."""

    def __init__(self, name, gens):
        self.name = name
        self.elements = generate(gens)
        self.e = tuple(range(len(gens[0])))
        self._subs = None

    def closure(self, X):
        return generate(list(X) + [self.e])

    def subgroups(self):
        """Every subgroup is the join of its cyclic subgroups: close the cyclic ones under joins."""
        if self._subs is None:
            subs = {self.closure([g]) for g in self.elements}
            while True:
                new = subs | {self.closure(A | B) for A in subs for B in subs}
                if new == subs:
                    break
                subs = new
            self._subs = sorted(subs, key=len)
        return self._subs

    def is_subgroup(self, A):
        return self.e in A and prod(A, A) <= A

    def join(self, A, B):
        return self.closure(A | B)


def S(n):
    return Group(f"S{n}", [P(n, list(range(1, n + 1))), P(n, (1, 2))])


S3 = S(3)
S4 = S(4)
e3, e4 = S3.e, S4.e

# D_4 as the symmetries of a square with vertices 1, 2, 3, 4 in order.
r = P(4, (1, 2, 3, 4))
s = P(4, (2, 4))
D4 = Group("D4", [r, s])
r2 = comp(r, r)
sr = comp(s, r)
sr2 = comp(s, r2)
assert len(D4.elements) == 8
assert r2 == P(4, (1, 3), (2, 4)) and sr == P(4, (1, 4), (2, 3)) and sr2 == P(4, (1, 3))
assert comp(s, sr) == r and comp(sr, s) == comp(r2, r)  # s(sr) = r, (sr)s = r^3

# V_4 inside S_4.
a, b, c = P(4, (1, 2), (3, 4)), P(4, (1, 3), (2, 4)), P(4, (1, 4), (2, 3))
V4 = frozenset({e4, a, b, c})
assert comp(a, b) == c and S4.is_subgroup(V4)

# Q_8 as a regular permutation group on 8 points: i and j below.
qi = P(8, (1, 2, 4, 7), (3, 6, 8, 5))
qj = P(8, (1, 3, 4, 8), (2, 5, 7, 6))
Q8 = Group("Q8", [qi, qj])


def order_of(p):
    k, q = 1, p
    while q != tuple(range(len(p))):
        q, k = comp(q, p), k + 1
    return k


def is_abelian(G):
    return all(comp(x, y) == comp(y, x) for x in G.elements for y in G.elements)


assert len(Q8.elements) == 8 and not is_abelian(Q8)
assert sum(1 for x in Q8.elements if order_of(x) == 2) == 1  # one involution: Q_8, not D_4

# ---------------------------------------------------------------------------
# Helpers for the law.

def law_sides(H, K, L):
    """H(K meet L) and HK meet L."""
    return prod(H, K & L), prod(H, K) & L


def join_sides(G, H, K, L):
    """<H, K meet L> and <H, K> meet L."""
    return G.join(H, K & L), G.join(H, K) & L


def modular(G):
    subs = G.subgroups()
    for H, L, K in product(subs, subs, subs):
        if H <= L:
            x, y = join_sides(G, H, K, L)
            if x != y:
                return False
    return True


def all_permute(G):
    subs = G.subgroups()
    return all(prod(H, K) == prod(K, H) for H in subs for K in subs)


# ---------------------------------------------------------------------------
# grp.cosets.pair-multiples-and-dihedral-in-s4
# Case 1 in Z: H = 24Z, L = 4Z, K = 18Z.
assert 24 % 4 == 0
assert lcm(18, 4) == 36 and gcd(24, 36) == 12          # K meet L = 36Z, H + 36Z = 12Z
assert gcd(24, 18) == 6 and lcm(6, 4) == 12            # H + K = 6Z, 6Z meet 4Z = 12Z
# 24x + 18y lies in 4Z iff y is even (on a range of x, y).
for x in range(-20, 21):
    for y in range(-20, 21):
        assert ((24 * x + 18 * y) % 4 == 0) == (y % 2 == 0)
# Case 2 in S_4.
D = generate([P(4, (1, 2, 3, 4)), P(4, (1, 3))])
assert D == D4.elements
H = frozenset({e4, P(4, (1, 3))})
K = frozenset(x for x in S4.elements if x[0] == 0)  # the permutations fixing 1
assert len(K) == 6 and S4.is_subgroup(K)
HK = prod(H, K)
assert len(HK) == 12 and HK == frozenset(x for x in S4.elements if x[0] in (0, 2))
assert not S4.is_subgroup(HK)
assert comp(P(4, (1, 3)), P(4, (2, 3))) == P(4, (1, 3, 2)) and P(4, (1, 3, 2)) in HK and P(4, (1, 3)) in HK
assert comp(P(4, (1, 3, 2)), P(4, (1, 3))) == P(4, (1, 2)) and P(4, (1, 2)) not in HK
listed_D = {P(4): 1, P(4, (1, 2, 3, 4)): 2, P(4, (1, 3), (2, 4)): 3, P(4, (1, 4, 3, 2)): 4,
            P(4, (2, 4)): 1, P(4, (1, 3)): 3, P(4, (1, 2), (3, 4)): 2, P(4, (1, 4), (2, 3)): 4}
assert set(listed_D) == D and all(x[0] + 1 == img for x, img in listed_D.items())
assert K & D == frozenset({e4, P(4, (2, 4))})
left, right = law_sides(H, K, D)
target = frozenset({e4, P(4, (1, 3)), P(4, (2, 4)), P(4, (1, 3), (2, 4))})
assert left == right == target and S4.is_subgroup(target)
# used in the comparison after the proofs of the index formula: [HK meet L : H] = 2 = [K meet L : H meet K]
assert len(right) // len(H) == 2 == len(K & D) // len(H & K)
# (after round 2) and [L : HK meet L] = 2 = |LK| / |HK| = 24 / 12, with LK = S_4; [L : H] = 4 = 2 * 2
assert prod(D, K) == S4.elements and len(prod(D, K)) == 24
assert len(D) // len(right) == 2 == len(prod(D, K)) // len(HK)
assert len(D) // len(H) == 4 == (len(D) // len(right)) * (len(right) // len(H))
done("grp.cosets.pair-multiples-and-dihedral-in-s4")

# ---------------------------------------------------------------------------
# Instances of the theorems on every triple of subgroups of the test groups (no unit mark).
C2xC4 = Group("C4xC2", [P(6, (1, 2, 3, 4)), P(6, (5, 6))])
C2cubed = Group("C2^3", [P(6, (1, 2)), P(6, (3, 4)), P(6, (5, 6))])
A4 = Group("A4", [P(4, (1, 2, 3)), P(4, (1, 2), (3, 4))])
D6 = Group("D6", [P(6, (1, 2, 3, 4, 5, 6)), P(6, (2, 6), (3, 5))])
test_groups = [S3, D4, Q8, C2xC4, C2cubed, A4, D6, S4]
count = 0
for G in test_groups:
    subs = G.subgroups()
    for H, L, K in product(subs, subs, subs):
        if not H <= L:
            continue
        count += 1
        x, y = law_sides(H, K, L)
        assert x == y                                           # grp.cosets.dedekind-law (1)
        assert prod(K & L, H) == prod(K, H) & L                 # grp.cosets.dedekind-law (2)
        if L <= prod(H, K):
            assert L == prod(H, K & L)                          # grp.cosets.dedekind-intermediate
        if H & K == L & K and prod(H, K) == prod(L, K):
            assert H == L                                       # grp.cosets.dedekind-cancellation
        if prod(H, K) == prod(K, H):
            assert G.is_subgroup(x)                             # modular identity
            assert G.join(H, K & L) == G.join(H, K) & L
        # index formula: [L:H] |HK| [L meet K : H meet K]... in integers
        assert (len(L) // len(H)) * len(prod(H, K)) * len(H & K) == \
            len(prod(L, K)) * len(L & K)                        # grp.cosets.index-splits-across-a-subgroup
        # Proof B of the law: HK meet L is the union of [K meet L : H meet K] right cosets of H
        assert len(y) == len(H) * (len(K & L) // len(H & K))
done("grp.cosets.dedekind-law", f"(instances only, {count} triples in 8 groups)")
done("grp.cosets.dedekind-intermediate", "(instances only)")
done("grp.cosets.dedekind-cancellation", "(instances only)")
done("grp.cosets.modular-identity-for-permuting-subgroups", "(instances only)")
done("grp.cosets.index-splits-across-a-subgroup", "(instances only)")

# ---------------------------------------------------------------------------
# grp.cosets.eg-gcd-lcm-law-in-z
for a_ in range(1, 61):
    for c_ in range(1, 61):
        if a_ % c_:
            continue
        for b_ in range(1, 61):
            assert gcd(a_, lcm(b_, c_)) == lcm(gcd(a_, b_), c_)
# without c | a it fails, e.g. a = 2, b = 1, c = 3
assert gcd(2, lcm(1, 3)) == 1 and lcm(gcd(2, 1), 3) == 3
done("grp.cosets.eg-gcd-lcm-law-in-z")

# ---------------------------------------------------------------------------
# grp.cosets.eg-pentagon-in-d4
Hs = frozenset({e4, s})
Ls = frozenset({e4, r2, s, sr2})
Ks = frozenset({e4, sr})
assert all(D4.is_subgroup(X) for X in (Hs, Ls, Ks))
assert Ls == frozenset({e4, P(4, (1, 3), (2, 4)), P(4, (2, 4)), P(4, (1, 3))})
assert Ks == frozenset({e4, P(4, (1, 4), (2, 3))})
assert Hs & Ks == frozenset({e4}) and Ls & Ks == frozenset({e4})
assert D4.join(Hs, Ks) == D4.elements and D4.join(Ls, Ks) == D4.elements
assert prod(Hs, Ks) == frozenset({e4, s, sr, r}) and not D4.is_subgroup(prod(Hs, Ks))
assert prod(Ks, Hs) == frozenset({e4, s, sr, comp(r2, r)}) and prod(Hs, Ks) != prod(Ks, Hs)
# the law itself: H(K meet L) = H = HK meet L
assert law_sides(Hs, Ks, Ls) == (Hs, Hs)
# the five subgroups form a pentagon: no inclusions other than those listed
five = [frozenset({e4}), Hs, Ls, Ks, D4.elements]
incl = {(i, j) for i in range(5) for j in range(5) if i != j and five[i] <= five[j]}
assert incl == {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)}
done("grp.cosets.eg-pentagon-in-d4")

# ---------------------------------------------------------------------------
# grp.cosets.eg-restrict-a-factorisation-of-s4
S3_123 = frozenset(x for x in S4.elements if x[3] == 3)   # permutations fixing 4
assert len(S3_123) == 6
assert prod(V4, S3_123) == S4.elements and V4 & S3_123 == frozenset({e4})
assert A4.elements & S3_123 == frozenset({e4, P(4, (1, 2, 3)), P(4, (1, 3, 2))})
assert prod(V4, A4.elements & S3_123) == A4.elements
assert D & S3_123 == frozenset({e4, P(4, (1, 3))})
assert prod(V4, D & S3_123) == D
assert V4 <= D and V4 <= A4.elements
done("grp.cosets.eg-restrict-a-factorisation-of-s4")

# ---------------------------------------------------------------------------
# grp.cosets.false-dedekind-without-containment
H12, H13 = frozenset({e3, P(3, (1, 2))}), frozenset({e3, P(3, (1, 3))})
triv3 = frozenset({e3})
l, rr = law_sides(H12, triv3, H13)
assert l == H12 and rr == triv3
# V_4: HK meet L = L, H(K meet L) = H
A_, B_, C_ = frozenset({e4, a}), frozenset({e4, b}), frozenset({e4, c})
l, rr = law_sides(A_, B_, C_)
assert l == A_ and rr == C_
# the two sides agree only when H <= L, for every K (all triples of subgroups of the test groups)
for G in [S3, D4, Q8, A4, S4]:
    subs = G.subgroups()
    for H, K, L in product(subs, subs, subs):
        x, y = law_sides(H, K, L)
        assert H <= x and y <= L
        if not H <= L:
            assert x != y
done("grp.cosets.false-dedekind-without-containment")

# grp.cosets.false-distributive-law-for-products
assert prod(A_, B_ & C_) == A_
assert prod(A_, B_) == V4 and prod(A_, C_) == V4 and prod(A_, B_) & prod(A_, C_) == V4
done("grp.cosets.false-distributive-law-for-products")

# grp.cosets.false-cancellation-without-containment
assert A_ & C_ == B_ & C_ == frozenset({e4}) and prod(A_, C_) == prod(B_, C_) == V4 and A_ != B_
# dropping the other hypotheses (with H <= L kept): C_2 = {e, a}
C2 = frozenset({e4, a})
one = frozenset({e4})
assert prod(one, C2) == prod(C2, C2) and one & C2 != C2 & C2          # H meet K differs
assert one & one == C2 & one and prod(one, one) != prod(C2, one)       # HK differs
done("grp.cosets.false-cancellation-without-containment")

# grp.cosets.false-modular-law-for-joins
assert join_sides(D4, Hs, Ks, Ls) == (Hs, Ls)
# no group of order less than 8 has a witness: the groups of orders 1 to 7
small = [Group("C1", [P(1)]), Group("C2", [P(2, (1, 2))]), Group("C3", [P(3, (1, 2, 3))]),
         Group("C4", [P(4, (1, 2, 3, 4))]), Group("V4", [a, b]), Group("C5", [P(5, (1, 2, 3, 4, 5))]),
         Group("C6", [P(6, (1, 2, 3, 4, 5, 6))]), S3, Group("C7", [P(7, (1, 2, 3, 4, 5, 6, 7))])]
assert sorted(len(G.elements) for G in small) == [1, 2, 3, 4, 4, 5, 6, 6, 7]
assert all(modular(G) for G in small)
assert not modular(D4)
done("grp.cosets.false-modular-law-for-joins")

# ---------------------------------------------------------------------------
# Exercises
# x.grp.cosets.dedekind-law.01 : H = 60Z, L = 6Z, K = 45Z; then L' = 9Z
assert 60 % 6 == 0
assert lcm(45, 6) == 90 and gcd(60, 90) == 30
assert gcd(60, 45) == 15 and lcm(15, 6) == 30
assert 60 % 9 != 0
assert lcm(45, 9) == 45 and gcd(60, 45) == 15 and lcm(15, 9) == 45
done("x.grp.cosets.dedekind-law.01")

# x.grp.cosets.dedekind-law.03 : A_4, H = <(1 2)(3 4)>, K = Sym{1,2,3}
H = frozenset({e4, a})
assert H <= A4.elements
assert A4.elements & S3_123 == frozenset({e4, P(4, (1, 2, 3)), P(4, (1, 3, 2))})
assert comp(a, P(4, (1, 2, 3))) == P(4, (2, 4, 3))
assert comp(a, P(4, (1, 3, 2))) == P(4, (1, 4, 3))
answer = frozenset({e4, P(4, (1, 2, 3)), P(4, (1, 3, 2)), a, P(4, (2, 4, 3)), P(4, (1, 4, 3))})
l, rr = law_sides(H, S3_123, A4.elements)
assert l == rr == answer and len(prod(H, S3_123)) == 12
assert not A4.is_subgroup(answer)
assert comp(P(4, (1, 2, 3)), P(4, (2, 4, 3))) == P(4, (1, 2, 4)) and P(4, (1, 2, 4)) not in answer
assert prod(H, S3_123) == frozenset(x for x in S4.elements if x[3] in (2, 3))
assert not any(len(X) == 6 for X in A4.subgroups())
assert not S4.is_subgroup(prod(H, S3_123))
assert P(4, (1, 3)) in prod(H, S3_123) and P(4, (3, 4)) in prod(H, S3_123)
assert comp(P(4, (1, 3)), P(4, (3, 4)))[3] == 0  # sends 4 to 1
done("x.grp.cosets.dedekind-law.03")

# x.grp.cosets.dedekind-law.04 : the true-false parts
# (b) witness as in false-dedekind-without-containment (checked above)
# (c) V_4 witness (checked above); (d) the inclusion holds on all triples of the test groups
for G in test_groups:
    subs = G.subgroups()
    for H, K, L in product(subs, subs, subs):
        assert prod(H, K & L) <= prod(H, K) & prod(H, L)
# (e) H <= L, H(K meet L) not a subgroup: D_4, H = <s>, L = D_4, K = <sr>
assert prod(Hs, Ks & D4.elements) == frozenset({e4, s, sr, r})
assert not D4.is_subgroup(prod(Hs, Ks & D4.elements))
# (a) the mirror form holds (instances above)
done("x.grp.cosets.dedekind-law.04")

# x.grp.cosets.dedekind-law.06 : the find-flaw witness is the D_4 pentagon
assert D4.join(Hs, Ks) == D4.elements and len(prod(Hs, Ks)) == 4
assert join_sides(D4, Hs, Ks, Ls) == (Hs, Ls) and len(Hs) == 2 and len(Ls) == 4
done("x.grp.cosets.dedekind-law.06")

# x.grp.cosets.dedekind-law.07 : index formula in S_4
C4 = generate([P(4, (1, 2, 3, 4))])
assert A4.elements & C4 == V4 & C4 == frozenset({e4, P(4, (1, 3), (2, 4))})
assert len(prod(A4.elements, C4)) == 24 and len(prod(V4, C4)) == 8
assert len(A4.elements) // len(V4) == 3 == (24 // 8) * 1
assert len(prod(S4.elements, C4)) == 24 and len(prod(A4.elements, C4)) == 24
assert len(S4.elements & C4) == 4 and len(A4.elements & C4) == 2
assert len(S4.elements) // len(A4.elements) == 2 == (24 // 24) * (4 // 2)
done("x.grp.cosets.dedekind-law.07")

# x.grp.cosets.dedekind-law.08 : subsets; the witness in Z with L = {0, 1}, H = {1}, K = {-1, 0}
Hz, Kz, Lz = {1}, {-1, 0}, {0, 1}
sumset = lambda X, Y: {x + y for x in X for y in Y}
assert sumset(Hz, Kz) & Lz == {0, 1} and sumset(Hz, Kz & Lz) == {1}
# the law for arbitrary subsets H of L and K of G, L a subgroup, on random-free exhaustive small cases in S_3
els3 = sorted(S3.elements)
subsets3 = [frozenset(x for i, x in enumerate(els3) if m >> i & 1) for m in range(64)]
for L in S3.subgroups():
    for H in subsets3:
        if H <= L:
            for K in subsets3:
                assert prod(H, K) & L == prod(H, K & L)
                assert prod(K, H) & L == prod(K & L, H)   # second equality, by the mirror argument
# grp.cosets.dedekind-intermediate with K any subset, and grp.cosets.dedekind-cancellation with
# K any subset containing e (instances only), for subgroups H <= L of S_3
for H in S3.subgroups():
    for L in S3.subgroups():
        if not H <= L:
            continue
        for K in subsets3:
            if L <= prod(H, K):
                assert L == prod(H, K & L)
            if e3 in K and H & K == L & K and prod(H, K) == prod(L, K):
                assert H == L
done("x.grp.cosets.dedekind-law.08")

# x.grp.cosets.dedekind-law.09 : G = S_4 = C D with C = <(1 2 3)>, D dihedral; L = A_4 and L = Sym{1,2,3}
C3 = generate([P(4, (1, 2, 3))])
assert prod(C3, D) == S4.elements and C3 & D == frozenset({e4})
assert A4.elements & D == V4 and prod(C3, V4) == A4.elements and C3 & V4 == frozenset({e4})
assert S3_123 & D == frozenset({e4, P(4, (1, 3))})
assert prod(C3, S3_123 & D) == S3_123
done("x.grp.cosets.dedekind-law.09")

# x.grp.cosets.dedekind-law.10 : the witness for part (b) in S_3
N_ = frozenset({e3, P(3, (1, 3))})
assert comp(P(3, (1, 3)), P(3, (1, 2))) == P(3, (1, 2, 3))
assert prod(N_, H12) == frozenset({e3, P(3, (1, 2)), P(3, (1, 3)), P(3, (1, 2, 3))})
assert not S3.is_subgroup(prod(N_, H12)) and not N_ <= H12
assert len(S3.elements) // len(H12) == 3 and gcd(3, len(N_)) == 1
# the statement of part (a) on every pair of subgroups of the test groups
for G in test_groups:
    subs = G.subgroups()
    for N, H in product(subs, subs):
        if G.is_subgroup(prod(N, H)) and gcd(len(G.elements) // len(H), len(N)) == 1:
            assert N <= H
done("x.grp.cosets.dedekind-law.10")

# x.grp.cosets.dedekind-law.11 : HN = KN with |N| coprime to |H| and |K|
# (a) search: no witness with HK a subgroup, in the test groups and a few more
C3xS3 = Group("C3xS3", [P(6, (1, 2, 3)), P(6, (4, 5)), P(6, (4, 5, 6))])
C6 = Group("C6", [P(6, (1, 2, 3, 4, 5, 6))])
searched = test_groups + [C3xS3, C6]
for G in searched:
    subs = G.subgroups()
    sset = set(subs)
    for H, K, N in product(subs, subs, subs):
        if H != K and gcd(len(N), len(H)) == 1 and gcd(len(N), len(K)) == 1 and prod(H, N) == prod(K, N):
            assert prod(H, K) not in sset
# (b) the witness in S_3 without "HK is a subgroup"
N3 = frozenset({e3, P(3, (1, 2, 3)), P(3, (1, 3, 2))})
assert prod(H12, N3) == S3.elements == prod(H13, N3)
assert not S3.is_subgroup(prod(H12, H13)) and len(prod(H12, H13)) == 4 and H12 != H13
# (c) C_2, H trivial, K = N = C_2
assert prod(one, C2) == prod(C2, C2) == C2 and S4.is_subgroup(prod(one, C2))
assert gcd(len(C2), len(one)) == 1 and gcd(len(C2), len(C2)) == 2
done("x.grp.cosets.dedekind-law.11", f"(search over {len(searched)} groups)")

# x.grp.cosets.dedekind-law.12 : smallest witness to the failure of the join form
assert not modular(D4)
assert all(modular(G) for G in small)
done("x.grp.cosets.dedekind-law.12")

# x.grp.cosets.dedekind-law.13 : groups of order 8 and S_3
C8 = Group("C8", [P(8, (1, 2, 3, 4, 5, 6, 7, 8))])
order8 = {"C8": C8, "C4xC2": C2xC4, "C2^3": C2cubed, "D4": D4, "Q8": Q8}
assert all(len(G.elements) == 8 for G in order8.values())
assert {name for name, G in order8.items() if all_permute(G)} == {"C8", "C4xC2", "C2^3", "Q8"}
assert {name for name, G in order8.items() if modular(G)} == {"C8", "C4xC2", "C2^3", "Q8"}
assert len(Q8.subgroups()) == 6
assert modular(S3) and not all_permute(S3)
# what else: the non-abelian group of order 27 and exponent 9, as x -> x + 1 and x -> 4x on Z/9
M27 = Group("M27", [tuple((i + 1) % 9 for i in range(9)), tuple((4 * i) % 9 for i in range(9))])
assert len(M27.elements) == 27 and not is_abelian(M27) and max(order_of(x) for x in M27.elements) == 9
assert all_permute(M27)


def inverse(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x] = i
    return tuple(q)


assert not all(comp(comp(g, h), inverse(g)) in X for X in M27.subgroups() for g in M27.elements for h in X)
assert prod(H12, H13) != prod(H13, H12)
assert comp(P(3, (1, 2)), P(3, (1, 3))) == P(3, (1, 3, 2)) and comp(P(3, (1, 3)), P(3, (1, 2))) == P(3, (1, 2, 3))
assert prod(H12, H13) == frozenset({e3, P(3, (1, 2)), P(3, (1, 3)), P(3, (1, 3, 2))})
done("x.grp.cosets.dedekind-law.13")


# x.grp.cosets.dedekind-law.14 : lengths of maximal chains of subgroups from {e} to G
def chain_lengths(G):
    subs = G.subgroups()
    covers = {X: [Y for Y in subs if X < Y and not any(X < Z < Y for Z in subs)] for X in subs}
    top = G.elements
    out = set()

    def walk(X, n):
        if X == top:
            out.add(n)
            return
        for Y in covers[X]:
            walk(Y, n + 1)
    walk(frozenset({G.e}), 0)
    return out


Z12 = Group("Z12", [P(12, tuple(range(1, 13)))])
assert chain_lengths(Z12) == {3} and modular(Z12)
assert chain_lengths(Q8) == {3} and modular(Q8)
assert chain_lengths(D4) == {3} and not modular(D4)
assert chain_lengths(A4) == {2, 3} and not modular(A4)
assert chain_lengths(S3) == {2} and modular(S3)
# the A_4 failure: H of order 2 inside L = V_4, K of order 3
H2 = frozenset({e4, a})
K3 = generate([P(4, (1, 2, 3))])
assert join_sides(A4, H2, K3, V4) == (H2, V4)
# (after round 2) K meet L = {e}, and the join of H and K is A_4, while A_4 has no subgroup of order 6
assert K3 & V4 == frozenset({e4}) and len(K3) == 3
assert A4.join(H2, K3) == A4.elements
assert not any(len(X) == 6 for X in A4.subgroups())
# the chain {e} < <(1 2 3)> < A_4 is maximal: no subgroup strictly between
assert not any(K3 < X < A4.elements for X in A4.subgroups())
# all the other test groups with a modular lattice have chains of one length
for G in test_groups + small:
    if modular(G):
        assert len(chain_lengths(G)) == 1
done("x.grp.cosets.dedekind-law.14")
