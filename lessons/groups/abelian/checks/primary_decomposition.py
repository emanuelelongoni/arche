"""Checks of the concrete claims in 04-primary-decomposition.md.

Run from the cluster directory: python3 checks/primary_decomposition.py
Every group is modelled directly and searched by brute force: products of cyclic groups as tuples
of residues (written additively here), unit groups mod n as residues, S_3 as permutation tuples,
Q_8 as quaternion 4-tuples. Nothing from the theory of abelian groups is used to find an answer.
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


class Group:
    def __init__(self, elems, mul, e):
        self.elems = list(elems)
        self.mul = mul
        self.e = e

    def power(self, g, n):
        if n < 0:
            g, n = self.inverse(g), -n
        out = self.e
        for _ in range(n):
            out = self.mul(out, g)
        return out

    def inverse(self, g):
        return next(h for h in self.elems if self.mul(g, h) == self.e)

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def is_subgroup(self, s):
        s = set(s)
        return self.e in s and all(self.mul(a, b) in s for a in s for b in s)

    def generated(self, gens):
        s = {self.e}
        frontier = [self.e]
        while frontier:
            new = []
            for a in frontier:
                for g in gens:
                    b = self.mul(a, g)
                    if b not in s:
                        s.add(b)
                        new.append(b)
            frontier = new
        return frozenset(s)

    def all_subgroups(self):
        """Every subgroup, as the closure of the cyclic subgroups under joins (no theory used)."""
        subs = {self.generated([g]) for g in self.elems}
        changed = True
        while changed:
            changed = False
            cur = list(subs)
            for h in cur:
                for k in cur:
                    j = self.generated(list(h | k))
                    if j not in subs:
                        subs.add(j)
                        changed = True
        return subs

    def torsion(self, n):
        return {g for g in self.elems if self.power(g, n) == self.e}

    def powers(self, n):
        return {self.power(g, n) for g in self.elems}

    def primary(self, p):
        out = set()
        for g in self.elems:
            k = self.order(g)
            while k % p == 0:
                k //= p
            if k == 1:
                out.add(g)
        return out

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elems for b in self.elems)


def cyclic_product(*ns):
    elems = list(product(*[range(n) for n in ns]))
    return Group(elems, lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns)), tuple(0 for _ in ns))


def units(n):
    return Group([a for a in range(1, n) if gcd(a, n) == 1], lambda a, b: a * b % n, 1)


def compose(s, t):
    """(s t)(i) = s(t(i)): t first, then s, as in the lesson."""
    return tuple(s[t[i]] for i in range(len(t)))


S3 = Group(list(permutations(range(3))), compose, (0, 1, 2))


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8_ELEMS = [tuple(s * (1 if i == j else 0) for i in range(4)) for j in range(4) for s in (1, -1)]
Q8 = Group(Q8_ELEMS, qmul, (1, 0, 0, 0))


def is_internal_direct_product(G, subs):
    """The multiplication map from the external product of the subsets onto G is a bijection."""
    images = []
    for combo in product(*subs):
        x = G.e
        for c in combo:
            x = G.mul(x, c)
        images.append(x)
    return len(images) == len(G.elems) and set(images) == set(G.elems)


def cyc(n):
    return {n}


# --- grp.abelian.pair-z12-and-units-mod-21 ---------------------------------------------------
Z12 = cyclic_product(12)
three = {(0,), (4,), (8,)}
four = {(0,), (3,), (6,), (9,)}
assert {g for g in Z12.elems if Z12.power(g, 3) == (0,)} == three
assert {g for g in Z12.elems if Z12.power(g, 4) == (0,)} == four
sums = [((a[0] + b[0]) % 12) for a in three for b in four]
assert sorted(sums) == list(range(12))  # every class exactly once
assert (4 + 3) % 12 == 7 and (4 + 9) % 12 == 1
for x in range(12):  # x = 4x + 9x, with 4x in the 3-part and 9x in the 4-part
    assert (4 * x) % 12 in {0, 4, 8} and (9 * x) % 12 in {0, 3, 6, 9} and (4 * x + 9 * x) % 12 == x
assert (4 * 7) % 12 == 4 and (9 * 7) % 12 == 3
U21 = units(21)
assert U21.elems == [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20]
assert U21.torsion(4) == {1, 8, 13, 20} and U21.torsion(3) == {1, 4, 16}
prods = [a * b % 21 for a in (1, 8, 13, 20) for b in (1, 4, 16)]
assert sorted(prods) == U21.elems
assert 8 * 16 % 21 == 2
assert [[a * b % 21 for b in (1, 4, 16)] for a in (1, 8, 13, 20)] == [[1, 4, 16], [8, 11, 2], [13, 10, 19], [20, 17, 5]]
assert [[(a + b) % 12 for b in (0, 3, 6, 9)] for a in (0, 4, 8)] == [[0, 3, 6, 9], [4, 7, 10, 1], [8, 11, 2, 5]]
for x in U21.elems:
    assert pow(x, 9, 21) in {1, 8, 13, 20} and pow(x, 4, 21) in {1, 4, 16}
    assert pow(x, 9, 21) * pow(x, 4, 21) % 21 == x
assert pow(2, 9, 21) == 8 and pow(2, 4, 21) == 16
assert all(a * a % 21 == 1 for a in (1, 8, 13, 20))  # the 4-part has no element of order 4
assert Z12.order((3,)) == 4  # while in Z/12 the 4-part is cyclic
done("grp.abelian.pair-z12-and-units-mod-21")

# --- grp.abelian.eg-units-mod-21 -------------------------------------------------------------
orders = {x: U21.order(x) for x in U21.elems}
assert orders == {1: 1, 2: 6, 4: 3, 5: 6, 8: 2, 10: 6, 11: 6, 13: 2, 16: 3, 17: 6, 19: 6, 20: 2}
assert U21.primary(2) == {1, 8, 13, 20} and U21.primary(3) == {1, 4, 16}
assert 3 * 3 + 4 * (-2) == 1
table = {x: (pow(x, 9, 21), pow(x, 4, 21)) for x in U21.elems}
assert table == {1: (1, 1), 2: (8, 16), 4: (1, 4), 5: (20, 16), 8: (8, 1), 10: (13, 4),
                 11: (8, 4), 13: (13, 1), 16: (1, 16), 17: (20, 4), 19: (13, 16), 20: (20, 1)}
for x in U21.elems:  # x^9 is x^(3c) with c = 3, and x^4 = x^(-8) since x^12 = 1
    assert pow(x, 9, 21) == pow(pow(x, 3, 21), 3, 21) and pow(x, 4, 21) == pow(pow(x, 8, 21), -1, 21)
assert max(orders.values()) == 6  # not cyclic
crt = {x: (x % 3, x % 7) for x in U21.elems}
assert len(set(crt.values())) == 12
assert all(crt[a * b % 21] == (crt[a][0] * crt[b][0] % 3, crt[a][1] * crt[b][1] % 7)
           for a in U21.elems for b in U21.elems)
assert sorted(units(3).order(x) for x in units(3).elems) == [1, 2]
assert sorted(units(7).order(x) for x in units(7).elems) == [1, 2, 3, 3, 6, 6]
done("grp.abelian.eg-units-mod-21")

# --- grp.abelian.eg-cyclic-primary-parts -----------------------------------------------------
C360 = cyclic_product(360)
assert 360 == 8 * 9 * 5
for p, pe in ((2, 8), (3, 9), (5, 5)):
    part = C360.primary(p)
    gen = (360 // pe,)
    assert gen[0] == {8: 45, 9: 40, 5: 72}[pe]
    assert len(part) == pe and C360.order(gen) == pe and part == set(C360.generated([gen]))
assert is_internal_direct_product(C360, [C360.primary(2), C360.primary(3), C360.primary(5)])
done("grp.abelian.eg-cyclic-primary-parts")

# --- grp.abelian.eg-q-mod-z-primary ----------------------------------------------------------
def frac_mod1(x):
    return x - (x.numerator // x.denominator)


def frac_order(x):
    return frac_mod1(x).denominator


assert Fraction(1, 2) - Fraction(1, 3) == Fraction(1, 6)
assert 3 * 1 + 2 * (-1) == 1
assert frac_mod1(3 * Fraction(1, 6)) == Fraction(1, 2) and frac_mod1(-2 * Fraction(1, 6)) == Fraction(2, 3)
assert frac_mod1(Fraction(1, 2) + Fraction(2, 3)) == Fraction(1, 6)
x = Fraction(7, 12)
assert frac_order(x) == 12 and 3 * 3 + 4 * (-2) == 1
assert frac_mod1(9 * x) == Fraction(1, 4) and frac_mod1(-8 * x) == Fraction(1, 3)
assert frac_mod1(Fraction(1, 4) + Fraction(1, 3)) == x
assert frac_order(Fraction(1, 4)) == 4 and frac_order(Fraction(1, 3)) == 3
done("grp.abelian.eg-q-mod-z-primary")

# --- grp.abelian.false-primary-parts-nonabelian ----------------------------------------------
P2, P3 = S3.primary(2), S3.primary(3)
assert len(P2) == 4 and not S3.is_subgroup(P2)
assert len(P3) == 3 and S3.is_subgroup(P3)
t12, t13 = (1, 0, 2), (2, 1, 0)  # the transpositions (1 2) and (1 3), on points 0, 1, 2
assert t12 in P2 and t13 in P2 and S3.order(compose(t12, t13)) == 3
assert compose(t12, t13) == (2, 0, 1)  # (1 2)(1 3) = (1 3 2): 1 -> 3 -> 2 -> 1
assert len([(a, b) for a in P2 for b in P3]) == 12 and len(S3.elems) == 6
done("grp.abelian.false-primary-parts-nonabelian")

# --- grp.abelian.false-power-map-homomorphism-nonabelian ------------------------------------
assert not S3.is_subgroup(S3.torsion(2)) and len(S3.torsion(2)) == 4
assert S3.is_subgroup(S3.powers(2)) and S3.powers(2) == P3
assert S3.is_subgroup(S3.torsion(3)) and S3.torsion(3) == P3
assert not S3.is_subgroup(S3.powers(3)) and S3.powers(3) == P2
sq = lambda g: S3.power(g, 2)
assert sq(compose(t12, t13)) != compose(sq(t12), sq(t13))
done("grp.abelian.false-power-map-homomorphism-nonabelian")

# --- grp.abelian.false-pairwise-trivial-intersections ----------------------------------------
V = cyclic_product(2, 2)
subs2 = [{(0, 0), g} for g in V.elems if g != (0, 0)]
assert len(subs2) == 3
for i in range(3):
    for j in range(i + 1, 3):
        assert subs2[i] & subs2[j] == {(0, 0)}
assert {V.mul(V.mul(a, b), c) for a in subs2[0] for b in subs2[1] for c in subs2[2]} == set(V.elems)
assert not is_internal_direct_product(V, subs2)
assert V.mul(V.mul((1, 0), (0, 1)), (1, 1)) == (0, 0)
assert all(is_internal_direct_product(V, [subs2[i], subs2[j]]) for i in range(3) for j in range(i + 1, 3))
done("grp.abelian.false-pairwise-trivial-intersections")

# --- grp.abelian.false-cyclic-decomposition-unique -------------------------------------------
cyc_subs_V = [s for s in V.all_subgroups() if len(s) == 2]
decomps_V = [(h, k) for h in cyc_subs_V for k in cyc_subs_V if h != k and is_internal_direct_product(V, [h, k])]
assert len(decomps_V) // 2 == 3  # unordered
C42 = cyclic_product(4, 2)
H4 = [s for s in C42.all_subgroups() if len(s) == 4 and any(C42.order(g) == 4 for g in s)]
K2 = [s for s in C42.all_subgroups() if len(s) == 2]
assert sorted(sorted(h) for h in H4) == sorted([sorted(C42.generated([(1, 0)])), sorted(C42.generated([(1, 1)]))])
assert len(K2) == 3 and all((2, 0) in h for h in H4)
decomps = [(h, k) for h in H4 for k in K2 if is_internal_direct_product(C42, [h, k])]
assert len(decomps) == 4
assert (frozenset(C42.generated([(1, 0)])), frozenset(C42.generated([(2, 1)]))) in decomps
assert not is_internal_direct_product(C42, [C42.generated([(1, 0)]), C42.generated([(2, 0)])])
for G in (V, C42):  # the primary decomposition itself has one 2-part only: the whole group
    assert G.primary(2) == set(G.elems)
done("grp.abelian.false-cyclic-decomposition-unique")

# --- instances of the general statements (they do not earn the mark script) ------------------
for ns in [(12,), (2, 6), (4, 6), (12, 18), (2, 2, 3), (8,), (3, 9, 5)]:
    G = cyclic_product(*ns)
    n_ord = len(G.elems)
    for n in range(1, 13):
        assert G.is_subgroup(G.torsion(n)) and G.is_subgroup(G.powers(n))
        assert len(G.torsion(n)) * len(G.powers(n)) == n_ord
        # comparison of proofs (round-1 fix): the n-th power map is |G[n]|-to-one
        fibres = {}
        for g in G.elems:
            fibres.setdefault(G.power(g, n), []).append(g)
        assert all(len(f) == len(G.torsion(n)) for f in fibres.values())
    primes = [p for p in (2, 3, 5, 7) if n_ord % p == 0]
    parts = [G.primary(p) for p in primes]
    assert is_internal_direct_product(G, parts)
    for p, part in zip(primes, parts):
        pe = 1
        while n_ord % (pe * p) == 0:
            pe *= p
        assert len(part) == pe and part == G.torsion(pe) and part == G.powers(n_ord // pe)
Z12 = cyclic_product(12)  # attack round 1, objection 3: squaring on Z/12 has image of size 6, not 12 - 2
assert len(Z12.torsion(2)) == 2 and len(Z12.powers(2)) == 6
print("ok instances of power-and-torsion-subgroups, coprime-splitting, primary-decomposition (not marks)")

# --- x.grp.abelian.primary-decomposition.01 --------------------------------------------------
A = cyclic_product(12, 18)  # (i, j) stands for x^i y^j
A2, A3 = A.primary(2), A.primary(3)
assert len(A2) == 8 and len(A3) == 27 and len(A.elems) == 216 == 8 * 27
assert A2 == set(A.generated([(3, 0), (0, 9)])) and A.order((3, 0)) == 4 and A.order((0, 9)) == 2
assert A3 == set(A.generated([(4, 0), (0, 2)])) and A.order((4, 0)) == 3 and A.order((0, 2)) == 9
assert len(A.generated([(3, 0)]) & A.generated([(0, 9)])) == 1
assert len(A.generated([(4, 0)]) & A.generated([(0, 2)])) == 1
assert max(A.order(g) for g in A2) == 4 and max(A.order(g) for g in A3) == 9
done("x.grp.abelian.primary-decomposition.01")

# --- x.grp.abelian.primary-decomposition.02 --------------------------------------------------
U35 = units(35)
assert len(U35.elems) == 24
assert U35.primary(3) == {1, 11, 16}
assert U35.primary(2) == {1, 6, 8, 13, 22, 27, 29, 34} and len(U35.primary(2)) == 8
assert 3 * 3 + 8 * (-1) == 1
assert U35.order(2) == 12
assert pow(2, 9, 35) == 22 and pow(2, 16, 35) == 16 and pow(2, -8, 35) == 16
assert U35.order(22) == 4 and U35.order(16) == 3 and 22 * 16 % 35 == 2
assert max(U35.order(g) for g in U35.primary(2)) == 4
assert sorted(U35.order(g) for g in U35.primary(2)) == [1, 2, 2, 2, 4, 4, 4, 4]
done("x.grp.abelian.primary-decomposition.02")

# --- x.grp.abelian.primary-decomposition.03 --------------------------------------------------
for ns in [(2,), (6,), (10,), (2, 3, 5), (2, 9), (14,)]:
    G = cyclic_product(*ns)
    assert len(G.elems) % 4 == 2 and len([g for g in G.elems if G.order(g) == 2]) == 1
assert len([g for g in V.elems if V.order(g) == 2]) == 3  # V_4: |A| = 4 * 1
C33 = cyclic_product(3, 3)
assert max(C33.order(g) for g in C33.elems) == 3 and len(C33.primary(3)) == 9
W = cyclic_product(2, 2, 3)
assert len(W.elems) == 12 and len([g for g in W.elems if W.order(g) == 2]) == 3
for ns in [(12,), (2, 6), (3, 9, 2), (9, 9), (27,)]:
    G = cyclic_product(*ns)
    assert {g for g in G.elems if G.order(g) == 3} <= G.primary(3)
done("x.grp.abelian.primary-decomposition.03")

# --- x.grp.abelian.primary-decomposition.06 --------------------------------------------------
assert all(S3.power(g, 6) == S3.e for g in S3.elems)
assert 1 == 3 * 1 + 2 * (-1)  # u = -1 for m = 2, v = 1 for n = 3
pairs = {}
for a in S3.torsion(2):
    for b in S3.torsion(3):
        pairs.setdefault(S3.mul(a, b), []).append((a, b))
assert set(pairs) == set(S3.elems)
assert all(len(v) == (1 if S3.order(g) in (1, 3) else 3) for g, v in pairs.items())
for g in S3.elems:  # g = g^(um) g^(vn) with u = -1, v = 1: g^(-2) has order dividing 3, g^3 order dividing 2
    assert S3.mul(S3.power(g, -2), S3.power(g, 3)) == g
    assert S3.power(g, 3) in S3.torsion(2) and S3.power(g, -2) in S3.torsion(3)
assert not S3.is_abelian()
done("x.grp.abelian.primary-decomposition.06")

# --- x.grp.abelian.primary-decomposition.07 --------------------------------------------------
G = cyclic_product(2, 4, 3, 9)
assert len([g for g in G.elems if G.order(g) == 6]) == 24
assert len([g for g in G.elems if G.order(g) == 36]) == 72
two = cyclic_product(2, 4)
threes = cyclic_product(3, 9)
assert len([g for g in two.elems if two.order(g) == 2]) == 3 and len([g for g in two.elems if two.order(g) == 4]) == 4
assert len([g for g in threes.elems if threes.order(g) == 3]) == 8
assert len([g for g in threes.elems if threes.order(g) == 9]) == 18
assert max(G.order(g) for g in G.elems) == 36
done("x.grp.abelian.primary-decomposition.07")

# --- x.grp.abelian.primary-decomposition.08 --------------------------------------------------
diag = frozenset({(0, 0), (1, 1)})
assert diag in V.all_subgroups()
assert diag != frozenset(product({0}, {0, 1})) and diag != frozenset(product({0, 1}, {0}))
fac = [frozenset(product(h1, h2)) for h1 in ({0}, {0, 1}) for h2 in ({0}, {0, 1})]
assert diag not in fac and len(V.all_subgroups()) == 5
C43 = cyclic_product(4, 3)
sub1 = [frozenset(a for (a,) in s) for s in cyclic_product(4).all_subgroups()]
sub2 = [frozenset(b for (b,) in s) for s in cyclic_product(3).all_subgroups()]
assert C43.all_subgroups() == {frozenset(product(h1, h2)) for h1 in sub1 for h2 in sub2}
for G in (C43, cyclic_product(2, 6)):
    n_ord = len(G.elems)
    primes = [p for p in (2, 3, 5) if n_ord % p == 0]
    for H in G.all_subgroups():
        assert is_internal_direct_product(Group(H, G.mul, G.e), [set(H) & G.primary(p) for p in primes])
done("x.grp.abelian.primary-decomposition.08")

# --- x.grp.abelian.primary-decomposition.09 --------------------------------------------------
# Z and Q/Z are infinite; checked on finite windows only, so the unit stays check=none.
assert all((2 * k) % 2 == 0 for k in range(-50, 50))
assert frac_mod1(2 * Fraction(1, 2)) == 0 and all(frac_mod1(2 * (x / 2)) == frac_mod1(x)
                                                   for x in [Fraction(a, b) for b in range(1, 13) for a in range(b)])
for G in (cyclic_product(4, 6), cyclic_product(12), units(21), units(35)):
    for n in range(1, 9):
        assert len(G.torsion(n)) == len(G.elems) // len(G.powers(n))
print("ok x.grp.abelian.primary-decomposition.09 (finite windows only; not a mark)")

# --- x.grp.abelian.primary-decomposition.12 --------------------------------------------------
assert len(cyclic_product(6, 2).all_subgroups()) == 10
assert len(cyclic_product(2, 2).all_subgroups()) == 5 and len(cyclic_product(3).all_subgroups()) == 2
assert len(cyclic_product(5).all_subgroups()) == 2
assert len(cyclic_product(6, 10).all_subgroups()) == 20
done("x.grp.abelian.primary-decomposition.12")

# --- x.grp.abelian.primary-decomposition.13 --------------------------------------------------
def automorphisms(G, gens):
    """Automorphisms of a product of cyclic groups, by the images of the standard generators."""
    out = []
    ords = [G.order(g) for g in gens]
    for imgs in product(G.elems, repeat=len(gens)):
        if any(G.power(x, o) != G.e for x, o in zip(imgs, ords)):
            continue
        def f(g, imgs=imgs):
            x = G.e
            for coeff, im in zip(g, imgs):
                x = G.mul(x, G.power(im, coeff))
            return x
        if len({f(g) for g in G.elems}) == len(G.elems):
            assert all(f(G.mul(a, b)) == G.mul(f(a), f(b)) for a in G.elems for b in G.elems)
            out.append(imgs)
    return out


C26 = cyclic_product(2, 6)
assert len(automorphisms(C26, [(1, 0), (0, 1)])) == 12
assert len(automorphisms(cyclic_product(2, 2), [(1, 0), (0, 1)])) == 6
assert len(automorphisms(cyclic_product(3), [(1,)])) == 2
assert len(automorphisms(cyclic_product(12), [(1,)])) == 4
assert len(automorphisms(cyclic_product(4), [(1,)])) == 2
done("x.grp.abelian.primary-decomposition.13")

# --- x.grp.abelian.primary-decomposition.14 --------------------------------------------------
table15 = {n: (S3.is_subgroup(S3.torsion(n)), S3.is_subgroup(S3.powers(n))) for n in (2, 3)}
assert table15 == {2: (False, True), 3: (True, False)}
homs = [n for n in range(1, 13)
        if all(S3.power(S3.mul(a, b), n) == S3.mul(S3.power(a, n), S3.power(b, n))
               for a in S3.elems for b in S3.elems)]
assert homs == [1, 6, 7, 12]
assert not Q8.is_abelian() and len(Q8.elems) == 8
assert Q8.torsion(2) == {(1, 0, 0, 0), (-1, 0, 0, 0)} and Q8.powers(2) == {(1, 0, 0, 0), (-1, 0, 0, 0)}
assert Q8.is_subgroup(Q8.torsion(2)) and Q8.is_subgroup(Q8.powers(2))
assert len(Q8.torsion(2)) * len(Q8.powers(2)) == 4 != 8
for n in range(1, 9):
    assert Q8.is_subgroup(Q8.torsion(n)) and Q8.is_subgroup(Q8.powers(n))
q_homs = [n for n in range(1, 9)
          if all(Q8.power(Q8.mul(a, b), n) == Q8.mul(Q8.power(a, n), Q8.power(b, n))
                 for a in Q8.elems for b in Q8.elems)]
assert q_homs == [1, 4, 5, 8]
for n in q_homs:
    assert len(Q8.torsion(n)) * len(Q8.powers(n)) == 8
assert Q8.powers(4) == {(1, 0, 0, 0)} and Q8.powers(5) == set(Q8.elems)
done("x.grp.abelian.primary-decomposition.14")
