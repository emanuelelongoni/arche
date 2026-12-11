"""Checks of the concrete claims in 05-dihedral-subgroups-and-centre.md.

Run from the cluster directory: python3 checks/dihedral_subgroups.py

Conventions. D_n has order 2n. An element s^a r^k of D_n is stored as the pair (a, k) with
a in {0, 1} and k in Z/n, and the lesson's product (right to left, as in the lesson) is
    (a, k)(b, l) = (a + b mod 2, (-1)^b k + l mod n),
the multiplication rule of the lesson that defines D_n. For n >= 3 this model is first
compared, product by product, with the permutations x -> x + 1 (for r) and x -> -x (for s)
of Z/n composed right to left, so that nothing below rests on the rule alone. For n = 1, 2
the model is compared with the matrices R, S of the defining lesson. sympy is not used.
General-n claims are asserted for every n in NS (1..20, or 3..20 where the lesson says n >= 3).
"""
from itertools import product
from math import gcd

NS = range(1, 21)


def done(unit):
    print("ok", unit)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def tau(n):
    return len(divisors(n))


def sigma(n):
    return sum(divisors(n))


def phi(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)


class D:
    """The dihedral group of order 2n in the pair model."""

    def __init__(self, n):
        self.n = n
        self.els = [(a, k) for a in (0, 1) for k in range(n)]
        self.e = (0, 0)
        self.r = (0, 1 % n)
        self.s = (1, 0)

    def mul(self, x, y):
        (a, k), (b, l) = x, y
        return ((a + b) % 2, ((-1) ** b * k + l) % self.n)

    def inv(self, x):
        return next(y for y in self.els if self.mul(x, y) == self.e)

    def pw(self, x, m):
        out = self.e
        base = x if m >= 0 else self.inv(x)
        for _ in range(abs(m)):
            out = self.mul(out, base)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def gen(self, gens):
        seen, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for g in frontier:
                for h in gens:
                    x = self.mul(g, h)
                    if x not in seen:
                        seen.add(x)
                        new.append(x)
            frontier = new
        return frozenset(seen)

    def rot(self, k):
        return (0, k % self.n)

    def refl(self, k):
        return (1, k % self.n)

    def centre(self):
        return frozenset(z for z in self.els if all(self.mul(z, g) == self.mul(g, z) for g in self.els))

    def classes(self):
        out, seen = [], set()
        for x in self.els:
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in self.els)
                out.append(c)
                seen |= c
        return out

    def centraliser(self, x):
        return frozenset(g for g in self.els if self.mul(g, x) == self.mul(x, g))

    def all_subgroups(self):
        """Every subgroup, by brute force: joins of cyclic subgroups until nothing new appears."""
        cyc = {self.gen([x]) for x in self.els}
        subs = set(cyc)
        frontier = set(cyc)
        while frontier:
            new = set()
            for H in frontier:
                for C in cyc:
                    if not C <= H:
                        J = self.gen(list(H | C))
                        if J not in subs:
                            new.add(J)
            subs |= new
            frontier = new
        return subs

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.els for h in H)


def perm_model_agrees(G):
    """For n >= 3: the pair model multiplies as the maps x -> (-1)^a x ... of Z/n do."""
    n = G.n

    def as_map(x):
        a, k = x
        # s^a r^k: first r^k (x -> x + k), then s^a (x -> (-1)^a x)
        return tuple(((-1) ** a * (i + k)) % n for i in range(n))

    def compose(p, q):  # p after q
        return tuple(p[i] for i in q)

    maps = {x: as_map(x) for x in G.els}
    assert len(set(maps.values())) == 2 * n
    for x in G.els:
        for y in G.els:
            assert maps[G.mul(x, y)] == compose(maps[x], maps[y])


def matrix_model_agrees(G):
    """For n = 1, 2: compare with R = rotation by 2 pi / n (I or -I) and S = diag(-1, 1)."""
    n = G.n
    R = ((1, 0), (0, 1)) if n == 1 else ((-1, 0), (0, -1))
    S = ((-1, 0), (0, 1))

    def mm(A, B):
        return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(2)) for j in range(2)) for i in range(2))

    def mp(A, k):
        out = ((1, 0), (0, 1))
        for _ in range(k):
            out = mm(out, A)
        return out

    mat = {(a, k): mm(mp(S, a), mp(R, k)) for (a, k) in G.els}
    assert len(set(mat.values())) == 2 * n
    for x in G.els:
        for y in G.els:
            assert mat[G.mul(x, y)] == mm(mat[x], mat[y])


GROUPS = {}
for n in NS:
    G = D(n)
    if n >= 3:
        perm_model_agrees(G)
    else:
        matrix_model_agrees(G)
    GROUPS[n] = G
print("ok model: pair model agrees with the permutations of Z/n (n >= 3) and the matrices (n = 1, 2)")

SUBS = {n: GROUPS[n].all_subgroups() for n in NS}


def cyclic_list(G):
    """The subgroups <r^d>, d | n."""
    return {d: G.gen([G.rot(d)]) for d in divisors(G.n)}


def dihedral_list(G):
    """The subgroups <r^d, s r^k>, d | n, 0 <= k < d."""
    return {(d, k): G.gen([G.rot(d), G.refl(k)]) for d in divisors(G.n) for k in range(d)}


# --- grp.zoo.pair-d5-and-d6 ---------------------------------------------------------------
for n, ncls, nsub, nnorm, zord in [(5, 4, 8, 3, 1), (6, 6, 16, 7, 2)]:
    G = GROUPS[n]
    assert len(G.centre()) == zord
    assert len(G.classes()) == ncls
    assert len(SUBS[n]) == nsub
    assert sum(1 for H in SUBS[n] if G.is_normal(H)) == nnorm
G5, G6 = GROUPS[5], GROUPS[6]
cl5 = {frozenset([G5.e]), frozenset([G5.rot(1), G5.rot(4)]), frozenset([G5.rot(2), G5.rot(3)]),
       frozenset(G5.refl(k) for k in range(5))}
assert set(G5.classes()) == cl5
cl6 = {frozenset([G6.e]), frozenset([G6.rot(3)]), frozenset([G6.rot(1), G6.rot(5)]),
       frozenset([G6.rot(2), G6.rot(4)]), frozenset(G6.refl(k) for k in (0, 2, 4)),
       frozenset(G6.refl(k) for k in (1, 3, 5))}
assert set(G6.classes()) == cl6
assert G6.centre() == frozenset([G6.e, G6.rot(3)])
# subgroups of D_5 by order: 1, five of order 2, one of order 5, one of order 10
from collections import Counter
assert Counter(len(H) for H in SUBS[5]) == Counter({1: 1, 2: 5, 5: 1, 10: 1})
# subgroups of D_6 by order: 1:1, 2:7, 3:1, 4:3, 6:3, 12:1
assert Counter(len(H) for H in SUBS[6]) == Counter({1: 1, 2: 7, 3: 1, 4: 3, 6: 3, 12: 1})
norm6 = {H for H in SUBS[6] if G6.is_normal(H)}
assert norm6 == {frozenset([G6.e]), G6.gen([G6.rot(3)]), G6.gen([G6.rot(2)]), G6.gen([G6.rot(1)]),
                 G6.gen([G6.rot(2), G6.refl(0)]), G6.gen([G6.rot(2), G6.refl(1)]), frozenset(G6.els)}
# the three subgroups of order 4 in D_6 all contain r^3
assert all(G6.rot(3) in H for H in SUBS[6] if len(H) == 4)
# conjugating by a reflection adds nothing in D_6: (s r^j) s (s r^j) = s r^(2j); conjugates of sr have odd exponent
for j in range(6):
    assert G6.conj(G6.refl(j), G6.s) == G6.refl(2 * j) and (2 * j) % 6 in (0, 2, 4)
    assert G6.conj(G6.rot(j), G6.refl(1)) == G6.refl(1 - 2 * j)
    assert G6.conj(G6.refl(j), G6.refl(1)) == G6.refl(2 * j - 1)
    assert G6.conj(G6.rot(j), G6.refl(1))[1] % 2 == 1 and G6.conj(G6.refl(j), G6.refl(1))[1] % 2 == 1
# round 2: conjugation by s r^j is conjugation by r^j followed by conjugation by s (D_5 and D_6), so
# the conjugates by rotations and by s are all the conjugates; rotations fix rotations; in D_5 the
# conjugates of s by rotations are all five reflections; in D_6, r^j sends s r^m to s r^(m-2j) and s
# sends it to s r^(-m), both keeping the parity of m, and the first reaches every exponent of that parity
for G in (G5, G6):
    n = G.n
    for j in range(n):
        for x in G.els:
            assert G.conj(G.refl(j), x) == G.conj(G.s, G.conj(G.rot(j), x))
            if x[0] == 0:
                assert G.conj(G.rot(j), x) == x
    for x in G.els:
        by_r_and_s = {G.conj(G.rot(j), x) for j in range(n)} | {G.conj(G.s, G.conj(G.rot(j), x)) for j in range(n)}
        assert by_r_and_s == {G.conj(g, x) for g in G.els}
assert {G5.conj(G5.rot(j), G5.s) for j in range(5)} == {G5.refl(k) for k in range(5)}
for m in range(6):
    assert {G6.conj(G6.rot(j), G6.refl(m)) for j in range(6)} == {G6.refl(m - 2 * j) for j in range(6)} \
        == {G6.refl(k) for k in range(6) if k % 2 == m % 2}
    assert G6.conj(G6.s, G6.refl(m)) == G6.refl(-m) and (-m) % 2 == m % 2
done("grp.zoo.pair-d5-and-d6")

# --- grp.zoo.dn-centre ---------------------------------------------------------------------
for n in NS:
    G = GROUPS[n]
    Z = G.centre()
    if n <= 2:
        assert Z == frozenset(G.els)
    elif n % 2:
        assert Z == frozenset([G.e])
    else:
        assert Z == frozenset([G.e, G.rot(n // 2)])
    # the two computations of the proof
    for k in range(n):
        assert (G.mul(G.rot(k), G.s) == G.mul(G.s, G.rot(k))) == ((2 * k) % n == 0)
        assert (G.mul(G.refl(k), G.r) == G.mul(G.r, G.refl(k))) == (n <= 2)
done("grp.zoo.dn-centre (n = 1..20)")

# --- grp.zoo.dn-involutions ------------------------------------------------------------------
for n in NS:
    G = GROUPS[n]
    inv = {x for x in G.els if G.order(x) == 2}
    expect = {G.refl(k) for k in range(n)} | ({G.rot(n // 2)} if n % 2 == 0 else set())
    assert inv == expect and len(inv) == n + (1 - n % 2)
    cnt = Counter(G.order(x) for x in G.els)
    for d in divisors(n):
        assert sum(1 for k in range(n) if G.order(G.rot(k)) == d) == phi(d)
    for m, c in cnt.items():
        if m == 2:
            assert c == n + (1 if n % 2 == 0 else 0)
        else:
            assert n % m == 0 and c == phi(m)
done("grp.zoo.dn-involutions (n = 1..20)")

# --- grp.zoo.dn-conjugacy-classes ------------------------------------------------------------
for n in range(3, 21):
    G = GROUPS[n]
    cls = G.classes()
    for k in range(n):
        c = next(C for C in cls if G.rot(k) in C)
        assert c == frozenset([G.rot(k), G.rot(-k)])
        c = next(C for C in cls if G.refl(k) in C)
        assert c == frozenset(G.refl(m) for m in range(n) if (m - k) % gcd(2, n) == 0)
        # the explicit conjugates of the proof
        for j in range(n):
            assert G.conj(G.rot(j), G.refl(k)) == G.refl(k - 2 * j)
            assert G.conj(G.refl(j), G.refl(k)) == G.refl(2 * j - k)
            assert G.conj(G.refl(j), G.rot(k)) == G.rot(-k)
        # centralisers
        Ck = G.centraliser(G.rot(k))
        assert Ck == (frozenset(G.els) if (2 * k) % n == 0 else G.gen([G.r]))
        Cs = G.centraliser(G.refl(k))
        if n % 2:
            assert Cs == frozenset([G.e, G.refl(k)])
        else:
            assert Cs == frozenset([G.e, G.rot(n // 2), G.refl(k), G.refl(k + n // 2)])
    expected = (n + 3) // 2 if n % 2 else (n + 6) // 2
    assert len(cls) == expected
    sizes = sorted(len(C) for C in cls)
    if n % 2:
        assert sizes == sorted([1] + [2] * ((n - 1) // 2) + [n])
    else:
        assert sizes == sorted([1, 1] + [2] * (n // 2 - 1) + [n // 2, n // 2])
    assert sum(sizes) == 2 * n
for n in (1, 2):
    assert all(len(C) == 1 for C in GROUPS[n].classes())
done("grp.zoo.dn-conjugacy-classes (n = 3..20; n = 1, 2 abelian)")

# --- grp.zoo.dn-subgroups and grp.zoo.dn-subgroup-count --------------------------------------
for n in NS:
    G = GROUPS[n]
    cl, dl = cyclic_list(G), dihedral_list(G)
    for d, H in cl.items():
        assert len(H) == n // d and all(x[0] == 0 for x in H)
    for (d, k), H in dl.items():
        assert len(H) == 2 * n // d
        assert H == frozenset([G.rot(d * j) for j in range(n // d)] + [G.refl(k + d * j) for j in range(n // d)])
        # dihedral of order 2n/d: generated by r^d of order n/d and s r^k of order 2 inverting it
        a, b = G.rot(d), G.refl(k)
        assert G.order(a) == n // d and G.order(b) == 2
        assert G.conj(b, a) == G.inv(a)
        assert H == G.gen([a, b])
        # also by the two reflections s r^k and s r^(k+d), whose product is r^d
        assert H == G.gen([G.refl(k), G.refl(k + d)])
        assert G.mul(G.refl(k), G.refl(k + d)) == G.rot(d)
        assert (G.refl(k) == G.refl(k + d)) == (d == n)
    listed = list(cl.values()) + list(dl.values())
    assert len(set(listed)) == len(listed) == tau(n) + sigma(n)
    assert set(listed) == SUBS[n]
    # intersection with the rotations recovers d, and the reflections recover k mod d
    R = G.gen([G.r])
    for (d, k), H in dl.items():
        assert H & R == cl[d]
        assert {m % d for (a, m) in H if a == 1} == {k}
done("grp.zoo.dn-subgroups (n = 1..20, against a brute-force list of all subgroups)")
for n in NS:
    assert len(SUBS[n]) == tau(n) + sigma(n)
done("grp.zoo.dn-subgroup-count (n = 1..20)")

# --- grp.zoo.dn-normal-subgroups -------------------------------------------------------------
for n in NS:
    G = GROUPS[n]
    normal = {H for H in SUBS[n] if G.is_normal(H)}
    expect = set(cyclic_list(G).values()) | {frozenset(G.els)}
    if n % 2 == 0:
        expect |= {G.gen([G.rot(2), G.refl(0)]), G.gen([G.rot(2), G.refl(1)])}
    assert normal == expect
    assert len(normal) == tau(n) + (1 if n % 2 else 3)
    # the key step: a normal subgroup containing a reflection contains r^2
    for H in normal:
        if any(a == 1 for (a, k) in H):
            assert G.rot(2) in H
    # the second proof: normality tested on the generators r, s only
    for H in SUBS[n]:
        gens_ok = all(G.conj(g, h) in H for g in (G.r, G.s) for h in H)
        assert gens_ok == G.is_normal(H)
# n = 2: every subgroup is normal and the list gives all five
assert len(SUBS[2]) == 5 and all(GROUPS[2].is_normal(H) for H in SUBS[2])
done("grp.zoo.dn-normal-subgroups (n = 1..20)")

# --- grp.zoo.dn-derived-subgroup-and-quotients -----------------------------------------------
for n in NS:
    G = GROUPS[n]
    comms = {G.mul(G.mul(x, y), G.mul(G.inv(x), G.inv(y))) for x in G.els for y in G.els}
    Dn = G.gen(list(comms))
    assert Dn == G.gen([G.rot(2)])
    assert G.mul(G.mul(G.r, G.s), G.mul(G.inv(G.r), G.inv(G.s))) == G.rot(2)
    # the quotient by <r^d> has order 2d and is dihedral: images of r of order d, s of order 2
    for d in divisors(n):
        N = G.gen([G.rot(d)])
        cosets = {frozenset(G.mul(x, h) for h in N) for x in G.els}
        assert len(cosets) == 2 * d

        def cos(x):
            return frozenset(G.mul(x, h) for h in N)

        # the coset of s^a r^k depends only on (a, k mod d), and multiplies as D_d does
        Dd = D(d)
        for (a, k) in G.els:
            assert cos((a, k)) == cos((a, k % d))
        for x in Dd.els:
            for y in Dd.els:
                assert cos(G.mul(x, y)) == cos(Dd.mul(x, y))
        assert len({cos(x) for x in Dd.els}) == 2 * d
    # abelianisation: C_2 for odd n, V_4 for even n
    Q = 2 * n // len(Dn)
    assert Q == (2 if n % 2 else 4)
done("grp.zoo.dn-derived-subgroup-and-quotients (n = 1..20)")

# --- grp.zoo.dn-automorphisms ----------------------------------------------------------------
def endo_from_images(G, x, y):
    """The map s^a r^k -> y^a x^k, and whether it is an automorphism."""
    f = {(a, k): G.mul(G.pw(y, a), G.pw(x, k)) for (a, k) in G.els}
    hom = all(f[G.mul(p, q)] == G.mul(f[p], f[q]) for p in G.els for q in G.els)
    return f, hom and len(set(f.values())) == len(G.els)


for n in range(1, 21):
    G = GROUPS[n]
    autos = []
    for x in G.els:
        for y in G.els:
            f, ok = endo_from_images(G, x, y)
            if ok:
                autos.append((x, y))
    if n >= 3:
        assert len(autos) == n * phi(n)
        assert set(autos) == {(G.rot(a), G.refl(b)) for a in range(n) if gcd(a, n) == 1 for b in range(n)}
    elif n == 1:
        # r = e here, so the image of r is irrelevant; one map, the identity
        maps = {tuple(endo_from_images(G, x, y)[0][g] for g in G.els) for (x, y) in autos}
        assert len(maps) == 1
    else:
        # n = 2: every automorphism of V_4 is determined by where r and s go; there are 6
        assert len(autos) == 6
# composition law (a, b) o (c, d) = (ac, b + ad), the law of the affine maps x -> ax + b
for n in range(3, 21):
    G = GROUPS[n]
    units = [a for a in range(n) if gcd(a, n) == 1]
    assert len(units) * n == n * phi(n)
    for a, b, a2, b2 in product(units, range(n), units, range(n)):
        # alpha_{a,b} sends r^(a') to (r^a)^(a') and s r^(b') to (s r^b)(r^a)^(b')
        img_r = G.pw(G.rot(a), a2)
        img_s = G.mul(G.refl(b), G.pw(G.rot(a), b2))
        assert img_r == G.rot(a * a2) and img_s == G.refl(b + a * b2)
# the remark after the proof: conjugation inside the affine group of Z/n. In the pair model s r^b is the
# map x -> -(x + b), so x -> -x + 2c is s r^(-2c). Compute the conjugates as maps and read off (a, b).
for n in range(3, 21):
    G = GROUPS[n]
    units = [a for a in range(n) if gcd(a, n) == 1]

    def amap(a, c):
        return tuple((a * x + c) % n for x in range(n))

    def comp(p, q):  # p after q
        return tuple(p[i] for i in q)

    def minv(p):
        out = [0] * n
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    rmap = tuple((x + 1) % n for x in range(n))
    smap = tuple((-x) % n for x in range(n))
    induced = {}
    for a in units:
        for c in range(n):
            g = amap(a, c)
            cr = comp(comp(g, rmap), minv(g))
            cs = comp(comp(g, smap), minv(g))
            assert cr == tuple((x + a) % n for x in range(n))
            assert cs == tuple((-x + 2 * c) % n for x in range(n))
            induced[(a, c)] = (a % n, (-2 * c) % n)
    images = set(induced.values())
    if n % 2:
        assert len(images) == len(induced) == n * phi(n)
        assert images == {(a, b) for a in units for b in range(n)}
    else:
        assert len(images) == n * phi(n) // 2
        assert induced[(1, n // 2)] == induced[(1, 0)] == (1, 0)
done("grp.zoo.dn-automorphisms (all automorphisms by brute force n = 1..20, composition law and affine-conjugation remark n = 3..20)")

# --- grp.zoo.false-all-reflections-are-conjugate --------------------------------------------
G4 = GROUPS[4]
c = next(C for C in G4.classes() if G4.s in C)
assert c == frozenset([G4.refl(0), G4.refl(2)]) and G4.refl(1) not in c
for n in range(3, 21, 2):
    G = GROUPS[n]
    assert next(C for C in G.classes() if G.s in C) == frozenset(G.refl(k) for k in range(n))
# geometry, in the labelling of the defining lesson (s: v_k -> v_(-k), r: v_k -> v_(k+1)), where s r^k is
# x -> -(x + k): for even n the axis of s r^k passes through vertices (fixes a vertex) iff k is even.
for n in range(4, 21, 2):
    for k in range(n):
        fixed = [x for x in range(n) if (-(x + k)) % n == x]
        assert (len(fixed) == 2) == (k % 2 == 0) and len(fixed) in (0, 2)
# in D_4, s fixes v_0, v_2 and s r^2 fixes v_1, v_3: the two diagonals; s r, s r^3 fix no vertex
assert [x for x in range(4) if (-x) % 4 == x] == [0, 2]
assert [x for x in range(4) if (-(x + 2)) % 4 == x] == [1, 3]
assert all((-(x + k)) % 4 != x for x in range(4) for k in (1, 3))
done("grp.zoo.false-all-reflections-are-conjugate")

# --- grp.zoo.false-group-of-even-order-has-a-central-involution ------------------------------
G3 = GROUPS[3]
assert G3.centre() == frozenset([G3.e])
inv3 = [x for x in G3.els if G3.order(x) == 2]
assert len(inv3) == 3 and len(G3.classes()) == 3
# the number of involutions in a group of even order is odd: checked on all D_n here
for n in NS:
    G = GROUPS[n]
    assert sum(1 for x in G.els if G.order(x) == 2) % 2 == 1
done("grp.zoo.false-group-of-even-order-has-a-central-involution")

# --- grp.zoo.false-normal-subgroups-of-dn-lie-in-the-rotations -------------------------------
H = G4.gen([G4.rot(2), G4.s])
assert len(H) == 4 and G4.is_normal(H) and G4.s in H
done("grp.zoo.false-normal-subgroups-of-dn-lie-in-the-rotations")

# --- grp.zoo.false-subgroups-of-equal-order-are-conjugate -----------------------------------
Z6, S6 = G6.gen([G6.rot(3)]), G6.gen([G6.s])
assert len(Z6) == len(S6) == 2
assert all(frozenset(G6.conj(g, h) for h in S6) != Z6 for g in G6.els)
A4, B4 = G4.gen([G4.refl(0)]), G4.gen([G4.refl(1)])
assert all(frozenset(G4.conj(g, h) for h in A4) != B4 for g in G4.els)
done("grp.zoo.false-subgroups-of-equal-order-are-conjugate")

# --- grp.zoo.false-dn-splits-off-its-centre ---------------------------------------------------
def max_order(G):
    return max(G.order(x) for x in G.els)


for n in range(2, 21, 2):
    G = GROUPS[n]
    Z = G.gen([G.rot(n // 2)])
    K = G.gen([G.rot(2), G.s])  # <r^2, s>, of order n
    if n % 4 == 2:
        # internal direct product: K normal, Z central, trivial intersection, orders multiply
        assert len(K) == n and G.is_normal(K) and K & Z == frozenset([G.e])
        assert {G.mul(z, k) for z in Z for k in K} == set(G.els)
        # K is dihedral of order n: generated by r^2 of order n/2 and s inverting it
        assert G.order(G.rot(2)) == n // 2
    else:
        assert G.rot(n // 2) in K
        # C_2 x D_(n/2) has largest element order lcm(2, n/2) = n/2 < n = largest in D_n
        Dh = D(n // 2)
        lcm_max = max((Dh.order(x) * 2) // gcd(Dh.order(x), 2) for x in Dh.els)
        assert lcm_max == n // 2 < n == max_order(G)
done("grp.zoo.false-dn-splits-off-its-centre (even n = 2..20)")

# --- grp.zoo.false-n-two-follows-the-pattern -------------------------------------------------
# |Aut(D_2)| = 6 (asserted by brute force above), not 2 * phi(2) = 2; Z(D_2) = D_2 has order 4
assert 2 * phi(2) == 2
G2 = GROUPS[2]
assert len(G2.centre()) == 4
# the product of any two distinct involutions of D_2 is the third
inv2 = [x for x in G2.els if x != G2.e]
for x in inv2:
    for y in inv2:
        if x != y:
            assert G2.mul(x, y) not in (G2.e, x, y)
done("grp.zoo.false-n-two-follows-the-pattern")

# --- grp.zoo.eg-small-n-table ----------------------------------------------------------------
table = {
    "subgroups": [2, 5, 6, 10, 8, 16, 10, 19, 16, 22, 14, 34],
    "normal": [2, 5, 3, 6, 3, 7, 3, 7, 4, 7, 3, 9],
    "classes": [2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 9],
    "centre": [2, 4, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2],
    "aut": [1, 6, 6, 8, 20, 12, 42, 32, 54, 40, 110, 48],
}
for n in range(1, 13):
    G = GROUPS[n]
    assert len(SUBS[n]) == table["subgroups"][n - 1]
    assert sum(1 for H in SUBS[n] if G.is_normal(H)) == table["normal"][n - 1]
    assert len(G.classes()) == table["classes"][n - 1]
    assert len(G.centre()) == table["centre"][n - 1]
    nauts = len({tuple(endo_from_images(G, x, y)[0][g] for g in G.els)
                 for x in G.els for y in G.els if endo_from_images(G, x, y)[1]})
    assert nauts == table["aut"][n - 1]
done("grp.zoo.eg-small-n-table (automorphisms by brute force for n = 1..12)")

# --- grp.zoo.eg-subgroups-of-d4 --------------------------------------------------------------
G4 = GROUPS[4]
assert Counter(len(H) for H in SUBS[4]) == Counter({1: 1, 2: 5, 4: 3, 8: 1})
assert G4.gen([G4.rot(2), G4.refl(0)]) == frozenset([G4.e, G4.rot(2), G4.s, G4.refl(2)])
assert G4.gen([G4.rot(2), G4.refl(1)]) == frozenset([G4.e, G4.rot(2), G4.refl(1), G4.refl(3)])
nonnormal = [H for H in SUBS[4] if not G4.is_normal(H)]
assert len(nonnormal) == 4 and all(len(H) == 2 and any(a == 1 for (a, k) in H) for H in nonnormal)
for k in range(4):
    assert G4.conj(G4.r, G4.refl(k)) == G4.refl(k - 2) != G4.refl(k)
done("grp.zoo.eg-subgroups-of-d4")

# --- exercises ---------------------------------------------------------------------------------
# 01: element orders in D_12
G12 = D(12)
cnt = Counter(G12.order(x) for x in G12.els)
assert cnt == Counter({1: 1, 2: 13, 3: 2, 4: 2, 6: 2, 12: 4})
done("x.grp.zoo.dihedral-subgroups-and-centre.01")

# 02: D_6 has at least two involutions, one central; D_5 has no central involution
assert G6.rot(3) in G6.centre() and G6.order(G6.rot(3)) == 2 and G6.order(G6.s) == 2
assert not any(G5.order(z) == 2 for z in G5.centre())
done("x.grp.zoo.dihedral-subgroups-and-centre.02")

# 03: classes of D_8 and the class equation 16 = 1 + 1 + 2 + 2 + 2 + 4 + 4
G8 = GROUPS[8]
assert sorted(len(C) for C in G8.classes()) == [1, 1, 2, 2, 2, 4, 4]
done("x.grp.zoo.dihedral-subgroups-and-centre.03")

# 04: D_12: 34 subgroups, 7 of order 4, of which exactly one is normal
S12 = G12.all_subgroups()
assert len(S12) == 34 == tau(12) + sigma(12)
o4 = [H for H in S12 if len(H) == 4]
assert len(o4) == 7
assert [G12.is_normal(H) for H in o4].count(True) == 1
assert sum(1 for H in o4 if any(G12.order(x) == 4 for x in H)) == 1
assert sum(1 for H in S12 if G12.is_normal(H)) == tau(12) + 3 == 9
done("x.grp.zoo.dihedral-subgroups-and-centre.04")

# 05: true-false. (a) for odd n every subgroup of order 2 is self-normalising;
# (b) for 4 | n there are subgroups of order 4 that are not conjugate (one cyclic, one not)
for n in range(3, 21, 2):
    G = GROUPS[n]
    for H in SUBS[n]:
        if len(H) == 2:
            NH = frozenset(g for g in G.els if frozenset(G.conj(g, h) for h in H) == H)
            assert NH == H
for n in range(4, 21, 4):
    G = GROUPS[n]
    o4 = [H for H in SUBS[n] if len(H) == 4]
    kinds = {any(G.order(x) == 4 for x in H) for H in o4}
    assert kinds == {True, False}
done("x.grp.zoo.dihedral-subgroups-and-centre.05")

# 06: D_n has a normal subgroup isomorphic to V_4 exactly for n = 2, 4 (n = 1..40)
for n in range(1, 41):
    G = GROUPS.get(n) or D(n)
    found = False
    for d in divisors(n):
        for k in range(d):
            H = frozenset([G.rot(d * j) for j in range(n // d)] + [G.refl(k + d * j) for j in range(n // d)])
            if len(H) == 4 and all(G.order(x) <= 2 for x in H) and G.is_normal(H):
                found = True
    assert found == (n in (2, 4)), n
done("x.grp.zoo.dihedral-subgroups-and-centre.06 (n = 1..40; V_4 subgroups lie in the list by dn-subgroups)")

# 07: the flawed count tau(n) + n tau(n) overcounts; first n where it differs is n = 2
for n in NS:
    assert (tau(n) + n * tau(n) == tau(n) + sigma(n)) == (n == 1)
assert tau(6) + 6 * tau(6) == 28 and tau(6) + sigma(6) == 16
done("x.grp.zoo.dihedral-subgroups-and-centre.07")

# 08: order-lines; the lines' computations: (s r^k)(s r^(k+2)) ... a normal subgroup with a reflection holds r^2
for n in range(3, 21):
    G = GROUPS[n]
    for k in range(n):
        assert G.conj(G.r, G.refl(k)) == G.refl(k - 2)
        assert G.mul(G.refl(k), G.refl(k - 2)) == G.rot(-2)
done("x.grp.zoo.dihedral-subgroups-and-centre.08")

# 09: fill-step: the commutator r s r^-1 s^-1 = r^2, and s r^k s^-1 = r^-k
for n in NS:
    G = GROUPS[n]
    for k in range(n):
        assert G.conj(G.s, G.rot(k)) == G.rot(-k)
        assert G.mul(G.mul(G.rot(k), G.s), G.mul(G.inv(G.rot(k)), G.inv(G.s))) == G.rot(2 * k)
done("x.grp.zoo.dihedral-subgroups-and-centre.09")

# 10: subgroups of odd order lie in <r> and are normal
for n in NS:
    G = GROUPS[n]
    R = G.gen([G.r])
    for H in SUBS[n]:
        if len(H) % 2:
            assert H <= R and G.is_normal(H)
done("x.grp.zoo.dihedral-subgroups-and-centre.10")

# 11: for odd n, D_(2n) is the internal direct product of <r^n> (central, order 2) and <r^2, s> (order 2n)
for n in range(1, 11, 2):
    G = D(2 * n)
    Z = G.gen([G.rot(n)])
    K = G.gen([G.rot(2), G.s])
    assert Z == G.centre() if 2 * n >= 3 else True
    assert len(K) == 2 * n and G.is_normal(K) and G.is_normal(Z) and K & Z == frozenset([G.e])
    assert all(G.mul(z, k) == G.mul(k, z) for z in Z for k in K)
    assert {G.mul(z, k) for z in Z for k in K} == set(G.els)
    assert G.order(G.rot(2)) == n
done("x.grp.zoo.dihedral-subgroups-and-centre.11")

# 12: Inn(D_n) has order 2n / |Z|; every automorphism is inner only for n = 1, 3 (n = 1..20)
for n in NS:
    G = GROUPS[n]
    inn = {tuple(G.conj(g, x) for x in G.els) for g in G.els}
    assert len(inn) == 2 * n // len(G.centre())
    if n >= 3:
        aut = n * phi(n)
    elif n == 1:
        aut = 1
    else:
        aut = 6
    assert (len(inn) == aut) == (n in (1, 3))
    if n >= 3:
        # the inner automorphisms are r -> r^(+-1), s -> s r^(even)
        imgs = {(G.conj(g, G.r), G.conj(g, G.s)) for g in G.els}
        assert imgs == {(G.rot(a), G.refl(b)) for a in (1, -1) for b in range(0, 2 * n, 2)}
        # b runs over the subgroup of Z/n generated by 2: all of Z/n for odd n, the even residues for even n
        assert {b % n for b in range(0, 2 * n, 2)} == (set(range(n)) if n % 2 else set(range(0, n, 2)))
        assert len(imgs) == (2 * n if n % 2 else n) == len(inn)
done("x.grp.zoo.dihedral-subgroups-and-centre.12")

# 13: <r> is characteristic for n >= 3: it is the only cyclic subgroup of order n; not for n = 2
for n in range(3, 21):
    G = GROUPS[n]
    cyc_n = [H for H in SUBS[n] if len(H) == n and any(G.order(x) == n for x in H)]
    assert cyc_n == [G.gen([G.r])]
G2 = GROUPS[2]
swap = {G2.e: G2.e, G2.r: G2.s, G2.s: G2.r, G2.refl(1): G2.refl(1)}
assert all(swap[G2.mul(x, y)] == G2.mul(swap[x], swap[y]) for x in G2.els for y in G2.els)
done("x.grp.zoo.dihedral-subgroups-and-centre.13")

# 14: |Aut(D_n)| for n = 3, 5, 6, 8, 12 and Aut(D_5) is the affine group of Z/5, of order 20
for n, a in [(3, 6), (5, 20), (6, 12), (8, 32), (12, 48)]:
    assert n * phi(n) == a
# the affine group of Z/5 acts sharply 2-transitively: one map for each ordered pair of distinct points
aff5 = [(a, b) for a in range(1, 5) for b in range(5)]
pairs = Counter(((0 * a + b) % 5, (1 * a + b) % 5) for a, b in aff5)
assert len(pairs) == 20 and all(v == 1 for v in pairs.values())
done("x.grp.zoo.dihedral-subgroups-and-centre.14")

# 15: every quotient of D_n by a normal subgroup is trivial, C_2, or D_d for d | n
for n in NS:
    G = GROUPS[n]
    for N in SUBS[n]:
        if G.is_normal(N):
            q = 2 * n // len(N)
            if any(a == 1 for (a, k) in N):
                assert q in (1, 2)
            else:
                d = n // len(N)
                assert N == G.gen([G.rot(d)]) and q == 2 * d
done("x.grp.zoo.dihedral-subgroups-and-centre.15")

# 16: conjugacy classes of subgroups: 2 tau(n) + tau(n/2) for even n, 2 tau(n) for odd n
for n in NS:
    G = GROUPS[n]
    remaining, ncl = set(SUBS[n]), 0
    while remaining:
        H = remaining.pop()
        conjs = {frozenset(G.conj(g, h) for h in H) for g in G.els}
        remaining -= conjs
        ncl += 1
    expect = 2 * tau(n) + (tau(n // 2) if n % 2 == 0 else 0)
    assert ncl == expect, (n, ncl, expect)
    assert expect <= 3 * tau(n)
    # fewer classes than subgroups exactly when n >= 3
    assert (ncl < len(SUBS[n])) == (n >= 3) and ncl <= len(SUBS[n])
    if n <= 8:
        assert ncl == [2, 5, 4, 8, 4, 10, 4, 11][n - 1]
    # (c) subgroups of equal order are always conjugate exactly when n is odd
    by_order = {}
    for H in SUBS[n]:
        by_order.setdefault(len(H), []).append(H)
    all_conj = all(
        any(frozenset(G.conj(g, h) for h in A) == B for g in G.els)
        for hs in by_order.values() for A in hs for B in hs)
    assert all_conj == (n % 2 == 1), n
done("x.grp.zoo.dihedral-subgroups-and-centre.16 (n = 1..20)")
