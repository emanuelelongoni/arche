"""Checks of the concrete claims in 12-modular-lattice.md.

Run from the cluster directory: python3 checks/modular_lattice.py
Plain Python; no third-party packages. Finite groups are built as permutation groups
on 0, 1, ..., n-1: a permutation is a tuple p with p[i] the image of i, and products
are taken right to left, as in the lesson: (a b)(i) = a(b(i)). Points are numbered
from 0 here and from 1 in the lesson. Abstract groups (Q_8, the dicyclic group of
order 12) are turned into permutation groups by left multiplication on themselves.
Finite lattices are handled through their order relation: meets and joins are
computed as greatest lower and least upper bounds.
"""
from itertools import combinations, permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


def lcm(a, b):
    if a == 0 or b == 0:
        return 0
    return a * b // gcd(a, b)


# --- permutation groups ----------------------------------------------------------------

def mul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def identity(n):
    return tuple(range(n))


def inv(g):
    out = [0] * len(g)
    for i, x in enumerate(g):
        out[x] = i
    return tuple(out)


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def pw(g, k):
    out = identity(len(g))
    for _ in range(k):
        out = mul(g, out)
    return out


def closure(gens, n):
    group = {identity(n)}
    frontier = [identity(n)]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = mul(h, g)
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
    return frozenset(group)


def degree(G):
    return len(next(iter(G)))


def subgroups(G):
    """Every subgroup of the finite group G: close the cyclic subgroups under joins."""
    n = degree(G)
    cyclic = {closure([g], n) for g in G}
    subs = set(cyclic)
    frontier = list(subs)
    while frontier:
        new = []
        for H in frontier:
            for C in cyclic:
                if not C <= H:
                    J = closure(list(H | C), n)
                    if J not in subs:
                        subs.add(J)
                        new.append(J)
        frontier = new
    return sorted(subs, key=lambda H: (len(H), sorted(H)))


def gjoin(H, K):
    return closure(list(H | K), degree(H))


def prod_set(H, K):
    return frozenset(mul(h, k) for h in H for k in K)


def conj(g, H):
    return frozenset(mul(mul(g, h), inv(g)) for h in H)


def is_normal(H, G):
    return all(conj(g, H) == H for g in G)


def is_abelian(H):
    return all(mul(a, b) == mul(b, a) for a in H for b in H)


def is_cyclic(H):
    return any(closure([g], degree(H)) == H for g in H)


def cayley(elts, op):
    idx = {x: i for i, x in enumerate(elts)}
    return frozenset(tuple(idx[op(g, x)] for x in elts) for g in elts), idx


def direct(G, H):
    m = degree(G)
    return frozenset(tuple(list(g) + [m + x for x in h]) for g in G for h in H)


def cyclic_group(n):
    return closure([cyc(n, tuple(range(n)))], n)


def dihedral(n):
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return closure([r, s], n)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# --- finite lattices given by an order ------------------------------------------------------

class Lattice:
    """A finite poset given by its elements and a relation leq; meets and joins by search."""

    def __init__(self, elts, leq):
        self.elts = list(elts)
        self.leq = leq
        self._meet, self._join = {}, {}
        for x in self.elts:
            for y in self.elts:
                lower = [z for z in self.elts if leq(z, x) and leq(z, y)]
                upper = [z for z in self.elts if leq(x, z) and leq(y, z)]
                glb = [z for z in lower if all(leq(w, z) for w in lower)]
                lub = [z for z in upper if all(leq(z, w) for w in upper)]
                assert len(glb) == 1 and len(lub) == 1, "not a lattice"
                self._meet[x, y], self._join[x, y] = glb[0], lub[0]

    def meet(self, x, y):
        return self._meet[x, y]

    def join(self, x, y):
        return self._join[x, y]

    def lt(self, x, y):
        return x != y and self.leq(x, y)

    def modular_failures(self):
        return [(x, y, z) for x in self.elts for y in self.elts for z in self.elts
                if self.leq(x, z) and self.join(x, self.meet(y, z)) != self.meet(self.join(x, y), z)]

    def is_modular(self):
        return not self.modular_failures()

    def distributive_failures(self):
        return [(x, y, z) for x in self.elts for y in self.elts for z in self.elts
                if self.meet(x, self.join(y, z)) != self.join(self.meet(x, y), self.meet(x, z))]

    def is_distributive(self):
        return not self.distributive_failures()

    def bottom(self):
        return next(x for x in self.elts if all(self.leq(x, y) for y in self.elts))

    def top(self):
        return next(x for x in self.elts if all(self.leq(y, x) for y in self.elts))

    def covers(self, x, y):
        return self.lt(x, y) and not any(self.lt(x, z) and self.lt(z, y) for z in self.elts)

    def maximal_chains(self, a=None, b=None):
        a = self.bottom() if a is None else a
        b = self.top() if b is None else b
        out = []

        def walk(path):
            x = path[-1]
            if x == b:
                out.append(list(path))
                return
            for y in self.elts:
                if self.covers(x, y) and self.leq(y, b):
                    walk(path + [y])
        walk([a])
        return out

    def chain_lengths(self, a=None, b=None):
        return {len(c) - 1 for c in self.maximal_chains(a, b)}

    def is_sublattice(self, S):
        return all(self.meet(x, y) in S and self.join(x, y) in S for x in S for y in S)

    def pentagons(self):
        """Sublattices {p, a, c, b, q} with p < a < c < q, p < b < q, b incomparable with a and c."""
        out = []
        for a in self.elts:
            for c in self.elts:
                if not self.lt(a, c):
                    continue
                for b in self.elts:
                    if self.leq(b, a) or self.leq(a, b) or self.leq(b, c) or self.leq(c, b):
                        continue
                    if self.meet(a, b) == self.meet(c, b) and self.join(a, b) == self.join(c, b):
                        out.append((self.meet(a, b), a, c, b, self.join(a, b)))
        return out

    def diamonds(self):
        """Sublattices {p, x, y, z, q} with x, y, z pairwise incomparable, equal pairwise meets and joins."""
        out = []
        for x, y, z in combinations(self.elts, 3):
            if any(self.leq(u, v) for u, v in permutations((x, y, z), 2)):
                continue
            m = {self.meet(x, y), self.meet(y, z), self.meet(x, z)}
            j = {self.join(x, y), self.join(y, z), self.join(x, z)}
            if len(m) == 1 and len(j) == 1:
                out.append((m.pop(), x, y, z, j.pop()))
        return out


def sub_lattice(G):
    subs = subgroups(G)
    return Lattice(subs, lambda H, K: H <= K), subs


def nsub_lattice(G):
    subs = [H for H in subgroups(G) if is_normal(H, G)]
    return Lattice(subs, lambda H, K: H <= K), subs


def divisor_lattice(n):
    return Lattice(divisors(n), lambda a, b: b % a == 0)


def iso_type(lat):
    """A canonical form of a small lattice: the sorted list of its order relations under the best relabelling."""
    elts = lat.elts
    best = None
    for perm in permutations(range(len(elts))):
        rel = tuple(sorted((perm[i], perm[j]) for i in range(len(elts)) for j in range(len(elts))
                           if lat.leq(elts[i], elts[j])))
        if best is None or rel < best:
            best = rel
    return best


def lattice_from_relation(n, rel):
    return Lattice(range(n), lambda a, b: (a, b) in rel)


N5_REL = {(i, i) for i in range(5)} | {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)}
M3_REL = {(i, i) for i in range(5)} | {(0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4)}
N5 = lattice_from_relation(5, N5_REL)     # 0 < a=1 < c=2 < 1=4, 0 < b=3 < 4
M3 = lattice_from_relation(5, M3_REL)     # 0 < 1, 2, 3 < 4
N5_TYPE, M3_TYPE = iso_type(N5), iso_type(M3)


def restrict(lat, S):
    S = list(S)
    return Lattice(S, lat.leq)


# --- the groups of the lesson --------------------------------------------------------------

va, vb = cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3))
V4 = closure([va, vb], 4)
E4 = closure([], 4)
Va, Vb, Vab = closure([va], 4), closure([vb], 4), closure([mul(va, vb)], 4)

S3 = closure([cyc(3, (0, 1)), cyc(3, (0, 1, 2))], 3)
T12, T13, T23 = (closure([cyc(3, c)], 3) for c in [(0, 1), (0, 2), (1, 2)])
A3 = closure([cyc(3, (0, 1, 2))], 3)

r, s = cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))       # r = (1 2 3 4), s = (2 4), s r s = r^-1
D4 = closure([r, s], 4)
r2, r3 = pw(r, 2), pw(r, 3)
rs = mul(r, s)
Z_D4 = closure([r2], 4)
R4 = closure([r], 4)
K1 = closure([s, r2], 4)
K2 = closure([rs, r2], 4)
Hs, Hrs = closure([s], 4), closure([rs], 4)
assert mul(mul(s, r), s) == inv(r)
assert K1 == frozenset({identity(4), r2, s, mul(r2, s)})
assert K2 == frozenset({identity(4), r2, rs, mul(r3, s)})


def q_mul(x, y):
    """Q_8 as pairs (sign, unit) with unit in 1, i, j, k."""
    table = {('1', u): (1, u) for u in '1ijk'}
    table.update({(u, '1'): (1, u) for u in '1ijk'})
    table.update({('i', 'i'): (-1, '1'), ('j', 'j'): (-1, '1'), ('k', 'k'): (-1, '1'),
                  ('i', 'j'): (1, 'k'), ('j', 'k'): (1, 'i'), ('k', 'i'): (1, 'j'),
                  ('j', 'i'): (-1, 'k'), ('k', 'j'): (-1, 'i'), ('i', 'k'): (-1, 'j')})
    sg, u = table[x[1], y[1]]
    return (x[0] * y[0] * sg, u)


Q8_ELTS = [(sg, u) for sg in (1, -1) for u in '1ijk']
Q8, Q8_IDX = cayley(Q8_ELTS, q_mul)
Q8_PERM = {x: next(g for g in Q8 if g[Q8_IDX[(1, '1')]] == Q8_IDX[x]) for x in Q8_ELTS}


def q8_sub(*names):
    return closure([Q8_PERM[n] for n in names], 8)


Q_Z = q8_sub((-1, '1'))
Q_I, Q_J, Q_K = q8_sub((1, 'i')), q8_sub((1, 'j')), q8_sub((1, 'k'))


def dic_mul(x, y):
    """The dicyclic group of order 12 as pairs (i, j): a^i x^j with a^6 = 1, x^2 = a^3, x a x^-1 = a^-1."""
    i1, j1 = x
    i2, j2 = y
    i = (i1 + (i2 if j1 % 2 == 0 else -i2)) % 6
    j = j1 + j2
    if j >= 2:
        i, j = (i + 3) % 6, j - 2
    return (i, j)


DIC_ELTS = [(i, j) for i in range(6) for j in range(2)]
DIC3, _ = cayley(DIC_ELTS, dic_mul)

A4 = closure([cyc(4, (0, 1, 2)), cyc(4, (0, 1), (2, 3))], 4)
S4 = closure([cyc(4, (0, 1, 2, 3)), cyc(4, (0, 1))], 4)
V_S4 = closure([cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3))], 4)


def C(n):
    return cyclic_group(n)


C2, C3, C4 = C(2), C(3), C(4)
GROUPS = {
    'C1': closure([], 1), 'C2': C2, 'C3': C3, 'C4': C4, 'V4': V4, 'C5': C(5), 'C6': C(6), 'S3': S3,
    'C7': C(7), 'C8': C(8), 'C4xC2': direct(C4, C2), 'C2^3': direct(direct(C2, C2), C2), 'D4': D4,
    'Q8': Q8, 'C9': C(9), 'C3xC3': direct(C3, C3), 'C10': C(10), 'D5': dihedral(5), 'C11': C(11),
    'C12': C(12), 'C6xC2': direct(C(6), C2), 'A4': A4, 'D6': dihedral(6), 'Dic3': DIC3,
}
for name, G in GROUPS.items():
    expected = {'C1': 1, 'C4xC2': 8, 'C2^3': 8, 'V4': 4, 'S3': 6, 'D4': 8, 'Q8': 8, 'C3xC3': 9,
                'D5': 10, 'C6xC2': 12, 'A4': 12, 'D6': 12, 'Dic3': 12}.get(name)
    if expected is None:
        expected = int(name[1:])
    assert len(G) == expected, name
SUBLAT = {name: sub_lattice(G) for name, G in GROUPS.items()}
SUBLAT['S4'] = sub_lattice(S4)


# --- grp.order.pair-q8-and-d4 -------------------------------------------------------------
latQ, subsQ = SUBLAT['Q8']
assert len(subsQ) == 6 and set(subsQ) == {q8_sub(), Q_Z, Q_I, Q_J, Q_K, Q8}
assert all(is_normal(H, Q8) for H in subsQ)
assert all(prod_set(H, K) == gjoin(H, K) for H in subsQ for K in subsQ)
assert latQ.is_modular()
# the two triples of Case 1
assert gjoin(Q_Z, Q_J & Q_I) == Q_Z and gjoin(Q_Z, Q_J) & Q_I == Q_Z
assert gjoin(Q_I, Q_J & Q8) == Q8 and gjoin(Q_I, Q_J) & Q8 == Q8 and Q_I & Q_J == Q_Z
assert prod_set(Q_I, Q_J) == Q8
# Case 2: the triple in D_4
H, K, L = Hs, Hrs, K1
assert H <= L and K & L == closure([], 4)
assert gjoin(H, K & L) == H and gjoin(H, K) == D4 and gjoin(H, K) & L == L
HK = prod_set(H, K)
assert HK == frozenset({identity(4), s, rs, r3}) and len(HK) == 4 and gjoin(HK, HK) != HK
assert HK & L == H
assert prod_set(K, H) != HK and prod_set(K, H) == frozenset({identity(4), s, rs, r})
done("grp.order.pair-q8-and-d4")

# --- grp.order.modular-lattice (statement 3, on instances) ----------------------------------
for name, (lat, subs) in SUBLAT.items():
    G = GROUPS.get(name, S4)
    normals = [N for N in subs if is_normal(N, G)]
    nl = Lattice(normals, lambda A, B: A <= B)
    assert nl.is_modular(), name
    assert all(gjoin(M, N) == prod_set(M, N) for M in normals for N in normals)
    if is_abelian(G):
        assert lat.is_modular(), name
done("grp.order.modular-lattice")

# --- grp.order.eg-pentagon-and-diamond ---------------------------------------------------------
# N_5: 0, a, c, b, 1 = 0, 1, 2, 3, 4
assert N5.meet(1, 3) == 0 and N5.meet(2, 3) == 0 and N5.join(1, 3) == 4 and N5.join(2, 3) == 4
assert N5.meet(1, 2) == 1 and N5.join(1, 2) == 2
assert N5.join(1, N5.meet(3, 2)) == 1 and N5.meet(N5.join(1, 3), 2) == 2
assert not N5.is_modular() and not N5.is_distributive()
assert M3.is_modular() and not M3.is_distributive()
assert M3.meet(1, 2) == 0 and M3.join(1, 2) == 4
assert M3.meet(1, M3.join(2, 3)) == 1 and M3.join(M3.meet(1, 2), M3.meet(1, 3)) == 0
for n in range(1, 7):
    rel = {(i, i) for i in range(n + 2)} | {(0, i) for i in range(n + 2)} | {(i, n + 1) for i in range(n + 2)}
    Mn = lattice_from_relation(n + 2, rel)
    assert Mn.is_modular()
    assert Mn.is_distributive() == (n <= 2)
done("grp.order.eg-pentagon-and-diamond")

# --- grp.order.eg-diamonds-among-normal-subgroups -----------------------------------------------
latV, subsV = SUBLAT['V4']
assert len(subsV) == 5 and iso_type(latV) == M3_TYPE
nQ, nsubsQ = nsub_lattice(Q8)
above = [H for H in nsubsQ if Q_Z <= H]
assert set(above) == {Q_Z, Q_I, Q_J, Q_K, Q8} and iso_type(restrict(nQ, above)) == M3_TYPE
assert nQ.is_modular() and not nQ.is_distributive()
nD, nsubsD = nsub_lattice(D4)
assert set(nsubsD) == {closure([], 4), Z_D4, R4, K1, K2, D4}
aboveD = [H for H in nsubsD if Z_D4 <= H]
assert set(aboveD) == {Z_D4, R4, K1, K2, D4} and iso_type(restrict(nD, aboveD)) == M3_TYPE
assert nD.is_modular() and not nD.is_distributive()
done("grp.order.eg-diamonds-among-normal-subgroups")

# --- grp.order.eg-diamond-isomorphism-in-divisors-and-s4 ---------------------------------------
D60 = divisor_lattice(60)
a, b = 12, 10
assert gcd(a, b) == 2 and lcm(a, b) == 60
low = [x for x in divisors(60) if x % 2 == 0 and 12 % x == 0]
high = [y for y in divisors(60) if y % 10 == 0]
assert low == [2, 4, 6, 12] and high == [10, 20, 30, 60]
assert [lcm(x, b) for x in low] == [10, 20, 30, 60]
assert [gcd(y, a) for y in high] == [2, 4, 6, 12]
assert all(high[i] // low[i] == 5 for i in range(4))
# S_4, N = V, H = the permutations fixing the point 4 (index 3 here)
H_S3 = frozenset(g for g in S4 if g[3] == 3)
assert len(H_S3) == 6 and H_S3 & V_S4 == closure([], 4) and prod_set(H_S3, V_S4) == S4
subs_S4 = SUBLAT['S4'][1]
lowS = [K for K in subs_S4 if K <= H_S3]
highS = [M for M in subs_S4 if V_S4 <= M]
assert len(lowS) == 6 and len(highS) == 6
image = {K: prod_set(K, V_S4) for K in lowS}
assert set(image.values()) == set(highS)
assert all(image[K] & H_S3 == K for K in lowS)
assert all(prod_set(M & H_S3, V_S4) == M for M in highS)
assert sorted(len(M) for M in highS) == [4, 8, 8, 8, 12, 24]
for K in lowS:
    for K2_ in lowS:
        if K <= K2_:
            assert len(K2_) // len(K) == len(image[K2_]) // len(image[K])
assert image[frozenset(g for g in H_S3 if g == identity(4) or len(set(range(4)) - {i for i in range(4) if g[i] == i}) == 3)] \
    == A4
assert not SUBLAT['S4'][0].is_modular()
done("grp.order.eg-diamond-isomorphism-in-divisors-and-s4")

# --- grp.order.eg-chains-in-a4 -----------------------------------------------------------------
latA4, subsA4 = SUBLAT['A4']
assert len(subsA4) == 10 and latA4.chain_lengths() == {2, 3}
x_, z_, y_ = closure([cyc(4, (0, 1), (2, 3))], 4), V_S4, closure([cyc(4, (0, 1, 2))], 4)
assert x_ <= z_ and gjoin(x_, y_ & z_) == x_ and gjoin(x_, y_) == A4 and gjoin(x_, y_) & z_ == z_
pentA4 = [closure([], 4), x_, z_, y_, A4]
assert latA4.is_sublattice(pentA4) and iso_type(restrict(latA4, pentA4)) == N5_TYPE
assert not any(len(H) == 6 for H in subsA4)
nA4, nsubsA4 = nsub_lattice(A4)
assert sorted(len(H) for H in nsubsA4) == [1, 4, 12]
assert not latA4.is_modular()
done("grp.order.eg-chains-in-a4")

# --- grp.order.eg-power-set-boolean-algebra ---------------------------------------------------
X = (1, 2, 3)
PX = [frozenset(c) for k in range(4) for c in combinations(X, k)]
latP = Lattice(PX, lambda A, B: A <= B)
assert latP.is_distributive() and len(PX) == 8
full = frozenset(X)
for A in PX:
    comps = [B for B in PX if latP.meet(A, B) == frozenset() and latP.join(A, B) == full]
    assert comps == [full - A]
for A in PX:
    for B in PX:
        assert full - (A & B) == (full - A) | (full - B) and full - (A | B) == (full - A) & (full - B)
D30 = divisor_lattice(30)
to_div = {A: (2 if 1 in A else 1) * (3 if 2 in A else 1) * (5 if 3 in A else 1) for A in PX}
assert sorted(to_div.values()) == divisors(30)
assert all(gcd(to_div[A], to_div[B]) == to_div[A & B] and lcm(to_div[A], to_div[B]) == to_div[A | B]
           for A in PX for B in PX)
assert all(30 // to_div[A] == to_div[full - A] for A in PX)
latC30, subsC30 = sub_lattice(C(30))
assert len(subsC30) == 8 and latC30.is_distributive()
done("grp.order.eg-power-set-boolean-algebra")

# --- grp.order.eg-small-groups-sorted (and the table of orders up to 12) ------------------------
expected = {
    'C1': (True, True), 'C2': (True, True), 'C3': (True, True), 'C4': (True, True), 'V4': (True, False),
    'C5': (True, True), 'C6': (True, True), 'S3': (True, False), 'C7': (True, True), 'C8': (True, True),
    'C4xC2': (True, False), 'C2^3': (True, False), 'D4': (False, False), 'Q8': (True, False),
    'C9': (True, True), 'C3xC3': (True, False), 'C10': (True, True), 'D5': (True, False),
    'C11': (True, True), 'C12': (True, True), 'C6xC2': (True, False), 'A4': (False, False),
    'D6': (False, False), 'Dic3': (True, False), 'S4': (False, False),
}
for name, (mod, dist) in expected.items():
    lat = SUBLAT[name][0]
    assert lat.is_modular() == mod, name
    assert lat.is_distributive() == dist, name
    G = GROUPS.get(name, S4)
    assert dist == is_cyclic(G), name           # Ore's theorem on these groups
# the dicyclic group: 8 subgroups, unique involution, subgroups of orders 1, 2, 3, 4, 4, 4, 6, 12
latDic, subsDic = SUBLAT['Dic3']
assert sorted(len(H) for H in subsDic) == [1, 2, 3, 4, 4, 4, 6, 12]
inv_dic = [g for g in DIC3 if g != identity(12) and mul(g, g) == identity(12)]
assert len(inv_dic) == 1
Zdic = closure(inv_dic, 12)
C3dic = next(H for H in subsDic if len(H) == 3)
assert all(Zdic <= H for H in subsDic if len(H) > 1 and H != C3dic)
assert not Zdic <= C3dic
# in the lesson's notation: a of order 6, b of order 4, b a b^-1 = a^-1, b^2 = a^3
A_ = next(g for g in DIC3 if len(closure([g], 12)) == 6)
B_ = next(g for g in DIC3 if len(closure([g], 12)) == 4)
assert mul(mul(B_, A_), inv(B_)) == inv(A_) and mul(B_, B_) == pw(A_, 3)
order4 = [g for g in DIC3 if len(closure([g], 12)) == 4]
assert len(order4) == 6 and set(order4) == {mul(pw(A_, i), B_) for i in range(6)}
fours = {closure([mul(pw(A_, i), B_)], 12) for i in range(3)}
assert len(fours) == 3 and fours == {H for H in subsDic if len(H) == 4}
assert all(F1 & F2 == Zdic and gjoin(F1, F2) == DIC3 for F1 in fours for F2 in fours if F1 != F2)
assert next(H for H in subsDic if len(H) == 6) == closure([A_], 12)
assert not latDic.pentagons() and latDic.diamonds()
assert latDic.chain_lengths() == {3}
# D_6 (order 12) has a pentagon; the one in the lesson, in S_3 x C_2 coordinates
S3xC2 = direct(S3, C2)
latSC, subsSC = sub_lattice(S3xC2)
t12, t13, c = (cyc(3, (0, 1)) + (3, 4)), (cyc(3, (0, 2)) + (3, 4)), (0, 1, 2, 4, 3)
Hp = closure([t12], 5)
Lp = closure([t12, c], 5)
Kp = closure([mul(c, t13)], 5)
assert len(Lp) == 4 and len(Kp) == 2 and Kp & Lp == closure([], 5)
assert gjoin(Hp, Kp) == S3xC2 and gjoin(Hp, Kp & Lp) == Hp and gjoin(Hp, Kp) & Lp == Lp
assert len(subsSC) == len(SUBLAT['D6'][1]) == 16 and not latSC.is_modular()
done("grp.order.eg-small-groups-sorted")

# --- grp.order.false-subgroup-lattice-modular ----------------------------------------------------
latD4, subsD4 = SUBLAT['D4']
pent = [closure([], 4), Hs, K1, Hrs, D4]
assert latD4.is_sublattice(pent) and iso_type(restrict(latD4, pent)) == N5_TYPE
for name in ['C1', 'C2', 'C3', 'C4', 'V4', 'C5', 'C6', 'S3', 'C7']:
    assert SUBLAT[name][0].is_modular(), name
    assert max(SUBLAT[name][0].chain_lengths()) <= 2, name
for name in ['C8', 'C4xC2', 'C2^3', 'Q8']:
    assert SUBLAT[name][0].is_modular(), name
done("grp.order.false-subgroup-lattice-modular")

# --- grp.order.false-normal-l-suffices ------------------------------------------------------------
assert is_normal(K1, D4) and len(D4) // len(K1) == 2
for name, (lat, subs) in list(SUBLAT.items()):
    G = GROUPS.get(name, S4)
    normal = {H_: is_normal(H_, G) for H_ in subs}
    for H_ in subs:
        for L_ in subs:
            if not H_ <= L_:
                continue
            for K_ in subs:
                if normal[H_] or normal[K_]:
                    assert lat.join(H_, lat.meet(K_, L_)) == lat.meet(lat.join(H_, K_), L_), name
done("grp.order.false-normal-l-suffices")

# --- grp.order.false-equal-chain-lengths-imply-modular -----------------------------------------
assert latD4.chain_lengths() == {3} and latD4.pentagons()
done("grp.order.false-equal-chain-lengths-imply-modular")

# --- grp.order.false-pentagon-as-subposet ------------------------------------------------------------
D12 = divisor_lattice(12)
P5 = [1, 2, 4, 3, 12]
assert D12.is_distributive()
assert iso_type(Lattice(P5, D12.leq)) == N5_TYPE      # ordered like N_5, and a lattice in that order
assert not D12.is_sublattice(P5) and lcm(2, 3) == 6


def naturally_labelled_lattices(n):
    """Every lattice on 0..n-1 whose order extends the usual order of the labels, one per type."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = {}
    for bits in range(2 ** len(pairs)):
        rel = {(i, i) for i in range(n)} | {pairs[k] for k in range(len(pairs)) if bits >> k & 1}
        if any((i, j) in rel and (j, k) in rel and (i, k) not in rel
               for i in range(n) for j in range(n) for k in range(n)):
            continue
        try:
            lat = lattice_from_relation(n, rel)
        except AssertionError:
            continue
        seen.setdefault(iso_type(lat), lat)
    return list(seen.values())


LATTICES = {n: naturally_labelled_lattices(n) for n in range(1, 6)}
assert [len(LATTICES[n]) for n in range(1, 6)] == [1, 1, 1, 2, 5]
# a five-element lattice containing five elements ordered like N_5 is N_5
for lat in LATTICES[5]:
    contains = iso_type(lat) == N5_TYPE
    assert contains == (not lat.is_modular())
done("grp.order.false-pentagon-as-subposet")

# --- grp.order.false-abelian-subgroup-lattice-distributive -----------------------------------------
assert is_abelian(V4) and not latV.is_distributive()
assert [latV.meet(Va, latV.join(Vb, Vab)), latV.join(latV.meet(Va, Vb), latV.meet(Va, Vab))] == [Va, E4]
for name in ['C1', 'C2', 'C3', 'C4']:
    assert SUBLAT[name][0].is_distributive()
done("grp.order.false-abelian-subgroup-lattice-distributive")

# --- grp.order.false-cancellation-without-comparability --------------------------------------------
assert Va & Vb == Va & Vab == E4 and gjoin(Va, Vb) == gjoin(Va, Vab) == V4 and Vb != Vab
done("grp.order.false-cancellation-without-comparability")

# --- grp.order.false-modular-means-permutable ---------------------------------------------------------
latS3 = SUBLAT['S3'][0]
assert latS3.is_modular() and latS3.chain_lengths() == {2}
assert prod_set(T12, T13) != prod_set(T13, T12) and len(prod_set(T12, T13)) == 4
done("grp.order.false-modular-means-permutable")

# --- Exercises ----------------------------------------------------------------------------------
# Exercise 1
assert gjoin(x_, y_ & z_) == x_ and gjoin(x_, y_) & z_ == V_S4
assert gjoin(Q_Z, Q_I & Q_J) == Q_Z and gjoin(Q_Z, Q_I) & Q_J == Q_Z
assert Q_I & Q_J == Q_Z
assert gcd(15, 6) == 3 and lcm(2, 3) == 6 and lcm(2, 15) == 30 and gcd(30, 6) == 6
done("x.grp.order.modular-lattice.01")

# Exercise 2
assert all(lat.is_distributive() for n in range(1, 5) for lat in LATTICES[n])
non_dist5 = [lat for lat in LATTICES[5] if not lat.is_distributive()]
assert sorted(iso_type(l) for l in non_dist5) == sorted([N5_TYPE, M3_TYPE])
done("x.grp.order.modular-lattice.02")

# Exercise 4
small = ['C1', 'C2', 'C3', 'C4', 'V4', 'C5', 'C6', 'S3', 'C7', 'C8', 'C4xC2', 'C2^3', 'D4', 'Q8']
first_nonmod = [n for n in small if not SUBLAT[n][0].is_modular()]
first_nondist = [n for n in small if not SUBLAT[n][0].is_distributive()]
assert first_nonmod == ['D4'] and first_nondist[0] == 'V4'
nS3, _ = nsub_lattice(S3)
assert nS3.is_distributive() and not is_abelian(S3) and latS3.is_modular()
assert prod_set(T12, T13) != prod_set(T13, T12)
latC6, subsC6 = SUBLAT['C6']
assert latC6.is_distributive() and len(subsC6) == 4 and not all(H <= K or K <= H for H in subsC6 for K in subsC6)
done("x.grp.order.modular-lattice.04")

# Exercise 9
low2 = [x for x in divisors(60) if x % 2 == 0 and 20 % x == 0]
high2 = [y for y in divisors(60) if y % 6 == 0]
assert low2 == [2, 4, 10, 20] and high2 == [6, 12, 30, 60]
assert [lcm(x, 6) for x in low2] == [6, 12, 30, 60] and [gcd(y, 20) for y in high2] == [2, 4, 10, 20]
# in N_5 with a = c (2) and b (3): [a meet b, a] = {0, 1, 2}, [b, a join b] = {3, 4}
assert [N5.join(x, 3) for x in (0, 1, 2)] == [3, 4, 4] and [N5.meet(y, 2) for y in (3, 4)] == [0, 2]
assert R4 & K1 == Z_D4 and prod_set(R4, K1) == D4
assert [prod_set(X_, K1) for X_ in (Z_D4, R4)] == [K1, D4] and [Y_ & R4 for Y_ in (K1, D4)] == [Z_D4, R4]
done("x.grp.order.modular-lattice.09")

# Exercise 10
nS4, nsubsS4 = nsub_lattice(S4)
assert sorted(len(H) for H in nsubsS4) == [1, 4, 12, 24] and nS4.chain_lengths() == {3}
latC60, _ = sub_lattice(C(60))
assert latC60.chain_lengths() == {4}
assert latQ.chain_lengths() == {3}
assert latA4.chain_lengths() == {2, 3}
assert len(latC60.maximal_chains()) == 12
done("x.grp.order.modular-lattice.10")

# Exercise 12
def squarefree(n):
    return all(n % (p * p) for p in range(2, n + 1))


for n in range(1, 101):
    Dn = divisor_lattice(n)
    complemented = all(any(gcd(x, y) == 1 and lcm(x, y) == n for y in divisors(n)) for x in divisors(n))
    assert complemented == squarefree(n), n
assert [y for y in range(5) if M3.meet(1, y) == 0 and M3.join(1, y) == 4] == [2, 3]
assert [K_ for K_ in subsV if K_ & Va == E4 and gjoin(K_, Va) == V4] == [Vb, Vab] or \
    sorted(map(sorted, [K_ for K_ in subsV if K_ & Va == E4 and gjoin(K_, Va) == V4])) == sorted(map(sorted, [Vb, Vab]))
done("x.grp.order.modular-lattice.12")

# Exercise 13: the median identity fails in M_3 and N_5, holds in the distributive lattices up to 5 elements
def median_holds(lat):
    for x in lat.elts:
        for y in lat.elts:
            for z in lat.elts:
                left = lat.join(lat.join(lat.meet(x, y), lat.meet(y, z)), lat.meet(z, x))
                right = lat.meet(lat.meet(lat.join(x, y), lat.join(y, z)), lat.join(z, x))
                if left != right:
                    return False
    return True


assert not median_holds(M3) and not median_holds(N5)
assert all(median_holds(lat) == lat.is_distributive() for n in range(1, 6) for lat in LATTICES[n])
assert M3.join(M3.join(M3.meet(1, 2), M3.meet(2, 3)), M3.meet(3, 1)) == 0
assert M3.meet(M3.meet(M3.join(1, 2), M3.join(2, 3)), M3.join(3, 1)) == 4
done("x.grp.order.modular-lattice.13")

# Exercise 14
for name, G, dist in [('S3', S3, True), ('A4', A4, True), ('S4', S4, True),
                      ('V4', V4, False), ('Q8', Q8, False), ('D4', D4, False)]:
    assert nsub_lattice(G)[0].is_distributive() == dist, name
done("x.grp.order.modular-lattice.14")

# Exercise 15: M_3 or N_5 in Sub(C_p x C_p), Sub(S_3), the partitions of a 3-set and of a 4-set
for p in (2, 3, 5):
    latP_, subsP_ = sub_lattice(direct(C(p), C(p)))
    assert len(subsP_) == p + 3 and sum(1 for H in subsP_ if len(H) == p) == p + 1
    assert latP_.is_modular() and latP_.diamonds()
assert latS3.diamonds() and len(SUBLAT['S3'][1]) == 6


def partitions(elems):
    elems = list(elems)
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [p[i] | {first}] + p[i + 1:]
        yield p + [frozenset({first})]


def part_set(p):
    return frozenset(frozenset(b) for b in p)


def refines(P, Q):
    return all(any(B <= B2 for B2 in Q) for B in P)


Pi3 = [part_set(p) for p in partitions(range(3))]
Pi4 = [part_set(p) for p in partitions(range(4))]
assert len(Pi3) == 5 and len(Pi4) == 15
lat3 = Lattice(Pi3, refines)
lat4 = Lattice(Pi4, refines)
assert iso_type(lat3) == M3_TYPE
assert not lat4.is_modular()
zero = part_set([{0}, {1}, {2}, {3}])
one = part_set([{0, 1, 2, 3}])
pa = part_set([{0, 1}, {2}, {3}])
pc = part_set([{0, 1}, {2, 3}])
pb = part_set([{0, 2}, {1, 3}])
assert refines(pa, pc) and pa != pc
assert lat4.meet(pa, pb) == zero and lat4.meet(pc, pb) == zero
assert lat4.join(pa, pb) == one and lat4.join(pc, pb) == one
assert lat4.is_sublattice([zero, pa, pc, pb, one])
p12, p13, p23 = (part_set([{0, 1}, {2}, {3}]), part_set([{0, 2}, {1}, {3}]), part_set([{1, 2}, {0}, {3}]))
top3 = part_set([{0, 1, 2}, {3}])
assert all(lat4.meet(u_, v_) == zero and lat4.join(u_, v_) == top3 for u_, v_ in combinations([p12, p13, p23], 2))
done("x.grp.order.modular-lattice.15")


# Exercise 8: the witness for parts (c) and (d)
assert Hrs & K1 == closure([], 4) and is_normal(closure([], 4), D4)
assert prod_set(Hs, Hrs & K1) == prod_set(Hrs & K1, Hs)
assert gjoin(Hs, Hrs & K1) != gjoin(Hs, Hrs) & K1
done("x.grp.order.modular-lattice.08")

# Exercise 17: Sub(D_n) is modular iff n is prime, with the pentagon <s> < <r^d, s>, <rs> for 1 < d < n, d | n
def is_prime(n):
    return n > 1 and all(n % q for q in range(2, n))


for n in range(3, 13):
    G = dihedral(n)
    rr = tuple((i + 1) % n for i in range(n))
    ss = tuple((-i) % n for i in range(n))
    lat, subs = sub_lattice(G)
    assert lat.is_modular() == is_prime(n), n
    assert not lat.is_distributive()
    assert nsub_lattice(G)[0].is_modular()
    for d in range(2, n):
        if n % d == 0:
            Hd, Ld, Kd = closure([ss], n), closure([pw(rr, d), ss], n), closure([mul(rr, ss)], n)
            assert len(Ld) == 2 * n // d and Kd & Ld == closure([], n)
            assert gjoin(Hd, Kd) == G and gjoin(Hd, Kd & Ld) == Hd and Hd < Ld < G
    Rr = closure([rr], n)
    Hs_, Hrs_ = closure([ss], n), closure([mul(rr, ss)], n)
    assert Hs_ != Hrs_ and Hs_ & Rr == Hrs_ & Rr == closure([], n) and gjoin(Hs_, Rr) == gjoin(Hrs_, Rr) == G
done("x.grp.order.modular-lattice.17")

# Exercise 18 (instances): a finite modular lattice whose top is a join of atoms is complemented
def complemented(lat):
    b, t = lat.bottom(), lat.top()
    return all(any(lat.meet(x, y) == b and lat.join(x, y) == t for y in lat.elts) for x in lat.elts)


def top_is_join_of_atoms(lat):
    b, t = lat.bottom(), lat.top()
    atoms = [x for x in lat.elts if lat.covers(b, x)]
    j = b
    for x in atoms:
        j = lat.join(j, x)
    return j == t


for n in range(1, 6):
    for lat in LATTICES[n]:
        if lat.is_modular() and top_is_join_of_atoms(lat):
            assert complemented(lat)
for E in [direct(direct(C2, C2), C2), direct(C3, C3)]:
    lat, subs = sub_lattice(E)
    assert top_is_join_of_atoms(lat) and complemented(lat)
    for Hh in subs:
        assert any(Hh & Kk == lat.bottom() and prod_set(Hh, Kk) == E for Kk in subs)
done("x.grp.order.modular-lattice.18")

# Exercise 11 (instances only): d(H) = log_p |H| and |H||K| = |H meet K||H join K| in abelian p-groups
for G in [direct(C4, C2), direct(direct(C2, C2), C2), direct(C(9), C3)]:
    lat, subs = sub_lattice(G)
    p = 2 if len(G) % 2 == 0 else 3
    assert lat.is_modular()
    for Hh in subs:
        lens = lat.chain_lengths(lat.bottom(), Hh)
        assert lens == {round(__import__('math').log(len(Hh), p))}
    for Hh in subs:
        for Kk in subs:
            assert len(Hh) * len(Kk) == len(Hh & Kk) * len(gjoin(Hh, Kk))
print("all checks passed")
