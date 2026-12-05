"""Checks of the concrete claims in 05-normalisers-grow.md.

Run from the cluster directory: python3 checks/normalisers_grow.py
Plain Python; no third-party package is needed. Groups are built as sets of hashable
elements with an explicit multiplication. Permutations are tuples of images of 0..n-1,
and they compose right to left as in the lesson: (s t)(i) = s(t(i)). Points are numbered
from 0 here and from 1 in the lesson.
"""
import cmath
from itertools import product


# --- a small library of finite groups ------------------------------------------------

class Group:
    def __init__(self, elements, mul, name):
        self.elements = list(elements)
        self.mul = mul
        self.name = name
        self.set = frozenset(self.elements)
        e = [x for x in self.elements if all(mul(x, y) == y and mul(y, x) == y for y in self.elements)]
        assert len(e) == 1, name
        self.e = e[0]
        self._inv = {}
        for x in self.elements:
            for y in self.elements:
                if mul(x, y) == self.e:
                    self._inv[x] = y
                    break
            assert x in self._inv, name
        for x in self.elements:  # closure
            for y in self.elements:
                assert mul(x, y) in self.set, name
        if len(self.elements) <= 32:  # associativity, for every group of order at most 32
            for x in self.elements:
                for y in self.elements:
                    xy = mul(x, y)
                    for z in self.elements:
                        assert mul(xy, z) == mul(x, mul(y, z)), name
        self._subgroups = None

    def __len__(self):
        return len(self.elements)

    def inv(self, x):
        return self._inv[x]

    def m(self, *xs):
        out = self.e
        for x in xs:
            out = self.mul(out, x)
        return out

    def power(self, x, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def gen(self, gens):
        sub = {self.e}
        frontier = [self.e]
        gens = list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in sub:
                        sub.add(y)
                        new.append(y)
            frontier = new
        return frozenset(sub)

    def conj(self, g, x):
        return self.m(g, x, self.inv(g))

    def conj_set(self, g, H):
        return frozenset(self.conj(g, h) for h in H)

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.elements for h in H)

    def normaliser(self, H):
        return frozenset(g for g in self.elements if self.conj_set(g, H) == H)

    def centre(self):
        return frozenset(z for z in self.elements if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def subgroups(self):
        if self._subgroups is None:
            found = {frozenset([self.e])}
            frontier = list(found)
            while frontier:
                new = []
                for H in frontier:
                    for g in self.elements:
                        if g not in H:
                            K = self.gen(self._gens_of(H) + [g])
                            if K not in found:
                                found.add(K)
                                new.append(K)
                frontier = new
            self._subgroups = found
        return self._subgroups

    def _gens_of(self, H):
        gens, cur = [], frozenset([self.e])
        for h in sorted(H, key=repr):
            if h not in cur:
                gens.append(h)
                cur = self.gen(gens)
        return gens

    def maximal_subgroups(self):
        proper = [H for H in self.subgroups() if H != self.set]
        return {H for H in proper if not any(H < K for K in proper)}

    def normaliser_chain(self, H):
        chain = [H]
        while True:
            N = self.normaliser(chain[-1])
            if N == chain[-1]:
                return chain
            chain.append(N)

    def derived(self):
        return self.gen({self.m(self.inv(x), self.inv(y), x, y) for x in self.elements for y in self.elements})

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.elements for y in self.elements)


def perm_group(gens, n, name):
    def mul(a, b):  # a after b
        return tuple(a[b[i]] for i in range(n))
    ident = tuple(range(n))
    els = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in els:
                    els.add(y)
                    new.append(y)
        frontier = new
    return Group(sorted(els), mul, name)


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles (0-based)."""
    img = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            img[a] = c[(i + 1) % len(c)]
    return tuple(img)


def dihedral(m):
    """D_m, of order 2m, on the corners 0..m-1 of a regular m-gon. Returns G, r, s with s r s^-1 = r^-1."""
    r = tuple((i + 1) % m for i in range(m))
    s = tuple((-i) % m for i in range(m))
    G = perm_group([r, s], m, f"D_{m}")
    assert G.m(s, r, G.inv(s)) == G.inv(r) and G.order(r) == m and G.order(s) == 2 and len(G) == 2 * m
    return G, r, s


def abelian(*ns):
    els = list(product(*[range(n) for n in ns]))
    return Group(els, lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns)),
                 " x ".join(f"C_{n}" for n in ns))


def direct(G, H, name=None):
    els = [(a, b) for a in G.elements for b in H.elements]
    return Group(els, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), name or f"{G.name} x {H.name}")


def metacyclic(n, m, k, t, name):
    """<x, y | x^n = e, y^m = x^t, y x y^-1 = x^k>, as pairs (a, b) standing for x^a y^b, 0 <= b < m.
    Needs k^m = 1 mod n and k t = t mod n."""
    assert pow(k, m, n) == 1 and (k * t - t) % n == 0

    def mul(u, v):
        a, b = u
        c, d = v
        # x^a y^b x^c y^d = x^(a + k^b c) y^(b + d)
        a2 = (a + pow(k, b, n) * c) % n
        b2 = b + d
        if b2 >= m:
            b2 -= m
            a2 = (a2 + t) % n
        return (a2, b2)
    return Group([(a, b) for a in range(n) for b in range(m)], mul, name)


def quaternion8():
    table = {('1', '1'): (1, '1'), ('1', 'i'): (1, 'i'), ('1', 'j'): (1, 'j'), ('1', 'k'): (1, 'k'),
             ('i', '1'): (1, 'i'), ('i', 'i'): (-1, '1'), ('i', 'j'): (1, 'k'), ('i', 'k'): (-1, 'j'),
             ('j', '1'): (1, 'j'), ('j', 'i'): (-1, 'k'), ('j', 'j'): (-1, '1'), ('j', 'k'): (1, 'i'),
             ('k', '1'): (1, 'k'), ('k', 'i'): (1, 'j'), ('k', 'j'): (-1, 'i'), ('k', 'k'): (-1, '1')}

    def mul(x, y):
        s_, l = table[(x[1], y[1])]
        return (x[0] * y[0] * s_, l)
    return Group([(s_, l) for s_ in (1, -1) for l in '1ijk'], mul, "Q_8")


def heisenberg(p):
    """(a, b, c) is the matrix with rows (1, a, c), (0, 1, b), (0, 0, 1) over F_p."""
    def mul(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)
    return Group(list(product(range(p), repeat=3)), mul, f"Heis({p})")


def matrix_group(gens, name):
    """A group of 2 x 2 matrices with Gaussian integer entries, as tuples of complex numbers."""
    def mul(A, B):
        return (A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3],
                A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3])
    ident = (1 + 0j, 0j, 0j, 1 + 0j)
    els, frontier = {ident}, [ident]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in els:
                    els.add(y)
                    new.append(y)
        frontier = new
    return Group(list(els), mul, name)


def done(unit, note=""):
    print("ok", unit, note)


def instances(unit, note):
    print("instances", unit, note)


def p_of(n):
    for q in range(2, n + 1):
        if n % q == 0:
            return q


def is_p_power(n, p):
    while n % p == 0:
        n //= p
    return n == 1


# --- the groups used ----------------------------------------------------------------------
D4, r, s = dihedral(4)
e4 = D4.e
r2, r3 = D4.power(r, 2), D4.power(r, 3)
rs, r2s, r3s = D4.m(r, s), D4.m(r2, s), D4.m(r3, s)
D8, R, S = dihedral(8)
R2, R4 = D8.power(R, 2), D8.power(R, 4)
D16, R16, S16 = dihedral(16)
Q8 = quaternion8()
one, m1 = (1, '1'), (-1, '1')
qi, qj, qk = (1, 'i'), (1, 'j'), (1, 'k')
H27 = heisenberg(3)
S3 = perm_group([cyc(3, [0, 1, 2]), cyc(3, [0, 1])], 3, "S_3")
S4 = perm_group([cyc(4, [0, 1, 2, 3]), cyc(4, [0, 1])], 4, "S_4")
A4 = perm_group([cyc(4, [0, 1, 2]), cyc(4, [0, 1], [2, 3])], 4, "A_4")
C2 = abelian(2)
D4xC2 = direct(D4, C2, "D_4 x C_2")
assert (len(S3), len(S4), len(A4), len(H27), len(D16)) == (6, 24, 12, 27, 32)

order8 = [abelian(8), abelian(4, 2), abelian(2, 2, 2), D4, Q8]
SD16 = metacyclic(8, 2, 3, 0, "SD_16")
Q16 = metacyclic(8, 2, 7, 4, "Q_16")
M16 = metacyclic(8, 2, 5, 0, "M_16")
C4sC4 = metacyclic(4, 4, 3, 0, "C_4 x| C_4")
X = (0j, 1 + 0j, 1 + 0j, 0j)
Zm = (1 + 0j, 0j, 0j, -1 + 0j)
iI = (1j, 0j, 0j, 1j)
Pauli = matrix_group([X, Zm, iI], "D_4 o C_4")
# C_2^2 x| C_4, with a generator of C_4 swapping the two coordinates of C_2^2: triples (u, v, c)
C22sC4 = Group([(u, v, c) for u in range(2) for v in range(2) for c in range(4)],
               lambda a, b: ((a[0] + (b[1] if a[2] % 2 else b[0])) % 2,
                             (a[1] + (b[0] if a[2] % 2 else b[1])) % 2, (a[2] + b[2]) % 4), "C_2^2 x| C_4")
order16 = [D8, Q16, SD16, M16, C4sC4, Pauli, C22sC4, direct(C2, D4, "C_2 x D_4"), direct(C2, Q8, "C_2 x Q_8"),
           abelian(16), abelian(8, 2), abelian(4, 4), abelian(4, 2, 2), abelian(2, 2, 2, 2)]
assert all(len(G) == 16 for G in order16)
# the fourteen constructions are pairwise non-isomorphic: compare the numbers of elements of each order,
# the order of the centre, whether abelian, and the number of subgroups of each order


def invariant(G):
    orders = sorted(G.order(g) for g in G.elements)
    subs = sorted(len(H) for H in G.subgroups())
    return (tuple(orders), len(G.centre()), G.is_abelian(), tuple(subs), len(G.derived()))


assert len({invariant(G) for G in order16}) == 14
order27 = [abelian(27), abelian(9, 3), abelian(3, 3, 3), H27, metacyclic(9, 3, 4, 0, "C_9 x| C_3")]
p_groups = order8 + order16 + order27 + [abelian(2, 2), abelian(4), abelian(9), abelian(3, 3), D4xC2]


# --- grp.pgroups.pair-dihedral-normaliser-chains -----------------------------------------
Hs = D4.gen([s])
assert Hs == frozenset([e4, s])
assert D4.normaliser(Hs) == D4.gen([s, r2]) == frozenset([e4, r2, s, r2s])
assert D4.m(r, s, D4.inv(r)) == r2s  # r moves s, so r is not in the normaliser
assert D4.normaliser(D4.gen([s, r2])) == D4.set
assert D4.normaliser_chain(Hs) == [Hs, D4.gen([s, r2]), D4.set]
chain8 = D8.normaliser_chain(D8.gen([S]))
assert chain8 == [D8.gen([S]), D8.gen([S, R4]), D8.gen([S, R2]), D8.set]
assert [len(H) for H in chain8] == [2, 4, 8, 16]
for i in range(3):  # each term is normal of index 2 in the next, and is not normal in D_8 (except the last two)
    assert all(D8.conj(g, h) in chain8[i] for g in chain8[i + 1] for h in chain8[i])
assert not D8.is_normal(chain8[1]) and not D8.is_normal(chain8[0]) and D8.is_normal(chain8[2])
assert D8.m(R, S, D8.inv(R)) == D8.m(R2, S)
assert D8.m(R2, S, D8.inv(R2)) == D8.m(R4, S)
# S_3 for contrast: <(1 2)> is its own normaliser
t12 = cyc(3, [0, 1])
assert S3.normaliser(S3.gen([t12])) == S3.gen([t12])
done("grp.pgroups.pair-dihedral-normaliser-chains")


# --- the theorems, on instances ----------------------------------------------------------
count = 0
for G in p_groups:
    p = p_of(len(G))
    for H in G.subgroups():
        if H != G.set:
            N = G.normaliser(H)
            assert H < N and (len(N) // len(H)) % p == 0, G.name
            count += 1
instances("grp.pgroups.normalisers-grow", f"({count} proper subgroups of {len(p_groups)} p-groups)")
for G in p_groups:
    p = p_of(len(G))
    Ms = G.maximal_subgroups()
    assert Ms == {H for H in G.subgroups() if len(G) == p * len(H)}, G.name
    assert all(G.is_normal(M) for M in Ms)
instances("grp.pgroups.maximal-subgroups", f"({len(p_groups)} p-groups: maximal = index p, all normal)")
for G in p_groups:
    p = p_of(len(G))
    for H in G.subgroups():
        if H != G.set:
            # a subgroup of order p|H| inside N_G(H) containing H; and a maximal subgroup above H
            N = G.normaliser(H)
            assert any(H < K <= N and len(K) == p * len(H) for K in G.subgroups())
            assert any(H <= M for M in G.maximal_subgroups())
instances("grp.pgroups.subgroups-subnormal", "(every proper subgroup of the same p-groups)")
instances("grp.pgroups.homomorphism-onto-c-p", "(every proper subgroup lies in a maximal subgroup, of index p)")


# --- grp.pgroups.subgroups-subnormal.proof-descend-through-a-maximal-subgroup: the comparison paragraph --
def upper_central(G):
    zs = [frozenset([G.e])]
    while zs[-1] != G.set:
        Z = zs[-1]
        nxt = frozenset(g for g in G.elements
                        if all(G.m(G.inv(g), G.inv(h), g, h) in Z for h in G.elements))
        assert nxt > Z
        zs.append(nxt)
    return zs


def products_chain(G, H):
    return [G.gen(set(H) | set(Z)) for Z in upper_central(G)]


zD8 = upper_central(D8)
assert zD8 == [frozenset([D8.e]), D8.gen([R4]), D8.gen([R2]), D8.set]
HD = D8.gen([S, R2])
assert products_chain(D8, HD) == [HD, HD, HD, D8.set]  # one strict step, as n - k = 1
assert len(set(products_chain(D8, frozenset([D8.e])))) - 1 == 3  # three strict steps for H = {e}, against n - k = 4
for G in [abelian(4, 2), abelian(2, 2, 2), abelian(9), abelian(3, 3)]:
    assert len(set(products_chain(G, frozenset([G.e])))) - 1 == 1
instances("grp.pgroups.subgroups-subnormal.proof-descend-through-a-maximal-subgroup",
          "(upper central series of D_8 and the chains H Z_i; abelian groups: one step from {e})")


# --- grp.pgroups.eg-normaliser-chain-in-heisenberg ------------------------------------------
x = (1, 0, 0)
Hx = H27.gen([x])
assert Hx == frozenset([(0, 0, 0), (1, 0, 0), (2, 0, 0)])
assert (0, 0, 0) == H27.e and not Hx <= H27.centre() and H27.centre() == frozenset((0, 0, c) for c in range(3))
B = frozenset((a, 0, c) for a in range(3) for c in range(3))
# conjugating x by (a, b, c) gives (1, 0, -b)
for g in H27.elements:
    assert H27.conj(g, x) == (1, 0, (-g[1]) % 3)
assert H27.normaliser(Hx) == B
assert H27.normaliser_chain(Hx) == [Hx, B, H27.set]
done("grp.pgroups.eg-normaliser-chain-in-heisenberg")


# --- grp.pgroups.eg-maximal-subgroups-of-small-groups ---------------------------------------
want = {"C_8": 1, "C_4 x C_2": 3, "C_2 x C_2 x C_2": 7, "D_4": 3, "Q_8": 3}
for G in order8:
    Ms = G.maximal_subgroups()
    assert len(Ms) == want[G.name], G.name
    assert all(len(M) == 4 and G.is_normal(M) for M in Ms)
assert D4.maximal_subgroups() == {D4.gen([r]), D4.gen([s, r2]), D4.gen([rs, r2])}
assert Q8.maximal_subgroups() == {Q8.gen([qi]), Q8.gen([qj]), Q8.gen([qk])}
assert abelian(8).maximal_subgroups() == {frozenset([(0,), (2,), (4,), (6,)])}
done("grp.pgroups.eg-maximal-subgroups-of-small-groups")


# --- grp.pgroups.eg-s3-in-s4 ------------------------------------------------------------------
S3in4 = frozenset(g for g in S4.elements if g[3] == 3)
assert len(S3in4) == 6 and S4.gen(S3in4) == S3in4
assert S3in4 in S4.maximal_subgroups()
assert S4.normaliser(S3in4) == S3in4
assert len(S4) // len(S3in4) == 4
# the subgroups of S_4 strictly containing it: only S_4 (A_4 contains no transposition)
assert [K for K in S4.subgroups() if S3in4 < K] == [S4.set]
assert cyc(4, [0, 1]) not in A4.set
# stabilisers of different points differ
stabs = [frozenset(g for g in S4.elements if g[j] == j) for j in range(4)]
assert len(set(stabs)) == 4
assert all(S4.conj_set(g, stabs[3]) == stabs[g[3]] for g in S4.elements)
done("grp.pgroups.eg-s3-in-s4")


# --- false statements ---------------------------------------------------------------------------
T = S3.gen([t12])
assert S3.normaliser(T) == T and T != S3.set
# the fixed-coset count still holds: T acts on the three left cosets of T and fixes exactly one
cosets = {frozenset(S3.mul(a, h) for h in T) for a in S3.elements}
assert len(cosets) == 3
fixed = [C for C in cosets if all(frozenset(S3.mul(h, c) for c in C) == C for h in T)]
assert fixed == [T]
assert S3.centre() == frozenset([S3.e])
done("grp.pgroups.false-normalisers-grow-in-general")

assert T in S3.maximal_subgroups() and not S3.is_normal(T)
assert S3.m(cyc(3, [0, 2]), t12, S3.inv(cyc(3, [0, 2]))) == cyc(3, [1, 2])
done("grp.pgroups.false-maximal-subgroups-normal-in-general")

c3 = A4.gen([cyc(4, [0, 1, 2])])
assert len(c3) == 3 and c3 in A4.maximal_subgroups() and len(A4) // len(c3) == 4
assert 6 not in {len(K) for K in A4.subgroups()}
# no group of order below 12 has a maximal subgroup of composite index: all 19 groups of those orders
D5, _, _ = dihedral(5)
small = [abelian(1), abelian(2), abelian(3), abelian(4), abelian(2, 2), abelian(5), abelian(6), S3, abelian(7),
         abelian(8), abelian(4, 2), abelian(2, 2, 2), D4, Q8, abelian(9), abelian(3, 3), abelian(10), D5, abelian(11)]
assert len(small) == 19
for G in small:
    for M in G.maximal_subgroups():
        k = len(G) // len(M)
        assert all(k % d for d in range(2, k)), G.name
done("grp.pgroups.false-maximal-subgroups-prime-index", "(A_4, and all 19 groups of order below 12)")

assert len(D4) // len(Hs) == 4 and not D4.is_normal(Hs)
done("grp.pgroups.false-index-p-squared-normal")

K4 = D4.gen([s, r2])
assert all(D4.conj(g, h) in Hs for g in K4 for h in Hs) and D4.is_normal(K4) and not D4.is_normal(Hs)
# no group of order less than 8 is a witness (the nine groups of orders 1 to 7)
for G in [g for g in small if len(g) < 8]:
    for N in G.subgroups():
        if G.is_normal(N):
            for K in G.subgroups():
                if K <= N and all(G.conj(n_, k) in K for n_ in N for k in K):
                    assert G.is_normal(K), G.name
assert len([g for g in small if len(g) < 8]) == 9
done("grp.pgroups.false-normality-transitive")

s0 = (s, (0,))
H0 = D4xC2.gen([s0])
N0 = D4xC2.normaliser(H0)
assert len(H0) == 2 and len(N0) == 8 and N0 == frozenset((g, c) for g in K4 for c in [(0,), (1,)])
assert not D4xC2.is_normal(H0)
done("grp.pgroups.false-normaliser-grows-by-p")

# grp.pgroups.false-normalisers-grow-in-infinite-p-groups: the locally dihedral 2-group D_(2^infinity), the maps
# z -> w z and z -> w conj(z) of the complex plane for w a 2-power root of unity. For w in mu_M, M <= 6, build these
# maps, compose them as maps (evaluated at 1 and i, which determine the map), and check the rules of the lesson:
# s w = w^-1 s, w (w' s) = (w w') s, (w s) w' = (w w'^-1) s, (w s)(w' s) = w w'^-1, all 2^(M+1) maps distinct,
# s^2 = e, s w s^-1 = w^-1, and N(H_k) = H_(k+1) in this model too.


def maps_model(M):
    n = 2 ** M
    roots = [cmath.exp(2j * cmath.pi * a / n) for a in range(n)]

    def ev(x, z):
        a, f = x
        return roots[a] * (z.conjugate() if f else z)

    def name(v1, vi):  # the element whose values at 1 and at i are v1 and vi
        hits = [(a, f) for a in range(n) for f in (0, 1)
                if abs(ev((a, f), 1) - v1) < 1e-9 and abs(ev((a, f), 1j) - vi) < 1e-9]
        assert len(hits) == 1
        return hits[0]

    def mul(x, y):  # x after y, as maps
        return name(ev(x, ev(y, 1)), ev(x, ev(y, 1j)))

    els = [(a, f) for a in range(n) for f in (0, 1)]
    assert len({(round(ev(x, 1).real, 9), round(ev(x, 1).imag, 9), round(ev(x, 1j).real, 9),
                 round(ev(x, 1j).imag, 9)) for x in els}) == 2 * n  # all maps distinct
    return Group(els, mul, f"maps D_(2^{M})"), n


for M in range(1, 7):
    G, n = maps_model(M)
    s_ = (0, 1)
    rot = [(a, 0) for a in range(n)]
    for (a, _) in rot:
        w, wi = (a, 0), (-a % n, 0)
        assert G.m(s_, w) == G.m(wi, s_) and G.conj(s_, w) == wi
        for (b, _) in rot:
            assert G.m(w, (b, 1)) == ((a + b) % n, 1)
            assert G.m((a, 1), (b, 0)) == ((a - b) % n, 1)
            assert G.m((a, 1), (b, 1)) == ((a - b) % n, 0)
    assert G.m(s_, s_) == G.e == (0, 0)

    def Hk_maps(k):
        return frozenset((a, f) for a in range(0, n, 2 ** (M - k)) for f in (0, 1))
    for k in range(M):
        assert len(Hk_maps(k)) == 2 ** (k + 1) and G.normaliser(Hk_maps(k)) == Hk_maps(k + 1)
instances("grp.pgroups.false-normalisers-grow-in-infinite-p-groups",
          "(the maps z -> w z, w conj(z) for w in mu_M, 1 <= M <= 6: a group with the stated composition rules, "
          "2^(M+1) distinct maps, N(H_k) = H_(k+1))")

# Inside the locally dihedral 2-group, the dihedral groups D_(2^M), r standing for a generator of mu_M. Inside each, for k < M, the elements normalising
# H_k = mu_k u mu_k s are exactly H_(k+1); and eta^2 omega s is the conjugate of omega s by a rotation eta.
for M in range(2, 7):
    G, rr, ss = dihedral(2 ** M)
    rot = [G.power(rr, i) for i in range(2 ** M)]
    for eta in rot:
        for om in rot:
            assert G.conj(eta, G.m(om, ss)) == G.m(eta, eta, om, ss)

    def Hk(k):
        mu = G.gen([G.power(rr, 2 ** (M - k))]) if k > 0 else frozenset([G.e])
        return frozenset(mu | {G.m(w, ss) for w in mu})
    assert Hk(0) == G.gen([ss])
    for k in range(M):
        assert len(Hk(k)) == 2 ** (k + 1) and G.normaliser(Hk(k)) == Hk(k + 1)
instances("grp.pgroups.false-normalisers-grow-in-infinite-p-groups",
          "(the finite dihedral groups D_(2^M), 2 <= M <= 6, inside the locally dihedral 2-group: N(H_k) = H_(k+1))")


# --- exercises --------------------------------------------------------------------------------
# Exercise 1: every normaliser in D_4 and in Q_8
nd = {H: D4.normaliser(H) for H in D4.subgroups()}
assert len(nd) == 10
assert {H for H in nd if nd[H] == D4.set} == {frozenset([e4]), D4.gen([r2]), D4.gen([r]), K4, D4.gen([rs, r2]), D4.set}
assert nd[D4.gen([s])] == nd[D4.gen([r2s])] == K4
assert nd[D4.gen([rs])] == nd[D4.gen([r3s])] == D4.gen([rs, r2])
assert len(Q8.subgroups()) == 6 and all(Q8.normaliser(H) == Q8.set for H in Q8.subgroups())
# the conjugation formulas of the solution: r^j (r^i s) r^-j = r^(i+2j) s and (r^j s)(r^i s)(r^j s)^-1 = r^(2j-i) s,
# and the normaliser of <r^i s> is {e, r^2, r^i s, r^(i+2) s}
for i in range(4):
    ris = D4.m(D4.power(r, i), s)
    for j in range(4):
        rj = D4.power(r, j)
        assert D4.conj(rj, ris) == D4.m(D4.power(r, (i + 2 * j) % 4), s)
        assert D4.conj(D4.m(rj, s), ris) == D4.m(D4.power(r, (2 * j - i) % 4), s)
        assert (D4.conj(D4.m(rj, s), ris) == ris) == ((j - i) % 4 in (0, 2))
    assert D4.normaliser(D4.gen([ris])) == frozenset([e4, r2, ris, D4.m(D4.power(r, (i + 2) % 4), s)])
done("x.grp.pgroups.normalisers-grow.01")

# Exercise 2
assert D4.normaliser(D4.gen([s])) == D4.normaliser(D4.gen([r2s])) and D4.gen([s]) != D4.gen([r2s])
assert not D8.is_normal(D8.normaliser(D8.gen([S])))
# (d) on instances: a p-subgroup H of a finite group with p dividing [G : H] is smaller than its normaliser
cnt = 0
for G in [S3, S4, A4, dihedral(6)[0], direct(S3, C2, "S_3 x C_2")]:
    for H in G.subgroups():
        for p in (2, 3):
            if len(H) > 0 and is_p_power(len(H), p) and (len(G) // len(H)) % p == 0:
                N = G.normaliser(H)
                assert H < N and (len(N) // len(H) - len(G) // len(H)) % p == 0
                cnt += 1
done("x.grp.pgroups.normalisers-grow.02", f"(witnesses; part (d) on {cnt} instances)")

# Exercise 3: maximal subgroups of the groups of order 8 (above) and of the Heisenberg group
assert abelian(4, 2).maximal_subgroups() == {abelian(4, 2).gen([(1, 0)]), abelian(4, 2).gen([(1, 1)]),
                                              frozenset([(0, 0), (2, 0), (0, 1), (2, 1)])}
MH = H27.maximal_subgroups()
assert len(MH) == 4 and all(len(M) == 9 and H27.centre() <= M and H27.is_normal(M) for M in MH)
assert MH == {B, frozenset(g for g in H27.elements if g[0] == 0),
              frozenset(g for g in H27.elements if (g[0] - g[1]) % 3 == 0),
              frozenset(g for g in H27.elements if (g[0] + g[1]) % 3 == 0)}
done("x.grp.pgroups.normalisers-grow.03")

# Exercise 5: subgroups of index p are normal, and the image of the coset action has order p (instances)
for G in p_groups:
    p = p_of(len(G))
    for M in G.subgroups():
        if len(G) == p * len(M):
            assert G.is_normal(M)
            reps = {frozenset(G.mul(a, h) for h in M) for a in G.elements}
            kernel = frozenset(g for g in G.elements
                               if all(frozenset(G.mul(g, c) for c in C) == C for C in reps))
            assert kernel == M
instances("x.grp.pgroups.normalisers-grow.05", "(subgroups of index p in the p-groups; the kernel of the coset action is M)")

# Exercise 6: the normaliser chain of <s> in D_16 and of <(s, e)> in D_4 x C_2
ch16 = D16.normaliser_chain(D16.gen([S16]))
assert [len(H) for H in ch16] == [2, 4, 8, 16, 32]
assert ch16 == [D16.gen([S16]), D16.gen([S16, D16.power(R16, 8)]), D16.gen([S16, D16.power(R16, 4)]),
                D16.gen([S16, D16.power(R16, 2)]), D16.set]
chp = D4xC2.normaliser_chain(H0)
assert [len(H) for H in chp] == [2, 8, 16]
done("x.grp.pgroups.normalisers-grow.06")

# Exercise 7: in a p-group whose subgroups of order p are all normal, the elements of order p are central
cnt = 0
for G in p_groups:
    p = p_of(len(G))
    ord_p = [g for g in G.elements if G.order(g) == p]
    if all(G.is_normal(G.gen([g])) for g in ord_p):
        assert all(g in G.centre() for g in ord_p)
        cnt += 1
assert all(Q8.is_normal(H) for H in Q8.subgroups())
sat8 = sorted(G.name for G in order8 if all(G.is_normal(G.gen([g])) for g in G.elements if G.order(g) == 2))
assert sat8 == sorted(["C_8", "C_4 x C_2", "C_2 x C_2 x C_2", "Q_8"]), sat8
done("x.grp.pgroups.normalisers-grow.07", "(part (b))")
assert not all(D4.is_normal(D4.gen([g])) for g in D4.elements if D4.order(g) == 2)
instances("x.grp.pgroups.normalisers-grow.07", f"({cnt} of the p-groups satisfy the hypothesis)")

# Exercise 8: S_3 acting on the four cosets of S_3 in S_4: orbits of sizes 1 and 3
cos = {frozenset(S4.mul(a, h) for h in S3in4) for a in S4.elements}
assert len(cos) == 4
orbits = set()
for C in cos:
    orbits.add(frozenset(frozenset(S4.mul(h, c) for c in C) for h in S3in4))
assert sorted(len(O) for O in orbits) == [1, 3]
# only one coset is fixed (so the conclusion of step (4) is false), and K is its own normaliser (so is that of (6))
assert [C for C in cos if all(frozenset(S4.mul(h, c) for c in C) == C for h in S3in4)] == [S3in4]
assert S4.normaliser(S3in4) == S3in4
done("x.grp.pgroups.normalisers-grow.08")

# Exercise 9: G' is proper and lies in every maximal subgroup
for G in p_groups:
    Dg = G.derived()
    assert Dg != G.set and all(Dg <= M for M in G.maximal_subgroups())
instances("x.grp.pgroups.normalisers-grow.09", f"({len(p_groups)} p-groups)")

# Exercise 10: chains with three strict steps in groups of order 16
steps = {}
for G in order16:
    best = max(len(G.normaliser_chain(H)) - 1 for H in G.subgroups())
    steps[G.name] = best
    assert best <= 3
three = sorted(k for k, v in steps.items() if v == 3)
assert three == ["D_8", "SD_16"], three
y = (0, 1)
assert SD16.order(y) == 2
chs = SD16.normaliser_chain(SD16.gen([y]))
assert [len(H) for H in chs] == [2, 4, 8, 16]
assert chs[1] == frozenset([(0, 0), (4, 0), (0, 1), (4, 1)])
assert chs[2] == SD16.gen([(2, 0), y])
done("x.grp.pgroups.normalisers-grow.10", f"(three strict steps only in {three} among the 14 groups of order 16)")

# Exercise 12: the conjugates of a proper subgroup do not cover G
cnt = 0
for G in [D4, D8, Q8, H27, Q16, SD16, S4, A4]:
    for H in G.subgroups():
        if H != G.set:
            U = set()
            for g in G.elements:
                U |= G.conj_set(g, H)
            assert len(U) <= len(G) - len(G) // len(H) + 1
            if is_p_power(len(G), p_of(len(G))):
                assert any(U <= M for M in G.maximal_subgroups())
            cnt += 1
U = set()
for g in D4.elements:
    U |= D4.conj_set(g, Hs)
assert U == {e4, s, r2s} and 8 - 4 + 1 == 5
done("x.grp.pgroups.normalisers-grow.12", "(the D_4 example)")
instances("x.grp.pgroups.normalisers-grow.12", f"({cnt} proper subgroups)")

# Exercise 13: two distinct maximal subgroups meet in a normal subgroup of index p^2 with quotient C_p x C_p
cnt = 0
for G in order8 + order16 + order27:
    p = p_of(len(G))
    Ms = list(G.maximal_subgroups())
    for i in range(len(Ms)):
        for j in range(i + 1, len(Ms)):
            I = Ms[i] & Ms[j]
            assert G.is_normal(I) and len(G) == p * p * len(I)
            assert all(G.power(g, p) in I for g in G.elements)
            assert all(G.m(G.inv(a), G.inv(b), a, b) in I for a in G.elements for b in G.elements)
            cnt += 1
assert D4.gen([r]) & K4 == D4.gen([r2]) and len(D4) // len(D4.gen([r2])) == 4
done("x.grp.pgroups.normalisers-grow.13", "(the D_4 example)")
instances("x.grp.pgroups.normalisers-grow.13", f"({cnt} pairs of maximal subgroups)")

# Exercise 14: the product of p-subgroups when one normalises the other
a, b = cyc(3, [0, 1]), cyc(3, [0, 2])
ab = S3.m(a, b)
assert ab == cyc(3, [0, 2, 1]) and S3.order(ab) == 3
assert S3.gen([a, b]) == S3.set
# O_2(S_4) is the Klein four-group, the product of the normal 2-subgroups of S_4
norm2 = [H for H in S4.subgroups() if S4.is_normal(H) and is_p_power(len(H), 2)]
O2 = S4.gen(set().union(*norm2))
V = S4.gen([cyc(4, [0, 1], [2, 3]), cyc(4, [0, 2], [1, 3])])
assert O2 == V and len(V) == 4
# a Sylow 2-subgroup times V is a 2-group, of order 8
P = S4.gen([cyc(4, [0, 1, 2, 3]), cyc(4, [0, 2])])
assert V <= P and len(P) == 8
done("x.grp.pgroups.normalisers-grow.14")

# Exercise 15: numbers of conjugates are powers of p; non-normal subgroups of each order number a multiple of p
for G in p_groups:
    p = p_of(len(G))
    by = {}
    for H in G.subgroups():
        k = len({G.conj_set(g, H) for g in G.elements})
        assert is_p_power(k, p) and (k == 1) == G.is_normal(H)
        if not G.is_normal(H):
            by[len(H)] = by.get(len(H), 0) + 1
    assert all(v % p == 0 for v in by.values()), G.name
assert sum(1 for H in D4.subgroups() if not D4.is_normal(H)) == 4
orb = {frozenset(D4.conj_set(g, H) for g in D4.elements) for H in D4.subgroups() if len(H) == 2 and not D4.is_normal(H)}
assert orb == {frozenset([D4.gen([s]), D4.gen([r2s])]), frozenset([D4.gen([rs]), D4.gen([r3s])])}
done("x.grp.pgroups.normalisers-grow.15", "(part (c))")
instances("x.grp.pgroups.normalisers-grow.15", f"({len(p_groups)} p-groups)")

# Exercise 16: the normaliser chain of <s> in D_n
for n in range(3, 41):
    G, rr, ss = dihedral(n)
    ch = G.normaliser_chain(G.gen([ss]))
    a2, m = 0, n
    while m % 2 == 0:
        a2, m = a2 + 1, m // 2
    assert len(ch) - 1 == a2, n
    assert ch[-1] == G.gen([ss, G.power(rr, m)]) and len(ch[-1]) == 2 ** (a2 + 1)
    assert (ch[-1] == G.set) == (m == 1)
    for j, H in enumerate(ch):
        d = n // 2 ** j if j <= a2 else None
        assert H == G.gen([ss, G.power(rr, d % n)])
instances("x.grp.pgroups.normalisers-grow.16", "(D_n for 3 <= n <= 40)")

# Exercise 17: groups whose maximal subgroups are all normal have growing normalisers (instances), C_6
D6 = dihedral(6)[0]
for G in [abelian(6), abelian(12), abelian(2, 6), direct(D4, abelian(3), "D_4 x C_3"),
          direct(Q8, abelian(3), "Q_8 x C_3"), S3, A4, D6, dihedral(5)[0], S4]:
    all_normal = all(G.is_normal(M) for M in G.maximal_subgroups())
    grows = all(H < G.normaliser(H) for H in G.subgroups() if H != G.set)
    assert all_normal == grows, G.name
assert all(abelian(6).is_normal(M) for M in abelian(6).maximal_subgroups())
done("x.grp.pgroups.normalisers-grow.17", "(part (c), C_6)")
instances("x.grp.pgroups.normalisers-grow.17", "(ten groups: the two properties agree)")
