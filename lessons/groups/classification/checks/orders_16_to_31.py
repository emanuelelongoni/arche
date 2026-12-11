"""Checks of the concrete claims in 10-orders-16-to-31-and-counting.md.

Run from the cluster directory: python3 checks/orders_16_to_31.py
Plain Python. A group is a multiplication table on the integers 0..n-1, with 0 the identity.
Permutations and matrices are multiplied as in the lesson (right to left for permutations).
The twist convention is b a b^-1 = a^t. Each block names the unit whose claims it asserts and
prints one line when it passes.

The search. For every n <= 52 the script builds every group of order n that has a normal subgroup
M of prime index p, from its own list of groups of order n/p: for each automorphism phi of M and
each z in M with phi(z) = z and phi^p = conjugation by z it builds the table of the rule
(y x^i)(y' x^j) = y phi^i(y') x^(i+j), with x^p = z (Exercise 3 of the lesson). It keeps one table
from each isomorphism class, checking associativity of each table it keeps. Isomorphism is
decided by invariants and, where they agree, by an explicit search for an isomorphism.
"""
from collections import Counter
from itertools import product
from math import gcd


def done(unit):
    print("ok", unit)


# --------------------------------------------------------------------------- groups as tables

class T:
    """A finite group as a multiplication table on 0..n-1, identity 0."""

    def __init__(self, t):
        self.t = t
        n = self.n = len(t)
        assert all(t[0][i] == i and t[i][0] == i for i in range(n)), "0 must be the identity"
        self.inv = [t[i].index(0) for i in range(n)]
        self.ord = []
        for i in range(n):
            k, x = 1, i
            while x != 0:
                x, k = t[x][i], k + 1
            self.ord.append(k)
        self._sig = None

    def mul(self, *xs):
        out = 0
        for x in xs:
            out = self.t[out][x]
        return out

    def conj(self, g, x):
        return self.t[self.t[g][x]][self.inv[g]]

    def sig(self):
        if self._sig is None:
            n, t = self.n, self.t
            cls = [len({self.conj(g, x) for g in range(n)}) for x in range(n)]
            sq = Counter(t[x][x] for x in range(n))
            self._loc = [(self.ord[x], cls[x], sq[x]) for x in range(n)]
            comm = {self.mul(x, y, self.inv[x], self.inv[y]) for x in range(n) for y in range(n)}
            self._sig = (n, tuple(sorted(self._loc)), len(closure(self, comm)))
        return self._sig


def associative(G):
    t, n = G.t, G.n
    return all(t[t[a][b]][c] == t[a][t[b][c]] for a in range(n) for b in range(n) for c in range(n))


def closure(G, gens):
    S = {0} | set(gens)
    frontier = list(S)
    while frontier:
        new = []
        for a in frontier:
            for b in list(S):
                for c in (G.t[a][b], G.t[b][a]):
                    if c not in S:
                        S.add(c)
                        new.append(c)
        frontier = new
    return S


def gen_set(G):
    gens, S = [], {0}
    while len(S) < G.n:
        x = max((x for x in range(G.n) if x not in S), key=lambda x: G.ord[x])
        gens.append(x)
        S = closure(G, gens)
    return gens


def extend(G, H, gens, imgs):
    """The homomorphism G -> H with gens[i] -> imgs[i], or None if there is none."""
    f = {0: 0}
    stack = [0]
    while stack:
        u = stack.pop()
        fu = f[u]
        for g, h in zip(gens, imgs):
            v, fv = G.t[u][g], H.t[fu][h]
            w = f.get(v)
            if w is None:
                f[v] = fv
                stack.append(v)
            elif w != fv:
                return None
    return f


def isos(G, H, first_only=True):
    """Isomorphisms G -> H, as lists; with first_only, at most one."""
    if G.sig() != H.sig():
        return []
    gens = gen_set(G)
    lg, lh = G._loc, H._loc
    cands = [[y for y in range(H.n) if lh[y] == lg[g]] for g in gens]
    out = []
    for imgs in product(*cands):
        f = extend(G, H, gens, imgs)
        if f is not None and len(set(f.values())) == G.n:
            out.append([f[i] for i in range(G.n)])
            if first_only:
                return out
    return out


def iso(G, H):
    return bool(isos(G, H))


def automorphisms(G):
    return isos(G, G, first_only=False)


def cyclic_extensions(N, p):
    """All tables of the rule of Exercise 3, for index p over N."""
    m = N.n
    inn = {}
    for z in range(m):
        inn.setdefault(tuple(N.conj(z, x) for x in range(m)), []).append(z)
    out = []
    for phi in automorphisms(N):
        powers = [list(range(m))]
        for _ in range(p):
            powers.append([phi[x] for x in powers[-1]])
        for z in inn.get(tuple(powers[p]), []):
            if phi[z] != z:
                continue
            t = [[0] * (m * p) for _ in range(m * p)]
            for i in range(p):
                ph = powers[i]
                for j in range(p):
                    wrap, k = i + j >= p, (i + j) % p
                    for a in range(m):
                        row, ta = t[a + m * i], N.t[a]
                        for b in range(m):
                            c = ta[ph[b]]
                            if wrap:
                                c = N.t[c][z]
                            row[b + m * j] = c + m * k
            out.append(t)
    return out


def primes_dividing(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def census(nmax):
    groups = {1: [T([[0]])]}
    for n in range(2, nmax + 1):
        reps = []
        for p in primes_dividing(n):
            for N in groups[n // p]:
                for t in cyclic_extensions(N, p):
                    G = T(t)
                    if not any(iso(G, R) for R in reps):
                        assert associative(G)
                        reps.append(G)
        groups[n] = reps
    return groups


# --------------------------------------------------------------------------- invariants

def ostats(G):
    return tuple(sorted(Counter(G.ord).items()))


def centre(G):
    return [z for z in range(G.n) if all(G.t[z][x] == G.t[x][z] for x in range(G.n))]


def abelian(G):
    return len(centre(G)) == G.n


def cyclic(G):
    return G.n in G.ord


def exponent(G):
    e = 1
    for k in G.ord:
        e = e * k // gcd(e, k)
    return e


def squares(G):
    return {G.t[x][x] for x in range(G.n)}


def involutions(G):
    return G.ord.count(2)


def subgroups_of_prime_order(G, p):
    return G.ord.count(p) // (p - 1)


def normal_subgroups(G):
    found = {frozenset([0])}
    closures = []
    for x in range(G.n):
        S = frozenset(closure(G, {G.conj(g, x) for g in range(G.n)}))
        closures.append(S)
        found.add(S)
    changed = True
    while changed:
        changed = False
        for A in list(found):
            for B in closures:
                C = frozenset(closure(G, A | B))
                if C not in found:
                    found.add(C)
                    changed = True
    return found


def is_direct_product(G):
    """Is G the direct product of two proper subgroups (other than e)?"""
    Ns = [N for N in normal_subgroups(G) if 1 < len(N) < G.n]
    return any(len(A & B) == 1 and len(A) * len(B) == G.n for A in Ns for B in Ns)


def pairwise_distinct(groups):
    gs = list(groups)
    return all(not iso(gs[i], gs[j]) for i in range(len(gs)) for j in range(i + 1, len(gs)))


def match(models, reps):
    """Each search class is isomorphic to exactly one model, and each model to exactly one class."""
    for R in reps:
        assert sum(iso(M, R) for M in models) == 1
    for M in models:
        assert sum(iso(M, R) for R in reps) == 1
    return True


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def partitions(k, largest=None):
    if largest is None:
        largest = k
    if k == 0:
        return 1
    return sum(partitions(k - i, i) for i in range(1, min(k, largest) + 1))


# --------------------------------------------------------------------------- building models

def from_elements(elements, mul, e):
    els = [e] + [x for x in elements if x != e]
    idx = {g: i for i, g in enumerate(els)}
    return T([[idx[mul(g, h)] for h in els] for g in els]), els


def generated(gens, mul, e):
    S, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return from_elements(sorted(S), mul, e)


def C(n):
    return T([[(i + j) % n for j in range(n)] for i in range(n)])


def dprod(*Gs):
    G = Gs[0]
    for H in Gs[1:]:
        m = H.n
        G = T([[G.t[a // m][b // m] * m + H.t[a % m][b % m] for b in range(G.n * m)] for a in range(G.n * m)])
    return G


def meta_l(m, k, t, s=0):
    """<a, b | a^m = e, b^k = a^s, b a b^-1 = a^t>, elements (i, j) = a^i b^j, with labels."""
    assert pow(t, k, m) == 1 % m and (s * t - s) % m == 0
    def mul(x, y):
        (i, j), (u, v) = x, y
        ex = i + pow(t, j, m) * u + (s if j + v >= k else 0)
        return (ex % m, (j + v) % k)
    return from_elements([(i, j) for i in range(m) for j in range(k)], mul, (0, 0))


def meta(m, k, t, s=0):
    return meta_l(m, k, t, s)[0]


def semidirect(N, H, act):
    """N x| H; act(h) is the automorphism of N (a list) by which h acts."""
    A = [act(h) for h in range(H.n)]
    def mul(x, y):
        (n1, h1), (n2, h2) = x, y
        return (N.t[n1][A[h1][n2]], H.t[h1][h2])
    return from_elements([(a, b) for a in range(N.n) for b in range(H.n)], mul, (0, 0))[0]


def perm_mul(s, t):  # (s t)(i) = s(t(i))
    return tuple(s[i] for i in t)


def cyc(cycles, n):
    s = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            s[a] = b
    return tuple(s)


def matmul(p):
    def mul(A, B):
        d = int(round(len(A) ** 0.5))
        return tuple(sum(A[i * d + k] * B[k * d + j] for k in range(d)) % p for i in range(d) for j in range(d))
    return mul


def ident(d):
    return tuple(1 if i == j else 0 for i in range(d) for j in range(d))


def D(n):
    return meta(n, 2, n - 1)


def Dic(n):
    return meta(2 * n, 2, 2 * n - 1, n)


def heis_l(p):
    def mul(x, y):
        (a, b, c), (d, e, f) = x, y
        return ((a + d) % p, (b + e) % p, (c + f + a * e) % p)
    return from_elements([(a, b, c) for a in range(p) for b in range(p) for c in range(p)], mul, (0, 0, 0))


S3 = D(3)
D4L, D4els = meta_l(4, 2, 3)          # r^i s^j as (i, j)
D4 = D4L
Q8 = Dic(2)
A4 = generated([cyc([[0, 1, 2]], 4), cyc([[0, 1], [2, 3]], 4)], perm_mul, tuple(range(4)))[0]
S4 = generated([cyc([[0, 1, 2, 3]], 4), cyc([[0, 1]], 4)], perm_mul, tuple(range(4)))[0]
SL23, SL23els = generated([(1, 1, 0, 1), (1, 0, 1, 1)], matmul(3), ident(2))
H3, H3els = heis_l(3)
C9C3, C9C3els = meta_l(9, 3, 4)

# (C4 x C2) x| C2: N = <a> x <c>, element a^i c^j has index 2i + j; d: a -> ac, c -> c
N8 = dprod(C(4), C(2))
assert all(N8.mul(2 * i + j, 2 * k + l) == 2 * ((i + k) % 4) + (j + l) % 2
           for i in range(4) for j in range(2) for k in range(4) for l in range(2))
act_d = [2 * i + (i + j) % 2 for i in range(4) for j in range(2)]   # a^i c^j -> (ac)^i c^j
G16_3 = semidirect(N8, C(2), lambda h: act_d if h else list(range(8)))


def gmul(x, y):  # Gaussian integers as pairs
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def cmat(A, B):
    return tuple(gadd(gmul(A[2 * i], B[j]), gmul(A[2 * i + 1], B[2 + j])) for i in range(2) for j in range(2))


ONE, ZERO, MONE, I_ = (1, 0), (0, 0), (-1, 0), (0, 1)
X, Zm, iI = (ZERO, ONE, ONE, ZERO), (ONE, ZERO, ZERO, MONE), (I_, ZERO, ZERO, I_)
EYE, MEYE = (ONE, ZERO, ZERO, ONE), (MONE, ZERO, ZERO, MONE)
Pauli, Pauli_els = generated([X, Zm, iI], cmat, EYE)

models16 = {
    "C16": C(16), "C8xC2": dprod(C(8), C(2)), "C4xC4": dprod(C(4), C(4)),
    "C4xC2xC2": dprod(C(4), C(2), C(2)), "C2^4": dprod(C(2), C(2), C(2), C(2)),
    "C2xD4": dprod(C(2), D4), "C2xQ8": dprod(C(2), Q8),
    "D8": D(8), "Q16": Dic(4), "SD16": meta(8, 2, 3), "M16": meta(8, 2, 5),
    "C4:C4": meta(4, 4, 3), "(C4xC2):C2": G16_3, "C4oD4": Pauli,
}
family16 = {1: ["C16", "C8xC2", "C4xC4", "C4xC2xC2", "C2^4"], 2: ["C2xD4", "C2xQ8"],
            3: ["D8", "Q16", "SD16", "M16"], 4: ["C4:C4", "(C4xC2):C2", "C4oD4"]}

inv3 = [0, 2, 1]
C3D4 = semidirect(C(3), D4L, lambda h: inv3 if D4els[h][0] % 2 else [0, 1, 2])      # r inverts, s fixes
C3D4cyc = semidirect(C(3), D4L, lambda h: inv3 if D4els[h][1] else [0, 1, 2])      # r fixes, s inverts
models24 = {
    "C24": C(24), "C12xC2": dprod(C(12), C(2)), "C6xC2xC2": dprod(C(6), C(2), C(2)),
    "C2xA4": dprod(C(2), A4), "C2xD6": dprod(C(2), D(6)), "C2xDic3": dprod(C(2), Dic(3)),
    "C3xD4": dprod(C(3), D4), "C3xQ8": dprod(C(3), Q8), "C4xS3": dprod(C(4), S3),
    "S4": S4, "SL2F3": SL23, "D12": D(12), "Dic6": Dic(6), "C3:C8": meta(3, 8, 2), "C3:D4": C3D4,
}
family24 = {1: ["C24", "C12xC2", "C6xC2xC2"],
            2: ["C2xA4", "C2xD6", "C2xDic3", "C3xD4", "C3xQ8", "C4xS3"],
            3: ["S4", "SL2F3", "D12", "Dic6", "C3:C8", "C3:D4"]}

models27 = {"C27": C(27), "C9xC3": dprod(C(9), C(3)), "C3^3": dprod(C(3), C(3), C(3)),
            "H3": H3, "C9:C3": C9C3}

V9 = dprod(C(3), C(3))
dih9 = semidirect(V9, C(2), lambda h: [V9.inv[x] for x in range(9)] if h else list(range(9)))
named = {
    17: [C(17)], 19: [C(19)], 23: [C(23)], 29: [C(29)], 31: [C(31)],
    18: [C(18), dprod(C(6), C(3)), D(9), dprod(S3, C(3)), dih9],
    20: [C(20), dprod(C(10), C(2)), D(10), Dic(5), meta(5, 4, 2)],
    21: [C(21), meta(7, 3, 2)],
    22: [C(22), D(11)],
    25: [C(25), dprod(C(5), C(5))],
    26: [C(26), D(13)],
    27: list(models27.values()),
    28: [C(28), dprod(C(14), C(2)), D(14), Dic(7)],
    30: [C(30), D(15), dprod(C(5), S3), dprod(C(3), D(5))],
    16: list(models16.values()),
    24: list(models24.values()),
}

# --------------------------------------------------------------------------- the search

GNU = {1: 1, 2: 1, 3: 1, 4: 2, 5: 1, 6: 2, 7: 1, 8: 5, 9: 2, 10: 2, 11: 1, 12: 5, 13: 1, 14: 2, 15: 1,
       16: 14, 17: 1, 18: 5, 19: 1, 20: 5, 21: 2, 22: 2, 23: 1, 24: 15, 25: 2, 26: 2, 27: 5, 28: 4,
       29: 1, 30: 4, 31: 1, 32: 51, 33: 1, 34: 2, 35: 1, 36: 14, 37: 1, 38: 2, 39: 2, 40: 14, 41: 1,
       42: 6, 43: 1, 44: 4, 45: 2, 46: 2, 47: 1, 48: 52, 49: 2, 50: 5, 51: 1, 52: 5}
groups = census(52)
gnu = {n: len(groups[n]) for n in groups}
assert gnu == GNU
assert [gnu[n] for n in range(16, 32)] == [14, 1, 5, 1, 5, 2, 2, 1, 15, 2, 2, 5, 4, 1, 4, 1]
assert sum(gnu[n] for n in range(16, 32)) == 65
assert sum(gnu[n] for n in range(1, 16)) == 28 and sum(gnu[n] for n in range(1, 32)) == 93
done("search: gnu(n) for every n <= 52")

# --------------------------------------------------------------------------- the pair
unit = "grp.classification.pair-order-15-and-order-16"
assert [d for d in (1, 3) if d % 5 == 1] == [1] and [d for d in (1, 5) if d % 3 == 1] == [1]
assert [pow(t, 3, 5) for t in (1, 2, 3, 4)] == [1, 3, 2, 4]
assert [t for t in range(1, 5) if pow(t, 3, 5) == 1] == [1]
assert phi(5) == 4 and phi(8) == 4 and phi(9) == 6 and 4 % 3 != 0 and 2 % 5 != 0
assert partitions(4) == 5 and partitions(5) == 7
ab16 = [models16[k] for k in family16[1]]
assert all(abelian(G) and G.n == 16 for G in ab16) and pairwise_distinct(ab16)
assert involutions(models16["D8"]) == 9 and involutions(models16["Q16"]) == 1
assert not abelian(models16["D8"]) and not abelian(models16["Q16"])
assert pairwise_distinct(ab16 + [models16["D8"], models16["Q16"]])
assert gcd(15, phi(15)) == 1 and phi(15) == 8 and gcd(16, phi(16)) == 8 and gcd(18, phi(18)) == 6
assert gnu[16] == 14 and gnu[17] == 1 and gnu[18] == 5 and gnu[32] == 51
assert sum(abelian(G) for G in groups[32]) == 7
done(unit)

# --------------------------------------------------------------------------- the table and the families
unit = "grp.classification.eg-table-16-to-31"
for n in range(16, 32):
    ms = named[n]
    assert all(G.n == n and associative(G) for G in ms)
    assert len(ms) == gnu[n] and pairwise_distinct(ms) and match(ms, groups[n])
assert meta_l(7, 3, 2)[0].n == 21 and pow(2, 3, 7) == 1
done(unit)

unit = "grp.classification.eg-order-16-families"
M = models16
assert all(G.n == 16 for G in M.values())
assert all(not abelian(M[k]) for f in (2, 3, 4) for k in family16[f])
assert sorted(k for k in M if 8 in M[k].ord) == sorted(["C16", "C8xC2", "D8", "Q16", "SD16", "M16"])
assert all(not is_direct_product(M[k]) for f in (3, 4) for k in family16[f])
assert all(is_direct_product(M[k]) for k in ["C2xD4", "C2xQ8", "C8xC2", "C4xC4", "C4xC2xC2", "C2^4"])
# the octagon: D8 is generated by the rotation (0 1 ... 7) and a reflection i -> -i
oct_ = generated([cyc([list(range(8))], 8), tuple((-i) % 8 for i in range(8))], perm_mul, tuple(range(8)))[0]
assert iso(oct_, M["D8"])
# the automorphism of C4 x C2 has order 2 and is an automorphism
assert [act_d[act_d[x]] for x in range(8)] == list(range(8)) and act_d != list(range(8))
assert all(act_d[N8.mul(x, y)] == N8.mul(act_d[x], act_d[y]) for x in range(8) for y in range(8))
# C4 o D4 as matrices
XZ = generated([X, Zm], cmat, EYE)
assert XZ[0].n == 8 and iso(XZ[0], D4) and cmat(X, X) == EYE and cmat(Zm, Zm) == EYE
xz = cmat(X, Zm)
assert cmat(xz, xz) == MEYE and cmat(cmat(xz, xz), cmat(xz, xz)) == EYE       # XZ has order 4
four = generated([iI], cmat, EYE)[1]
assert len(four) == 4 and all(cmat(iI, g) == cmat(g, iI) for g in Pauli_els)
assert set(four) & set(XZ[1]) == {EYE, MEYE} and Pauli.n == 16
assert pairwise_distinct(M.values()) and match(list(M.values()), groups[16])
done(unit)

unit = "grp.classification.eg-order-24-families"
M = models24
assert all(G.n == 24 for G in M.values())
assert [abelian(M[k]) for f in (1, 2, 3) for k in family24[f]] == [True] * 3 + [False] * 12
assert all(not is_direct_product(M[k]) for k in family24[3])
assert all(is_direct_product(M[k]) for k in family24[2] + ["C12xC2", "C6xC2xC2"])
assert iso(M["C6xC2xC2"], dprod(C(3), C(2), C(2), C(2)))
assert iso(M["C2xD6"], dprod(C(2), C(2), S3)) and iso(D(6), dprod(S3, C(2)))
assert iso(C3D4cyc, D(12)) and not iso(C3D4, D(12))
kernel = [h for h in range(8) if D4els[h][0] % 2 == 0]
assert sorted(D4els[h] for h in kernel) == [(0, 0), (0, 1), (2, 0), (2, 1)]        # e, s, r^2, r^2 s
assert all(D4.ord[h] <= 2 for h in kernel)                                          # a Klein four-group
assert len({ostats(G) for G in M.values()}) == 15
assert pairwise_distinct(M.values()) and match(list(M.values()), groups[24])
done(unit)

unit = "grp.classification.eg-order-27-invariants"
table27 = {"C27": (True, 27, 27, 2, 1), "C9xC3": (True, 9, 27, 8, 4), "C3^3": (True, 3, 27, 26, 13),
           "H3": (False, 3, 3, 26, 13), "C9:C3": (False, 9, 3, 8, 4)}
for k, G in models27.items():
    assert (abelian(G), exponent(G), len(centre(G)), G.ord.count(3), subgroups_of_prime_order(G, 3)) == table27[k]
assert ostats(H3) == ostats(models27["C3^3"]) and ostats(C9C3) == ostats(models27["C9xC3"])
assert C9C3.ord.count(9) == 18 == models27["C9xC3"].ord.count(9)
done(unit)

# --------------------------------------------------------------------------- false statements
unit = "grp.classification.false-p-cubed-same-shape"
hidx = {e: i for i, e in enumerate(H3els)}
Nh = {hidx[(0, b, c)] for b in range(3) for c in range(3)}
Kh = {hidx[(a, 0, 0)] for a in range(3)}
assert closure(H3, Nh) == Nh and closure(H3, Kh) == Kh and len(Nh) == 9 and len(Kh) == 3
assert all(H3.conj(g, x) in Nh for g in range(27) for x in Nh) and Nh & Kh == {0}
assert len({H3.t[x][y] for x in Nh for y in Kh}) == 27
cidx = {e: i for i, e in enumerate(C9C3els)}
A9 = {cidx[(i, 0)] for i in range(9)}
B3 = {cidx[(0, j)] for j in range(3)}
assert all(C9C3.conj(g, x) in A9 for g in range(27) for x in A9) and A9 & B3 == {0}
assert closure(C9C3, B3) == B3 and len({C9C3.t[x][y] for x in A9 for y in B3}) == 27
assert C9C3.conj(cidx[(0, 1)], cidx[(1, 0)]) == cidx[(4, 0)]
assert subgroups_of_prime_order(H3, 3) == 13 and subgroups_of_prime_order(C9C3, 3) == 4
assert subgroups_of_prime_order(Q8, 2) == 1
inv_q8 = [x for x in range(8) if Q8.ord[x] == 2]
subs4 = {frozenset(closure(Q8, [x])) for x in range(8) if Q8.ord[x] == 4}
assert len(subs4) == 3 and all(inv_q8[0] in S for S in subs4)          # no complement to a subgroup of order 4
assert sum(1 for x in range(8) if Q8.ord[x] == 4 and Q8.t[x][x] == inv_q8[0]) == 6
assert not abelian(H3) and not abelian(C9C3)
done(unit)

# instances only, for units marked none
assert [n for n in range(2, 53) if gnu[n] == 1 and primes_dividing(n) != [n]] == [15, 33, 35, 51]
assert [n for n in range(2, 15) if gnu[n] == 1] == [2, 3, 5, 7, 11, 13]
assert exponent(H3) == 3 and all(abelian(G) for n in (1, 3, 9) for G in groups[n])
assert all(abelian(G) for n in (4, 9, 45) for G in groups[n])
assert not cyclic(dprod(C(2), C(2))) and not cyclic(dprod(C(3), C(3))) and not cyclic(dprod(C(15), C(3)))
print("ok instances: false-one-group-iff-prime, false-exponent-three-abelian, false-all-abelian-means-cyclic")


def cond3(n):
    ps = primes_dividing(n)
    return all(n % (p * p) for p in ps) and not any((q - 1) % p == 0 for p in ps for q in ps if p != q)


for n in range(1, 53):
    assert (gnu[n] == 1) == (gcd(n, phi(n)) == 1) == cond3(n)
for n in range(1, 53):
    for m in range(1, 52 // n + 1):
        assert gnu[n] <= gnu[n * m]
for n in (27,):
    for G in groups[n]:
        if not abelian(G):
            Z = set(centre(G))
            assert len(Z) == 3
            assert all(G.mul(G.inv[y], G.inv[x], y, x) in Z for x in range(27) for y in range(27))
            cube = [G.mul(x, x, x) for x in range(27)]
            assert all(c in Z for c in cube)
            assert all(cube[G.t[x][y]] == G.t[cube[x]][cube[y]] for x in range(27) for y in range(27))
            assert cube.count(0) in (27, 9)
assert sum(sum(pow(4, l, 9) for l in (1, 2, 3)) for _ in [0]) % 9 == 3 and 49 % 9 == 4
assert [t for t in range(9) if pow(t, 3, 9) == 1] == [1, 4, 7]
assert (3 + 9) % 4 == 0 and all(sum(pow(1 + p, l, p * p) for l in range(1, p + 1)) % (p * p) == p for p in (3, 5, 7, 11))
print("ok instances: cyclic-orders, gnu-doubling, order-27 and its proofs, for n <= 52")

unit = "grp.classification.eg-why-powers-of-two"
assert sum(gnu[n] for n in range(1, 51)) == 257
assert gnu[16] + gnu[32] + gnu[48] == 117 and [n for n in range(1, 51) if n % 16 == 0] == [16, 32, 48]
assert sum(gnu[n] for n in range(8, 51, 8)) == 151 and 151 * 2 > 257 and 117 * 2 < 257
primes50 = [n for n in range(2, 51) if primes_dividing(n) == [n]]
assert len(primes50) == 15 and all(gnu[p] == 1 for p in primes50)
print("ok instances:", unit, "(its sums)")

# --------------------------------------------------------------------------- exercises
X_ = "x.grp.classification.orders-16-to-31-and-counting."

unit = X_ + "01"
assert [partitions(k) for k in range(1, 6)] == [1, 2, 3, 5, 7]
want = {36: 4, 40: 3, 45: 2, 48: 5, 50: 2}
assert {n: sum(abelian(G) for G in groups[n]) for n in want} == want
assert {36: partitions(2) ** 2, 40: partitions(3), 45: partitions(2), 48: partitions(4), 50: partitions(2)} == want
ab36 = [dprod(C(4), C(9)), dprod(C(2), C(2), C(9)), dprod(C(4), C(3), C(3)), dprod(C(2), C(2), C(3), C(3))]
assert match(ab36, [G for G in groups[36] if abelian(G)])
done(unit)

unit = X_ + "02"
C2A4 = models24["C2xA4"]
assert (involutions(S4), involutions(SL23), involutions(C2A4)) == (9, 1, 7)
assert (len(centre(S4)), len(centre(SL23)), len(centre(C2A4))) == (1, 2, 2)
assert SL23els[SL23.ord.index(2)] == (2, 0, 0, 2)                                    # -I
assert S4.ord.count(4) == 6 and SL23.ord.count(4) == 6 and C2A4.ord.count(4) == 0
assert sorted(Counter(A4.ord).items()) == [(1, 1), (2, 3), (3, 8)]
done(unit)

# Exercise 3 is an argument; the rule it proves is the one the search uses, and every table kept is associative.
unit = X_ + "04"
assert phi(561) == 320 == 2 ** 6 * 5 and gcd(561, 320) == 1 and 561 == 3 * 11 * 17
assert phi(2015) == 1440 and gcd(2015, 1440) == 5 and 2015 == 5 * 13 * 31 and 30 % 5 == 0
assert pow(2, 5, 31) == 1 and 2 % 31 != 1
G155 = meta(31, 5, 2)
assert G155.n == 155 and not abelian(G155)
print("ok instances:", unit)

unit = X_ + "05"
C2Q8, C4C4 = models16["C2xQ8"], models16["C4:C4"]
assert ostats(C2Q8) == ostats(C4C4) == ((1, 1), (2, 3), (4, 12))
assert len(centre(C2Q8)) == len(centre(C4C4)) == 4
assert len(squares(C2Q8)) == 2 and len(squares(C4C4)) == 3
_, C4C4els = meta_l(4, 4, 3)
assert {C4C4els[x] for x in squares(C4C4)} == {(0, 0), (2, 0), (0, 2)}
assert {C4C4els[x] for x in range(16) if C4C4.ord[x] == 2} == {(2, 0), (0, 2), (2, 2)}
assert {C4C4els[x] for x in centre(C4C4)} == {(0, 0), (2, 0), (0, 2), (2, 2)}
assert not iso(C2Q8, C4C4)
G3, Pl = models16["(C4xC2):C2"], models16["C4oD4"]
assert ostats(G3) == ostats(Pl) == ((1, 1), (2, 7), (4, 8)) and len(centre(G3)) == len(centre(Pl)) == 4
assert max(G3.ord[z] for z in centre(G3)) == 2 and max(Pl.ord[z] for z in centre(Pl)) == 4
assert not iso(G3, Pl)
done(unit)

unit = X_ + "06"
lst = [n for n in range(1, 51) if gcd(n, phi(n)) == 1]
assert lst == [1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47] and len(lst) == 19
assert [n for n in range(1, 51) if gnu[n] == 1] == lst
assert all(phi(n) % 2 == 0 for n in range(3, 51))
sqf = [n for n in range(2, 51) if all(n % (p * p) for p in primes_dividing(n)) and len(primes_dividing(n)) > 1]
assert sqf == [6, 10, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39, 42, 46]
assert [n for n in sqf if cond3(n)] == [15, 33, 35]
done(unit)

unit = X_ + "08"
def det3(A):
    a, b, c, d, e, f, g, h, i = A
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3
assert sum(1 for A in product(range(3), repeat=9) if det3(A) != 0) == 11232 == 26 * 24 * 18 == 2 ** 5 * 3 ** 3 * 13
U, Uels = generated([(1, 1, 0, 0, 1, 0, 0, 0, 1), (1, 0, 0, 0, 1, 1, 0, 0, 1)], matmul(3), ident(3))
assert U.n == 27 and not abelian(U) and exponent(U) == 3 and iso(U, H3)
assert all(e[3] == e[6] == e[7] == 0 and e[0] == e[4] == e[8] == 1 for e in Uels)
E12, E23, E13 = (0, 1, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0, 0)
assert matmul(3)(E12, E23) == E13 and matmul(3)(E23, E12) == (0,) * 9
# U is H3 in coordinates: (a, b, c) -> rows (1, a, c), (0, 1, b), (0, 0, 1)
emb = lambda x: (1, x[0], x[2], 0, 1, x[1], 0, 0, 1)
hm = lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3)
assert all(matmul(3)(emb(x), emb(y)) == emb(hm(x, y)) for x in H3els for y in H3els)
done(unit)

unit = X_ + "09"
assert [gnu[2 * p] for p in (3, 5, 7, 11, 13)] == [2] * 5 and gnu[15] == 1 and gnu[30] == 4
assert [n for n in range(3, 15, 2) if gnu[n] == 1] == [3, 5, 7, 11, 13]
assert [t for t in range(15) if t * t % 15 == 1] == [1, 4, 11, 14]
assert all(gnu[2 * n] == 2 ** len(primes_dividing(n)) for n in range(3, 27, 2) if gnu[n] == 1)
done(unit)

unit = X_ + "10"
assert [d for d in (1, 3, 5, 15) if d % 17 == 1] == [1] and 255 == 3 * 5 * 17
assert 85 % 3 == 1 and [d for d in (1, 5, 17, 85) if d % 3 == 1] == [1, 85] and gcd(255, 16) == 1
print("ok instances:", unit)

unit = X_ + "11"
for n in range(3, 26, 2):
    assert gnu[2 * n] >= gnu[n] + 1 and len(centre(D(n))) == 1
    assert all(not iso(D(n), dprod(G, C(2))) for G in groups[n])
assert gnu[2] == gnu[1] == 1
print("ok instances:", unit)

unit = X_ + "12"
assert [t for t in range(16) if t * t % 16 == 1] == [1, 7, 9, 15]
for t in (1, 7, 9, 15):
    for s in range(16):
        if s * (t - 1) % 16:
            continue
        has_inv = any((s + (t + 1) * i) % 16 == 0 for i in range(16))
        if t == 1:
            assert has_inv == (s % 2 == 0)
        elif t == 15:
            assert s in (0, 8) and has_inv == (s == 0)
        elif t == 7:
            assert s in (0, 8) and has_inv
        else:
            assert s % 2 == 0 and has_inv
m32 = {"C32": C(32), "C16xC2": dprod(C(16), C(2)), "D16": meta(16, 2, 15), "SD32": meta(16, 2, 7),
       "M32": meta(16, 2, 9), "Q32": meta(16, 2, 15, 8)}
assert [involutions(m32[k]) for k in ("D16", "SD32", "M32", "Q32")] == [17, 9, 3, 1]
assert iso(m32["Q32"], Dic(8)) and pairwise_distinct(m32.values())
with16 = [G for G in groups[32] if 16 in G.ord]
assert len(with16) == 6 and match(list(m32.values()), with16)
print("ok instances:", unit)

unit = X_ + "13"
for n in range(2, 41):
    if gcd(n, phi(n)) == 1:
        continue
    ps = primes_dividing(n)
    sq = [p for p in ps if n % (p * p) == 0]
    if sq:
        p = sq[0]
        G = dprod(C(p), C(n // p))
        assert G.n == n and not cyclic(G) and max(G.ord) <= n // p
    for r in ps:
        for p in ps:
            if r != p and (p - 1) % r == 0:
                u = next(x for x in range(2, p) if pow(x, r, p) == 1)
                G = dprod(meta(p, r, u), C(n // (p * r)))
                assert G.n == n and not abelian(G) and not cyclic(G)
print("ok instances:", unit)

unit = X_ + "14"
assert {n: gnu[n] for n in (33, 34, 35, 38, 39, 44, 46, 50, 51, 52)} == \
    {33: 1, 34: 2, 35: 1, 38: 2, 39: 2, 44: 4, 46: 2, 50: 5, 51: 1, 52: 5}
assert 10 % 3 and 6 % 5 and 4 % 7 and 12 % 3 == 0 and 11 % 4 == 3 and 16 % 3 and 13 % 4 == 1
def det2(A):
    return (A[0] * A[3] - A[1] * A[2]) % 5
GL25 = [A for A in product(range(5), repeat=4) if det2(A)]
mul5 = matmul(5)
invo = [A for A in GL25 if mul5(A, A) == ident(2)]
inv_of = {A: next(B for B in GL25 if mul5(A, B) == ident(2)) for A in GL25}
classes = {frozenset(mul5(mul5(g, A), inv_of[g]) for g in GL25) for A in invo}
assert len(GL25) == 480 and len(classes) == 3
assert {(1, 0, 0, 1), (4, 0, 0, 4), (1, 0, 0, 4)} <= {A for A in invo} and len({A for c in classes for A in c} & {(1, 0, 0, 1), (4, 0, 0, 4), (1, 0, 0, 4)}) == 3
assert all(len([c for c in classes if A in c]) == 1 for A in [(1, 0, 0, 1), (4, 0, 0, 4), (1, 0, 0, 4)])
assert [x for x in range(25) if gcd(x, 25) == 1 and x * x % 25 == 1] == [1, 24]
V25 = dprod(C(5), C(5))
m50 = [C(50), D(25), dprod(C(5), C(5), C(2)),
       semidirect(V25, C(2), lambda h: [V25.inv[x] for x in range(25)] if h else list(range(25))),
       dprod(C(5), D(5))]
assert pairwise_distinct(m50) and match(m50, groups[50])
done(unit)

unit = X_ + "15"


def G_beta(r, s, beta, p=2):
    def B(v, w):
        out = [0] * s
        for i in range(r):
            for j in range(r):
                if v[i] and w[j]:
                    out = [(o + v[i] * w[j] * bb) % p for o, bb in zip(out, beta[i][j])]
        return tuple(out)
    els = [(v, w) for v in product(range(p), repeat=r) for w in product(range(p), repeat=s)]
    def mul(x, y):
        return (tuple((a + b) % p for a, b in zip(x[0], y[0])),
                tuple((a + b + c) % p for a, b, c in zip(x[1], y[1], B(x[0], y[0]))))
    return from_elements(els, mul, (tuple([0] * r), tuple([0] * s)))


found = {8: set(), 16: set()}
for k in (3, 4):
    for r in range(k + 1):
        s = k - r
        for entries in product(product(range(2), repeat=s), repeat=r * r):
            beta = [entries[i * r:(i + 1) * r] for i in range(r)]
            G, els = G_beta(r, s, beta)
            assert G.n == 2 ** k and associative(G) and exponent(G) in (1, 2, 4)
            Wc = [i for i, e in enumerate(els) if not any(e[0])]
            assert set(Wc) <= set(centre(G))
            found[2 ** k].add(next(i for i, R in enumerate(groups[2 ** k]) if iso(G, R)))
assert len(found[8]) == 4 and [i for i in range(5) if i not in found[8]] == [i for i in range(5) if 8 in groups[8][i].ord]
assert len(found[16]) == 8 and found[16] == {i for i in range(14) if exponent(groups[16][i]) <= 4}
assert sum(8 in G.ord for G in groups[16]) == 6
named8 = {"C4xC2": dprod(C(4), C(2)), "D4": D4, "Q8": Q8, "C2^3": dprod(C(2), C(2), C(2))}
for name, beta in [("C4xC2", [[(1,), (0,)], [(0,), (0,)]]), ("D4", [[(0,), (1,)], [(0,), (0,)]]),
                   ("Q8", [[(1,), (1,)], [(0,), (1,)]]), ("C2^3", [[(0,), (0,)], [(0,), (0,)]])]:
    assert iso(G_beta(2, 1, beta)[0], named8[name])
assert iso(G_beta(2, 1, [[(0,), (1,)], [(0,), (0,)]], p=3)[0], H3)
for entries in product(product(range(3), repeat=1), repeat=4):
    G3b = G_beta(2, 1, [entries[0:2], entries[2:4]], p=3)[0]
    assert exponent(G3b) in (1, 3)
assert [gnu[2 ** k] for k in range(1, 6)] == [1, 2, 5, 14, 51] and [partitions(k) for k in range(1, 6)] == [1, 2, 3, 5, 7]
for k in range(3, 31):
    best = max(range(k + 1), key=lambda r: r * r * (k - r))
    assert abs(best - 2 * k / 3) <= 1
print("ok instances:", unit)

print("all checks passed")
