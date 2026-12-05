"""Checks of the concrete claims in 08-counting-subgroups.md.

Run from the cluster directory: python3 checks/counting_subgroups.py
Plain Python; no third-party package is needed. Groups are built as sets of hashable
elements with an explicit multiplication. Permutations are tuples of images of 0..n-1,
and they compose right to left as in the lesson: (s t)(i) = s(t(i)). Points are numbered
from 0 here and from 1 in the lesson. Lines starting "ok" name a unit whose concrete
claims were asserted; lines starting "instances" name a general statement checked on
the groups listed only.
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




# --- subgroups of a p-group, level by level --------------------------------------------

def p_subgroups(G, p):
    """All subgroups of the p-group G, as a list of sets: levels[i] = subgroups of order p^i.
    A subgroup K of order p^(i+1) has a subgroup H of order p^i normal in it (index p), and
    K = H<g> for any g in K outside H; such g normalises H and has g^p in H."""
    levels = [{frozenset([G.e])}]
    while len(next(iter(levels[-1]))) < len(G):
        target = len(next(iter(levels[-1]))) * p
        nxt = set()
        for H in levels[-1]:
            for g in G.elements:
                if g in H or G.power(g, p) not in H:
                    continue
                if any(G.conj(g, h) not in H for h in H):
                    continue
                K = frozenset(G.m(h, G.power(g, i)) for h in H for i in range(p))
                assert len(K) == target
                nxt.add(K)
        levels.append(nxt)
    # every subgroup is found: compare with the closure method on the small groups
    return levels


def counts(levels):
    return [len(level) for level in levels]


def normal_counts(G, levels):
    return [sum(1 for H in level if G.is_normal(H)) for level in levels]


def is_abelian_set(G, H):
    return all(G.mul(x, y) == G.mul(y, x) for x in H for y in H)


def is_cyclic_set(G, H):
    return any(G.order(x) == len(H) for x in H)


def frattini(G, levels):
    maxes = levels[-2]
    out = set(G.elements)
    for M in maxes:
        out &= M
    return frozenset(out)


def log_p(m, p):
    k = 0
    while m > 1:
        assert m % p == 0
        m //= p
        k += 1
    return k


def product_set(G, A, B):
    return frozenset(G.mul(a, b) for a in A for b in B)


def find_iso_to_d4(G):
    """An isomorphism D_4 -> G sending r^i s^j to a^i b^j, if G has a of order 4 and b of order 2
    outside <a> with b a b^-1 = a^-1; checked to be a bijective homomorphism."""
    for a in G.elements:
        if G.order(a) != 4:
            continue
        A = G.gen([a])
        for b in G.elements:
            if b in A or G.order(b) != 2 or G.m(b, a, G.inv(b)) != G.inv(a):
                continue
            f = {}
            for i in range(4):
                for j in range(2):
                    f[D4.m(D4.power(r, i), D4.power(s, j))] = G.m(G.power(a, i), G.power(b, j))
            if len(set(f.values())) == 8 and all(f[D4.mul(u, v)] == G.mul(f[u], f[v]) for u in D4.elements for v in D4.elements):
                return f
    return None


# --- the groups used ----------------------------------------------------------------------
D4, r, s = dihedral(4)
e4 = D4.e
r2, r3 = D4.power(r, 2), D4.power(r, 3)
rs, r2s, r3s = D4.m(r, s), D4.m(r2, s), D4.m(r3, s)
Q8 = quaternion8()
one, m1 = (1, '1'), (-1, '1')
qi, qj, qk = (1, 'i'), (1, 'j'), (1, 'k')
C8, C4C2, C222, V4 = abelian(8), abelian(4, 2), abelian(2, 2, 2), abelian(2, 2)
order8 = [C8, C4C2, C222, D4, Q8]

D8, R, S = dihedral(8)
Q16 = metacyclic(8, 2, 7, 4, "Q_16")
SD16 = metacyclic(8, 2, 3, 0, "SD_16")
M16 = metacyclic(8, 2, 5, 0, "M_16")
C4sC4 = metacyclic(4, 4, 3, 0, "C_4 x| C_4")
X = (0j, 1 + 0j, 1 + 0j, 0j)
Zm = (1 + 0j, 0j, 0j, -1 + 0j)
iI = (1j, 0j, 0j, 1j)
Pauli = matrix_group([X, Zm, iI], "D_4 o C_4")
C22sC4 = Group([(u, v, c) for u in range(2) for v in range(2) for c in range(4)],
               lambda a, b: ((a[0] + (b[1] if a[2] % 2 else b[0])) % 2,
                             (a[1] + (b[0] if a[2] % 2 else b[1])) % 2, (a[2] + b[2]) % 4), "C_2^2 x| C_4")
C2 = abelian(2)
C4C4 = abelian(4, 4)
order16 = [D8, Q16, SD16, M16, C4sC4, Pauli, C22sC4, direct(C2, D4, "C_2 x D_4"), direct(C2, Q8, "C_2 x Q_8"),
           abelian(16), abelian(8, 2), C4C4, abelian(4, 2, 2), abelian(2, 2, 2, 2)]
assert all(len(G) == 16 for G in order16)


def invariant(G):
    orders = sorted(G.order(g) for g in G.elements)
    subs = sorted(len(H) for H in G.subgroups())
    return (tuple(orders), len(G.centre()), G.is_abelian(), tuple(subs), len(G.derived()))


assert len({invariant(G) for G in order16}) == 14   # the fourteen groups of order 16 are pairwise non-isomorphic

He3 = heisenberg(3)
C9sC3 = metacyclic(9, 3, 4, 0, "C_9 x| C_3")
order27 = [abelian(27), abelian(9, 3), abelian(3, 3, 3), He3, C9sC3]
C3 = abelian(3)


def wmul(a, b):
    v, c = a
    w, d = b
    sw = tuple(w[(i - c) % 3] for i in range(3))
    return (tuple((v[i] + sw[i]) % 3 for i in range(3)), (c + d) % 3)


W81 = Group([(v, c) for v in product(range(3), repeat=3) for c in range(3)], wmul, "C_3 wr C_3")
He3xC3 = direct(He3, C3, "He_3 x C_3")
order81 = [abelian(3, 3, 3, 3), abelian(9, 3, 3), abelian(9, 9), abelian(27, 3), abelian(81), He3xC3,
           direct(C9sC3, C3, "(C_9 x| C_3) x C_3"), W81, metacyclic(27, 3, 10, 0, "M_81"),
           metacyclic(9, 9, 4, 0, "C_9 x| C_9")]
assert all(len(G) == 81 for G in order81)

# D_4 o D_4: the quotient of D_4 x D_4 by the central subgroup {(e, e), (r^2, r^2)}
D4xD4 = direct(D4, D4, "D_4 x D_4")
zz = (r2, r2)


def canon(x):
    return min(x, D4xD4.mul(x, zz), key=repr)


E32 = Group(sorted({canon(x) for x in D4xD4.elements}, key=repr), lambda a, b: canon(D4xD4.mul(a, b)), "D_4 o D_4")
assert len(E32) == 32

S3 = perm_group([cyc(3, [0, 1, 2]), cyc(3, [0, 1])], 3, "S_3")
S4 = perm_group([cyc(4, [0, 1, 2, 3]), cyc(4, [0, 1])], 4, "S_4")
A4 = perm_group([cyc(4, [0, 1, 2]), cyc(4, [0, 1], [2, 3])], 4, "A_4")
assert (len(S3), len(S4), len(A4)) == (6, 24, 12)

LEVELS = {}
for G in order8 + order16 + order27 + order81 + [V4, E32]:
    LEVELS[G.name] = p_subgroups(G, p_of(len(G)))
# the level method finds every subgroup: compare with the closure method for the groups of order at most 32
for G in order8 + order16 + order27 + [V4, E32]:
    by_closure = G.subgroups()
    assert set().union(*LEVELS[G.name]) == by_closure, G.name


def cnt(G):
    return counts(LEVELS[G.name])


def ncnt(G):
    return normal_counts(G, LEVELS[G.name])


def subgroups_of_order(G, m):
    return [H for level in LEVELS[G.name] for H in level if len(H) == m]


# --- grp.pgroups.pair-subgroup-counts-of-d4-and-q8 ---------------------------------------
assert sorted(D4.order(x) for x in D4.elements) == [1, 2, 2, 2, 2, 2, 4, 4]
assert D4.order(r) == D4.order(r3) == 4 and all(D4.order(x) == 2 for x in (r2, s, rs, r2s, r3s))
assert all(D4.m(D4.power(r, i), s, D4.power(r, i), s) == e4 for i in range(4))
assert all(D4.m(s, D4.power(r, i), D4.inv(s)) == D4.inv(D4.power(r, i)) for i in range(4))
assert cnt(D4) == [1, 5, 3, 1] and ncnt(D4) == [1, 1, 3, 1]
assert set(subgroups_of_order(D4, 4)) == {D4.gen([r]), frozenset([e4, r2, s, r2s]), frozenset([e4, r2, rs, r3s])}
assert D4.gen([r]) == D4.gen([r3])
assert [H for H in subgroups_of_order(D4, 2) if D4.is_normal(H)] == [frozenset([e4, r2])]
assert all(D4.mul(r2, g) == D4.mul(g, r2) for g in (r, s))
assert D4.conj(r, s) == r2s and D4.conj(r, rs) == r3s
orbits = {frozenset(D4.conj_set(g, H) for g in D4.elements) for H in subgroups_of_order(D4, 2) if not D4.is_normal(H)}
assert orbits == {frozenset([frozenset([e4, s]), frozenset([e4, r2s])]), frozenset([frozenset([e4, rs]), frozenset([e4, r3s])])}
assert [x for x in Q8.elements if Q8.order(x) == 2] == [m1]
assert sorted(Q8.order(x) for x in Q8.elements) == [1, 2, 4, 4, 4, 4, 4, 4]
assert Q8.m(qi, qi) == Q8.m(qj, qj) == Q8.m(qk, qk) == m1
assert Q8.m(qi, qj) == qk and Q8.m(qj, qk) == qi and Q8.m(qk, qi) == qj
assert cnt(Q8) == [1, 1, 3, 1] and ncnt(Q8) == [1, 1, 3, 1]
neg = lambda x: Q8.mul(m1, x)
assert set(subgroups_of_order(Q8, 4)) == {frozenset([one, m1, x, neg(x)]) for x in (qi, qj, qk)}
assert Q8.centre() == frozenset([one, m1])
assert all(G.is_normal(H) for G in (Q8,) for level in LEVELS["Q_8"] for H in level)
done("grp.pgroups.pair-subgroup-counts-of-d4-and-q8")

# --- grp.pgroups.eg-subgroup-counts-of-order-8 ------------------------------------------
table8 = {"C_8": ([1, 1, 1, 1], [1, 1, 1, 1]), "C_4 x C_2": ([1, 3, 3, 1], [1, 3, 3, 1]),
          "C_2 x C_2 x C_2": ([1, 7, 7, 1], [1, 7, 7, 1]), "D_4": ([1, 5, 3, 1], [1, 1, 3, 1]),
          "Q_8": ([1, 1, 3, 1], [1, 1, 3, 1])}
for G in order8:
    assert (cnt(G), ncnt(G)) == table8[G.name], G.name
    assert all(c % 2 == 1 for c in cnt(G) + ncnt(G))
    assert all((a - b) % 2 == 0 for a, b in zip(cnt(G), ncnt(G)))
assert (cnt(D4)[1] - ncnt(D4)[1]) == 4
assert {x for x in C4C2.elements if C4C2.order(x) == 2} == {(2, 0), (0, 1), (2, 1)}
assert {x for x in C4C2.elements if C4C2.order(x) == 4} == {(1, 0), (3, 0), (1, 1), (3, 1)}
cyc4 = [H for H in subgroups_of_order(C4C2, 4) if is_cyclic_set(C4C2, H)]
assert set(cyc4) == {C4C2.gen([(1, 0)]), C4C2.gen([(1, 1)])}
assert [H for H in subgroups_of_order(C4C2, 4) if not is_cyclic_set(C4C2, H)] == [frozenset([(0, 0), (2, 0), (0, 1), (2, 1)])]
assert all(len(subgroups_of_order(abelian(8), 2 ** k)) == 1 for k in range(4))
done("grp.pgroups.eg-subgroup-counts-of-order-8")

# --- grp.pgroups.eg-double-count-in-d4 ----------------------------------------------------
maxD4 = LEVELS["D_4"][2]
V, Vp = frozenset([e4, r2, s, r2s]), frozenset([e4, r2, rs, r3s])
assert maxD4 == {D4.gen([r]), V, Vp}
PhiD4 = frattini(D4, LEVELS["D_4"])
assert PhiD4 == frozenset([e4, r2]) and log_p(8 // len(PhiD4), 2) == 2 and (2 ** 2 - 1) // (2 - 1) == 3
by_M = {M: sum(1 for H in subgroups_of_order(D4, 2) if H <= M) for M in maxD4}
assert by_M == {D4.gen([r]): 1, V: 3, Vp: 3} and sum(by_M.values()) == 7
c = {H: sum(1 for M in maxD4 if H <= M) for H in subgroups_of_order(D4, 2)}
w = {H: log_p(len(product_set(D4, H, PhiD4)) // len(PhiD4), 2) for H in c}
assert c[PhiD4] == 3 and w[PhiD4] == 0
for x, M in ((s, V), (r2s, V), (rs, Vp), (r3s, Vp)):
    H = frozenset([e4, x])
    assert c[H] == 1 and w[H] == 1 and [N for N in maxD4 if H <= N] == [M]
assert sum(c.values()) == 7 and 7 % 2 == len(c) % 2 == 1
done("grp.pgroups.eg-double-count-in-d4")

# --- grp.pgroups.eg-gaussian-binomial-congruence ----------------------------------------


def gauss(n, k, p):
    num = den = 1
    for i in range(k):
        num *= p ** (n - i) - 1
        den *= p ** (k - i) - 1
    assert num % den == 0
    return num // den


for (p, n), expected in (((2, 4), [1, 15, 35, 15, 1]), ((3, 4), [1, 40, 130, 40, 1]), ((5, 3), [1, 31, 31, 1])):
    G = abelian(*([p] * n))
    got = counts(LEVELS[G.name]) if G.name in LEVELS else counts(p_subgroups(G, p))
    assert got == expected == [gauss(n, k, p) for k in range(n + 1)]
    assert all(x % p == 1 for x in got)
assert (15, 35, 40, 130, 31) == (7 * 2 + 1, 17 * 2 + 1, 13 * 3 + 1, 43 * 3 + 1, 6 * 5 + 1)
done("grp.pgroups.eg-gaussian-binomial-congruence")

# --- grp.pgroups.eg-orders-that-are-not-prime-powers ------------------------------------


def by_order(G):
    out = {}
    for H in G.subgroups():
        out[len(H)] = out.get(len(H), 0) + 1
    return out


bS4, bA4 = by_order(S4), by_order(A4)
assert bS4 == {1: 1, 2: 9, 3: 4, 4: 7, 6: 4, 8: 3, 12: 1, 24: 1}
assert bA4 == {1: 1, 2: 3, 3: 4, 4: 1, 12: 1} and 6 not in bA4
assert bS4[6] % 2 == 0
assert all(bS4[m] % p == 1 for m, p in ((2, 2), (4, 2), (8, 2), (3, 3)))
assert all(bA4[m] % p == 1 for m, p in ((2, 2), (4, 2), (3, 3)))
S3_2 = [H for H in S3.subgroups() if len(H) == 2]
assert len(S3_2) == 3 and not any(S3.is_normal(H) for H in S3_2)
assert S3.conj(cyc(3, [0, 2]), cyc(3, [0, 1])) == cyc(3, [1, 2])
assert any(len({S3.conj_set(g, H) for g in S3.elements}) == 3 for H in S3_2)
done("grp.pgroups.eg-orders-that-are-not-prime-powers")

# --- grp.pgroups.false-count-mod-p-squared -----------------------------------------------
assert cnt(V4) == [1, 3, 1] and 3 % 4 != 1
for p in (3, 5, 7):
    CpCp = abelian(p, p)
    t = counts(p_subgroups(CpCp, p))[1]
    assert t == p + 1 and t % (p * p) != 1
done("grp.pgroups.false-count-mod-p-squared")

# --- grp.pgroups.false-cyclic-subgroup-count ---------------------------------------------
assert set(cyc4) == {C4C2.gen([(1, 0)]), C4C2.gen([(1, 1)])} and len(cyc4) == 2
maxC4C2 = LEVELS["C_4 x C_2"][2]
assert sorted(sum(1 for H in cyc4 if H <= M) for M in maxC4C2) == [0, 1, 1]
Om = frozenset([(0, 0), (2, 0), (0, 1), (2, 1)])
assert Om in maxC4C2 and not any(H <= Om for H in cyc4)
done("grp.pgroups.false-cyclic-subgroup-count")

# --- grp.pgroups.false-subgroups-of-given-type-count -------------------------------------
klein = [H for H in subgroups_of_order(D4, 4) if not is_cyclic_set(D4, H)]
assert set(klein) == {V, Vp} and all(D4.is_normal(H) for H in klein)
assert [H for H in subgroups_of_order(D4, 4) if is_cyclic_set(D4, H)] == [D4.gen([r])]
assert not any(H <= D4.gen([r]) for H in klein)
done("grp.pgroups.false-subgroups-of-given-type-count")

# --- grp.pgroups.false-unique-subgroup-of-order-p-cyclic --------------------------------
assert [x for x in Q8.elements if Q8.order(x) == 2] == [m1] and cnt(Q8)[1] == 1
assert not any(Q8.order(x) == 8 for x in Q8.elements)
assert Q8.m(qj, qj) == Q8.m(qi, qi) == m1
assert Q8.mul(qj, Q8.inv(qi)) == qk and Q8.mul(qj, neg(qi)) == qk and Q8.order(qk) == 4
done("grp.pgroups.false-unique-subgroup-of-order-p-cyclic")

# --- x.grp.pgroups.counting-subgroups.01 -------------------------------------------------
assert cnt(D8) == [1, 9, 5, 3, 1] and cnt(Q16) == [1, 1, 5, 3, 1] and cnt(C4C4) == [1, 3, 7, 3, 1]
assert cnt(He3) == [1, 13, 4, 1]
assert all(x % 2 == 1 for G in (D8, Q16, C4C4) for x in cnt(G)) and all(x % 3 == 1 for x in cnt(He3))
eD8 = D8.e
assert all(D8.order(D8.m(D8.power(R, i), S)) == 2 for i in range(8))
assert [i for i in range(8) if D8.order(D8.power(R, i)) == 2] == [4]
assert [i for i in range(8) if D8.order(D8.power(R, i)) == 4] == [2, 6]
R2, R4 = D8.power(R, 2), D8.power(R, 4)
cycD8 = [H for H in subgroups_of_order(D8, 4) if is_cyclic_set(D8, H)]
assert cycD8 == [D8.gen([R2])]
assert {H for H in subgroups_of_order(D8, 4) if not is_cyclic_set(D8, H)} == \
    {frozenset([eD8, R4, D8.m(D8.power(R, i), S), D8.m(D8.power(R, i + 4), S)]) for i in range(4)}
sqD8 = D8.gen({D8.mul(x, x) for x in D8.elements})
assert sqD8 == D8.gen([R2]) and len(sqD8) == 4
assert set(subgroups_of_order(D8, 8)) == {D8.gen([R]), D8.gen([R2, S]), D8.gen([R2, D8.mul(R, S)])}
x16, y16, e16 = (1, 0), (0, 1), Q16.e
assert len(Q16) == 16 and Q16.order(x16) == 8 and Q16.power(y16, 2) == Q16.power(x16, 4)
assert Q16.conj(y16, x16) == Q16.inv(x16) and Q16.conj(Q16.inv(y16), x16) == Q16.inv(x16)
assert all(Q16.power(Q16.mul(y16, Q16.power(x16, i)), 2) == Q16.power(x16, 4) for i in range(8))
assert [g for g in Q16.elements if Q16.order(g) == 2] == [Q16.power(x16, 4)]
assert len([g for g in Q16.elements if Q16.order(g) == 4]) == 10
assert all(is_cyclic_set(Q16, H) for H in subgroups_of_order(Q16, 4))
sqQ16 = Q16.gen({Q16.mul(g, g) for g in Q16.elements})
assert sqQ16 == Q16.gen([Q16.power(x16, 2)]) and len(sqQ16) == 4
assert set(subgroups_of_order(Q16, 8)) == {Q16.gen([x16]), Q16.gen([Q16.power(x16, 2), y16]),
                                           Q16.gen([Q16.power(x16, 2), Q16.mul(x16, y16)])}
two = frozenset(v for v in C4C4.elements if all(a % 2 == 0 for a in v))
assert len(two) == 4 and len([v for v in C4C4.elements if C4C4.order(v) == 4]) == 12
assert [H for H in subgroups_of_order(C4C4, 4) if not is_cyclic_set(C4C4, H)] == [two]
assert len([H for H in subgroups_of_order(C4C4, 4) if is_cyclic_set(C4C4, H)]) == 6
assert frozenset(C4C4.mul(v, v) for v in C4C4.elements) == two
for G, Q in ((D8, sqD8), (Q16, sqQ16), (C4C4, two)):  # the quotient by the squares is V_4: every square lies in Q
    assert G.is_normal(Q)                                  # Q is normal (conjugates of squares are squares)
    assert all(G.conj(g, G.mul(x, x)) == G.mul(G.conj(g, x), G.conj(g, x)) for g in G.elements for x in G.elements)
    assert len(G) // len(Q) == 4 and all(G.mul(g, g) in Q for g in G.elements)
    assert all(Q <= M for M in subgroups_of_order(G, 8))
for m in range(1, 7):
    for g in He3.elements:
        a, b, c_ = g
        assert He3.power(g, m) == ((m * a) % 3, (m * b) % 3, (m * c_ + a * b * m * (m - 1) // 2) % 3)
assert all(He3.order(g) == 3 for g in He3.elements if g != He3.e)
Z3 = He3.centre()
assert Z3 == frozenset((0, 0, c_) for c_ in range(3))
assert all(Z3 <= H and He3.is_normal(H) for H in subgroups_of_order(He3, 9))
done("x.grp.pgroups.counting-subgroups.01")

# --- x.grp.pgroups.counting-subgroups.02 -------------------------------------------------


def solutions(G, d):
    return sum(1 for g in G.elements if G.power(g, d) == G.e)


for n in range(3, 13):
    Dn, _, _ = dihedral(n)
    t = solutions(Dn, 2)
    assert t == (n + 1 if n % 2 else n + 2) and t % 2 == 0
    assert len([H for H in Dn.subgroups() if len(H) == 2]) == t - 1
assert solutions(Q8, 2) == 2 and solutions(S4, 2) == 10 and solutions(A4, 3) == 9 and solutions(S4, 3) == 9
assert len([g for g in S4.elements if S4.order(g) == 3]) == 8
assert {g for g in S4.elements if S4.order(g) == 3} <= set(A4.elements)
assert (bS4[2], bS4[3], bA4[3]) == (9, 4, 4) and cnt(Q8)[1] == 1
assert all(x % p == p - 1 for x, p in ((1, 2), (9, 2), (8, 3), (8, 3)))
done("x.grp.pgroups.counting-subgroups.02")

# --- x.grp.pgroups.counting-subgroups.03 -------------------------------------------------
for p in (2, 3, 5):
    assert counts(p_subgroups(abelian(p, p), p))[1] == p + 1
assert cnt(Q8)[1] == 1 and cnt(V4)[1] == 3 and cnt(C4C2)[1] == 3
for G in order8 + order16 + order27 + [V4, abelian(2), abelian(4), abelian(3), abelian(9), abelian(3, 3)]:
    p = p_of(len(G))
    t = counts(LEVELS[G.name])[1] if G.name in LEVELS else counts(p_subgroups(G, p))[1]
    assert t != 2 and (t != 3 or p == 2)
done("x.grp.pgroups.counting-subgroups.03")

# --- x.grp.pgroups.counting-subgroups.04 -------------------------------------------------
assert (sum(cnt(D4)), sum(cnt(Q8)), sum(cnt(He3))) == (10, 6, 19)
for G in order8 + order16 + order27 + order81:
    p = p_of(len(G))
    n = log_p(len(G), p)
    assert sum(cnt(G)) % p == (n + 1) % p, G.name
done("x.grp.pgroups.counting-subgroups.04")

# --- x.grp.pgroups.counting-subgroups.06 -------------------------------------------------
for p in (2, 3, 5, 7):
    Mp = metacyclic(p * p, p, 1 + p, 0, f"M_{p}^3")
    Hp = heisenberg(p)
    assert len(Mp) == len(Hp) == p ** 3
    x_, y_ = (1, 0), (0, 1)
    assert Mp.order(x_) == p * p and Mp.order(y_) == p and Mp.conj(y_, x_) == Mp.power(x_, 1 + p)
    if p == 2:
        assert [len([g for g in G.elements if G.order(g) == 2]) for G in (Mp, Hp)] == [5, 5]
        assert Hp.power((1, 1, 0), 2) == (0, 0, 1)
        assert find_iso_to_d4(Mp) is not None and find_iso_to_d4(Hp) is not None
        assert (p + 1, p * p + p + 1) == (3, 7)
        continue
    for a in range(p * p):
        for b in range(p):
            g = Mp.m(Mp.power(x_, a), Mp.power(y_, b))
            assert g == (a, b)
            Sp = p + b * p * p * (p - 1) // 2
            assert Mp.power(g, p) == Mp.power(x_, (a * Sp) % (p * p))
            assert Mp.power(g, p) == Mp.power(x_, (a * p) % (p * p))
    for m in range(1, 2 * p + 1):
        for a in range(0, p * p, max(1, p // 2)):
            for b in range(p):
                Sm = m + b * p * m * (m - 1) // 2
                assert Mp.power((a, b), m) == ((a * Sm) % (p * p), (b * m) % p)
    sol = {g for g in Mp.elements if Mp.power(g, p) == Mp.e}
    assert sol == {(a, b) for a in range(0, p * p, p) for b in range(p)} and len(sol) == p * p
    assert len(sol) - 1 == p * p - 1 and (p * p - 1) // (p - 1) == p + 1
    assert all(Hp.power(g, p) == Hp.e for g in Hp.elements)
    assert len([g for g in Hp.elements if Hp.order(g) == p]) == p ** 3 - 1 and (p ** 3 - 1) // (p - 1) == p * p + p + 1
    if p <= 5:
        assert counts(p_subgroups(Mp, p))[1] == p + 1 and counts(p_subgroups(Hp, p))[1] == p * p + p + 1
done("x.grp.pgroups.counting-subgroups.06", "(p = 2, 3, 5, 7; subgroup counts by enumeration for p <= 5)")

# --- x.grp.pgroups.counting-subgroups.09 -------------------------------------------------
assert sorted(by_M.values()) == [1, 3, 3] and sum(by_M.values()) * (2 - 1) // (2 ** 1 - 1) == 7 != cnt(D4)[1] == 5
assert PhiD4 in subgroups_of_order(D4, 2) and all(PhiD4 <= M for M in maxD4)
done("x.grp.pgroups.counting-subgroups.09")

# --- x.grp.pgroups.counting-subgroups.10 -------------------------------------------------
assert [H for H in subgroups_of_order(D4, 8) if is_abelian_set(D4, H)] == []
assert [H for H in subgroups_of_order(E32, 16) if is_abelian_set(E32, H)] == []
# the reason given: z is the image of (r^2, e) and of (e, r^2); Z(G) = {e, z}; every commutator lies in it;
# y -> [x, y] is a homomorphism, and [x x', y] = [x, y][x', y]; G is not abelian; D_4 commutators lie in <r^2>
zE = canon((r2, e4))
assert zE == canon((e4, r2)) and zE != E32.e and E32.centre() == frozenset([E32.e, zE])
assert all(D4.m(a, b, D4.inv(a), D4.inv(b)) in (e4, r2) for a in D4.elements for b in D4.elements)
comm = lambda x, y: E32.m(x, y, E32.inv(x), E32.inv(y))
assert all(comm(x, y) in (E32.e, zE) for x in E32.elements for y in E32.elements)
assert all(comm(x, E32.mul(y, y2)) == E32.mul(comm(x, y), comm(x, y2)) and
           comm(E32.mul(x, y), y2) == E32.mul(comm(x, y2), comm(y, y2))
           for x in E32.elements for y in E32.elements for y2 in E32.elements)
assert not E32.is_abelian()
# G is not abelian because [r, s] = r^2 in D_4 (s r^-1 s^-1 = r), so the images of (r, e) and (s, e) have commutator z
assert D4.m(s, D4.inv(r), D4.inv(s)) == r and D4.m(r, s, D4.inv(r), D4.inv(s)) == r2
assert comm(canon((r, e4)), canon((s, e4))) == canon((r2, e4)) == zE
for G in order16:
    assert sum(1 for H in subgroups_of_order(G, 8) if is_abelian_set(G, H)) % 2 == 1, G.name
done("x.grp.pgroups.counting-subgroups.10")

# --- x.grp.pgroups.counting-subgroups.12 -------------------------------------------------
assert {x for x in C4C2.elements if C4C2.order(x) == 4} == {(1, 0), (3, 0), (1, 1), (3, 1)} and len(cyc4) == 2
assert cnt(C4C2)[2] == 3
for p in (2, 3, 5):  # c_2 = 1 in C_(p^2) and c_2 = p in C_(p^2) x C_p, with p^3 - p^2 elements of order p^2
    for A, c2 in ((abelian(p * p), 1), (abelian(p * p, p), p)):
        assert sum(1 for H in p_subgroups(A, p)[2] if is_cyclic_set(A, H)) == c2
    A = abelian(p * p, p)
    assert len([g for g in A.elements if A.order(g) == p * p]) == p ** 3 - p ** 2 and (p ** 3 - p ** 2) // (p * p - p) == p
for G in order8 + order16 + order27:
    p = p_of(len(G))
    for k in range(1, log_p(len(G), p) + 1):
        ck = sum(1 for H in subgroups_of_order(G, p ** k) if is_cyclic_set(G, H))
        assert len([g for g in G.elements if G.order(g) == p ** k]) == (p ** k - p ** (k - 1)) * ck
done("x.grp.pgroups.counting-subgroups.12")

# --- x.grp.pgroups.counting-subgroups.16 -------------------------------------------------
table16 = {"C_9 x C_3": [4, 4], "C_3 x C_3 x C_3": [13, 13], "Heis(3)": [13, 4], "C_9 x| C_3": [4, 4],
           "C_3 x C_3 x C_3 x C_3": [40, 130, 40], "C_9 x C_9": [4, 13, 4], "He_3 x C_3": [40, 49, 13],
           "C_3 wr C_3": [22, 22, 4]}
seen = 0
for G in order27 + order81:
    if G.name in table16:
        assert cnt(G)[1:-1] == table16[G.name], G.name
        assert all(x % 9 == 4 for x in table16[G.name])
        seen += 1
assert seen == 8
# C_3 wr C_3 is F_3^3 x| C_3 with C_3 permuting the coordinates cyclically; it is not abelian
assert not W81.is_abelian() and W81.mul(((0, 0, 0), 1), ((1, 0, 0), 0)) == ((0, 1, 0), 1)
# part (c) and (d): the maximal subgroups of the non-cyclic groups number 1 + p modulo p^2, for p = 2 and 3
for G in order8 + order16 + order27 + order81:
    p = p_of(len(G))
    if any(G.order(g) == len(G) for g in G.elements):
        continue
    assert cnt(G)[-2] % (p * p) == 1 + p, G.name
assert cnt(D4)[1] % 4 == 1 and cnt(Q8)[1] == 1 and cnt(D4)[2] == cnt(Q8)[2] == 3
done("x.grp.pgroups.counting-subgroups.16")

# --- x.grp.pgroups.counting-subgroups.18 -------------------------------------------------
assert (bS4[2], bS4[4], bS4[8], bS4[3]) == (9, 7, 3, 4) and (bA4[2], bA4[4], bA4[3]) == (3, 1, 4)
assert len([g for g in S4.elements if S4.order(g) == 2]) == 9
assert bS4[6] == 4 and 6 not in bA4
done("x.grp.pgroups.counting-subgroups.18")

# --- instances of the general theorems ---------------------------------------------------
for G in order8 + order16 + order27 + order81 + [E32]:
    p = p_of(len(G))
    assert all(x % p == 1 for x in cnt(G)), G.name                  # grp.pgroups.counting-subgroups
    assert all(x % p == 1 for x in ncnt(G)), G.name                 # grp.pgroups.counting-normal-subgroups
instances("grp.pgroups.counting-subgroups, grp.pgroups.counting-normal-subgroups",
          "on the 5 + 14 + 5 + 10 groups of order 8, 16, 27, 81 built here and on D_4 o D_4")
for G in order8 + order16 + order27:
    p = p_of(len(G))
    levels = LEVELS[G.name]
    allsubs = [H for level in levels for H in level]
    Phi = frattini(G, levels)
    d = log_p(len(G) // len(Phi), p)
    maxes = levels[-2]
    assert len(maxes) == (p ** d - 1) // (p - 1)
    for H in allsubs:
        if len(H) == len(G):
            continue
        wH = log_p(len(product_set(G, H, Phi)) // len(Phi), p)
        assert wH < d
        assert sum(1 for M in maxes if H <= M) == (p ** (d - wH) - 1) // (p - 1)
    for H in allsubs:                                              # grp.pgroups.counting-subgroups-containing
        for level in levels:
            if len(next(iter(level))) >= len(H):
                assert sum(1 for K in level if H <= K) % p == 1
    for level in levels:                                           # orbits of conjugation have p-power size
        for H in level:
            assert is_p_power(len({G.conj_set(g, H) for g in G.elements}), p)
instances("grp.pgroups.maximal-subgroups-containing-a-subgroup, grp.pgroups.counting-subgroups-containing",
          "on every subgroup of the 24 groups of order 8, 16 and 27 built here")
for G, ps in ((S3, (2, 3)), (S4, (2, 3)), (A4, (2, 3)), (dihedral(5)[0], (2, 5)), (dihedral(6)[0], (2, 3))):
    for p in ps:
        t = solutions(G, p)
        assert t % p == 0 and (t - 1) % p == p - 1
        assert sum(1 for H in G.subgroups() if len(H) == p) % p == 1
for G in order8 + order16 + order27:
    p = p_of(len(G))
    assert solutions(G, p) % p == 0
# --- grp.pgroups.counting-subgroups, the remark on S_3 (an instance; the unit is not marked script) ---
maxS3 = S3.maximal_subgroups()
assert sorted(6 // len(M) for M in maxS3) == [2, 3, 3, 3]
assert frozenset.intersection(*maxS3) == frozenset([S3.e]) and len(S3_2) == 3 and len(S3_2) % 2 == 1
instances("grp.pgroups.counting-subgroups", "the remark: maximal subgroups of S_3 of index 2 and 3, Phi(S_3) = e, three subgroups of order 2")
instances("grp.pgroups.counting-elements-of-order-p", "on S_3, S_4, A_4, D_5, D_6 and the p-groups of order 8, 16, 27")
