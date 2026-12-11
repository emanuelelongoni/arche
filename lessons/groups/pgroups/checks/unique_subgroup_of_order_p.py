"""Checks of the concrete claims in 12-unique-subgroup-of-order-p.md.

Run from the cluster directory: python3 checks/unique_subgroup_of_order_p.py
Plain Python; no third-party package is needed. Groups are lists of hashable elements with an
explicit multiplication. Commutators are not used. Permutations do not occur.

Models. ext(p, n, r, s) has elements (a, b) = x^a y^b with a modulo p^(n-1) and 0 <= b < p and the
product rule of the normal-form theorem of lesson 11 (y x y^-1 = x^r, y^p = x^s); associativity
of each such table of order at most 32 is asserted. Other groups are direct products, semidirect products and
groups of matrices over a finite field, or of quaternions with coordinates in Q(sqrt 2).

Subgroups are enumerated in full (every subgroup, not only those with two generators).

Lines starting "ok" name a unit whose concrete claims were asserted; lines starting
"instances" name a general statement that was tested on the groups listed only.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def ok(unit, what):
    print(f"ok {unit}: {what}")


def instances(unit, what):
    print(f"instances {unit}: {what}")


# --- a small library of finite groups -----------------------------------------------------

class Group:
    def __init__(self, elements, mul, name, check_assoc=False):
        self.elements = list(elements)
        self.mul = mul
        self.name = name
        self.set = frozenset(self.elements)
        assert len(self.set) == len(self.elements), name
        ids = [x for x in self.elements if mul(x, x) == x]
        assert len(ids) == 1, name
        self.e = ids[0]
        assert all(mul(self.e, x) == x == mul(x, self.e) for x in self.elements), name
        if check_assoc:
            for x in self.elements:
                for y in self.elements:
                    xy = mul(x, y)
                    assert xy in self.set, name
                    for z in self.elements:
                        assert mul(xy, z) == mul(x, mul(y, z)), name
        self._orders = {}
        self._inv = {}
        self._subgroups = None

    def __len__(self):
        return len(self.elements)

    def order(self, x):
        if x not in self._orders:
            k, y = 1, x
            while y != self.e:
                y, k = self.mul(y, x), k + 1
            self._orders[x] = k
        return self._orders[x]

    def power(self, x, k):
        k %= self.order(x)
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def inv(self, x):
        if x not in self._inv:
            self._inv[x] = self.power(x, self.order(x) - 1)
        return self._inv[x]

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def gen(self, gens):
        sub, frontier, gens = {self.e}, [self.e], list(gens)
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

    def subgroups(self):
        """Every subgroup, found by adjoining one element at a time, starting from the trivial one."""
        if self._subgroups is None:
            trivial = frozenset([self.e])
            gens = {trivial: []}
            queue = [trivial]
            while queue:
                H = queue.pop()
                for g in self.elements:
                    if g in H:
                        continue
                    K = self.gen(gens[H] + [g])
                    if K not in gens:
                        gens[K] = gens[H] + [g]
                        queue.append(K)
            self._subgroups = set(gens)
        return self._subgroups

    def subgroups_of_order(self, k):
        return [H for H in self.subgroups() if len(H) == k]

    def centre(self):
        return frozenset(z for z in self.elements if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def is_abelian(self, H=None):
        H = self.elements if H is None else H
        return all(self.mul(a, b) == self.mul(b, a) for a in H for b in H)

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.elements for h in H)

    def is_cyclic(self, H=None):
        H = self.elements if H is None else H
        return any(self.order(h) == len(H) for h in H)

    def elements_of_order(self, d, H=None):
        H = self.elements if H is None else H
        return [x for x in H if self.order(x) == d]

    def order_stats(self, H=None):
        H = self.elements if H is None else H
        stats = {}
        for x in H:
            stats[self.order(x)] = stats.get(self.order(x), 0) + 1
        return tuple(sorted(stats.items()))

    def is_quaternion(self, H=None):
        """True if H has a pair (x, y) with |x| = |H|/2 >= 4, y outside <x>, y x y^-1 = x^-1 and
        y^2 = x^(|H|/4): by the uniqueness part of the normal-form theorem H is then Q_|H|."""
        H = frozenset(self.elements if H is None else H)
        m = len(H)
        if m < 8 or m & (m - 1):
            return False
        for x in H:
            if self.order(x) != m // 2:
                continue
            X = self.gen([x])
            z = self.power(x, m // 4)
            return any(self.conj(y, x) == self.inv(x) and self.mul(y, y) == z for y in H - X) and \
                all(self.conj(y, x) == self.inv(x) and self.mul(y, y) == z for y in H - X)
        return False

    def is_dihedral(self, H=None):
        """Pair with data (-1, 0), cyclic part of order |H|/2 >= 4 (order 4 means V_4, tested apart)."""
        H = frozenset(self.elements if H is None else H)
        m = len(H)
        for x in H:
            if self.order(x) == m // 2 and m >= 8:
                X = self.gen([x])
                return all(self.conj(y, x) == self.inv(x) and self.mul(y, y) == self.e for y in H - X)
        return False

    def is_elementary_rank_two(self, H, p):
        return len(H) == p * p and all(self.order(h) in (1, p) for h in H) and self.is_abelian(H)

    def n_subgroups_of_order_p(self, p):
        n = len(self.elements_of_order(p))
        assert n % (p - 1) == 0
        assert n // (p - 1) == len(self.subgroups_of_order(p))
        return n // (p - 1)


def tab(G):
    """The same group with elements 0..n-1 and a multiplication table (faster)."""
    idx = {g: i for i, g in enumerate(G.elements)}
    n = len(G)
    table = [[idx[G.mul(g, h)] for h in G.elements] for g in G.elements]
    return Group(list(range(n)), lambda a, b: table[a][b], G.name)


def quotient(G, N, name):
    coset = {g: frozenset(G.mul(g, n) for n in N) for g in G.elements}
    els = sorted(set(coset.values()), key=sorted)
    rep = {c: min(c) for c in els}
    return Group(els, lambda c, d: coset[G.mul(rep[c], rep[d])], name), coset


def cyclic(n):
    return Group(list(range(n)), lambda a, b: (a + b) % n, f"C_{n}")


def direct(G, H, name=None):
    els = [(g, h) for g in G.elements for h in H.elements]
    return Group(els, lambda u, v: (G.mul(u[0], v[0]), H.mul(u[1], v[1])), name or f"{G.name} x {H.name}")


def abelian(*ns):
    els = list(product(*[range(n) for n in ns]))
    return Group(els, lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns)),
                 " x ".join(f"C_{n}" for n in ns))


def ext(p, n, r, s, name=None):
    """(a, b) = x^a y^b, a mod p^(n-1), 0 <= b < p; y x y^-1 = x^r, y^p = x^s."""
    N = p ** (n - 1)
    r %= N
    s %= N
    assert pow(r, p, N) == 1 % N and (s * (r - 1)) % N == 0, "data not admissible"

    def mul(u, v):
        a, b = u
        c, d = v
        t = b + d
        a2 = (a + c * pow(r, b, N)) % N
        if t >= p:
            a2 = (a2 + s) % N
            t -= p
        return (a2, t)
    els = [(a, b) for a in range(N) for b in range(p)]
    return Group(els, mul, name or f"ext({p},{n},{r},{s})", check_assoc=p ** n <= 32)


def matmul(X, Y, q):
    k = len(X)
    return tuple(tuple(sum(X[i][t] * Y[t][j] for t in range(k)) % q for j in range(k)) for i in range(k))


def closure(gens, mul, ident):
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
    return els


def matrix_group(gens, q, name):
    k = len(gens[0])
    I = tuple(tuple(1 if i == j else 0 for j in range(k)) for i in range(k))
    mul = lambda X, Y: matmul(X, Y, q)
    return Group(sorted(closure(gens, mul, I), key=repr), mul, name)


def family(n):
    """The four families of order 2^n (two for n = 3), by their data."""
    N = 2 ** (n - 1)
    out = {f"D_{N}": ext(2, n, -1, 0, f"D_{N}"), f"Q_{2 ** n}": ext(2, n, -1, N // 2, f"Q_{2 ** n}")}
    if n >= 4:
        out[f"SD_{2 ** n}"] = ext(2, n, -1 + N // 2, 0, f"SD_{2 ** n}")
        out[f"M_{2 ** n}"] = ext(2, n, 1 + N // 2, 0, f"M_{2 ** n}")
    return out


def Q(n):
    return family(n)[f"Q_{2 ** n}"]


# --- the groups of order 8, 16 and 27 ------------------------------------------------------

C2, C4 = cyclic(2), cyclic(4)
D4, Q8 = family(3)["D_4"], family(3)["Q_8"]
ORDER8 = {"C_8": abelian(8), "C_4 x C_2": abelian(4, 2), "C_2^3": abelian(2, 2, 2), "D_4": D4, "Q_8": Q8}

F4 = family(4)


def c4_by_c4():
    els = [(a, b) for a in range(4) for b in range(4)]
    return Group(els, lambda u, v: ((u[0] + (-1) ** u[1] * v[0]) % 4, (u[1] + v[1]) % 4), "C_4 x| C_4", check_assoc=True)


def c4c2_by_c2():
    """<a, b, c>: a^4 = b^2 = c^2 = e, ab = ba, bc = cb, c a c^-1 = ab.  Elements (i, j, k) = a^i b^j c^k."""
    def mul(u, v):
        i, j, k = u
        i2, j2, k2 = v
        # c^k a^i2 = (ab)^i2 c^k = a^i2 b^i2 c^k when k = 1
        return ((i + i2) % 4, (j + j2 + (i2 if k else 0)) % 2, (k + k2) % 2)
    return Group(list(product(range(4), range(2), range(2))), mul, "(C_4 x C_2) x| C_2", check_assoc=True)


PAULI = tab(matrix_group([((0, 1), (1, 0)), ((1, 0), (0, 4)), ((2, 0), (0, 2))], 5, "C_4 o D_4"))
ORDER16 = {
    "C_16": abelian(16), "C_8 x C_2": abelian(8, 2), "C_4 x C_4": abelian(4, 4), "C_4 x C_2^2": abelian(4, 2, 2),
    "C_2^4": abelian(2, 2, 2, 2), "D_8": F4["D_8"], "Q_16": F4["Q_16"], "SD_16": F4["SD_16"], "M_16": F4["M_16"],
    "C_4 x| C_4": c4_by_c4(), "C_2 x D_4": direct(C2, D4), "C_2 x Q_8": direct(C2, Q8),
    "(C_4 x C_2) x| C_2": c4c2_by_c2(), "C_4 o D_4": PAULI,
}
for G in ORDER16.values():
    assert len(G) == 16, G.name

HEIS3 = tab(matrix_group([((1, 1, 0), (0, 1, 0), (0, 0, 1)), ((1, 0, 0), (0, 1, 1), (0, 0, 1))], 3, "H_3"))
ORDER27 = {"C_27": abelian(27), "C_9 x C_3": abelian(9, 3), "C_3^3": abelian(3, 3, 3), "H_3": HEIS3,
           "M_27": ext(3, 3, 4, 0, "M_27")}
for G in ORDER27.values():
    assert len(G) == 27, G.name


def invariants(G):
    subs = G.subgroups()
    return (G.is_abelian(), G.order_stats(), len(G.centre()),
            tuple(sorted((len(H), G.is_cyclic(H), G.is_abelian(H)) for H in subs)))


for fam in (ORDER8, ORDER16, ORDER27):
    assert len({invariants(G) for G in fam.values()}) == len(fam)     # pairwise non-isomorphic

SMALL = {}
SMALL.update({k: (2, G) for k, G in ORDER8.items()})
SMALL.update({k: (2, G) for k, G in ORDER16.items()})
SMALL.update({k: (3, G) for k, G in ORDER27.items()})
SMALL.update({"C_4": (2, abelian(4)), "V_4": (2, abelian(2, 2)), "C_2": (2, abelian(2)), "C_3": (3, abelian(3)),
              "C_9": (3, abelian(9)), "C_3 x C_3": (3, abelian(3, 3)), "C_5": (5, abelian(5)),
              "C_25": (5, abelian(25)), "C_5 x C_5": (5, abelian(5, 5))})
ORDER81 = {"C_81": abelian(81), "C_27 x C_3": abelian(27, 3), "C_9 x C_9": abelian(9, 9), "C_9 x C_3^2": abelian(9, 3, 3),
           "C_3^4": abelian(3, 3, 3, 3), "M_81": tab(ext(3, 4, 10, 0, "M_81")), "H_3 x C_3": tab(direct(HEIS3, cyclic(3))),
           "M_27 x C_3": tab(direct(ORDER27["M_27"], cyclic(3)))}
ORDER81 = {k: (G if k.startswith(("M_", "H_")) else tab(G)) for k, G in ORDER81.items()}
ORDER32 = {**family(5), "C_32": abelian(32), "C_16 x C_2": abelian(16, 2), "C_2 x Q_16": direct(C2, F4["Q_16"]),
           "C_2 x D_8": direct(C2, F4["D_8"]), "C_4 x Q_8": direct(C4, Q8), "C_4 x C_8": abelian(4, 8)}
BIG = {}
BIG.update({k: (3, G) for k, G in ORDER81.items()})
BIG.update({k: (2, G) for k, G in ORDER32.items()})
BIG.update({k: (2, G) for k, G in family(6).items()})
ALL = {**SMALL, **BIG}


def unique(G, p):
    return G.n_subgroups_of_order_p(p) == 1


def cyclic_or_quaternion(G):
    return G.is_cyclic() or G.is_quaternion()


# --- the pair --------------------------------------------------------------------------------

U = "grp.pgroups.pair-order-8-one-or-several-subgroups-of-order-2"
want = {"C_8": 1, "Q_8": 1, "C_4 x C_2": 3, "D_4": 5, "C_2^3": 7}
for name, G in ORDER8.items():
    assert G.n_subgroups_of_order_p(2) == want[name]
    klein = [H for H in G.subgroups_of_order(4) if not G.is_cyclic(H)]
    assert (len(klein) == 0) == (want[name] == 1)
    assert all(G.is_cyclic(H) for H in G.subgroups() if G.is_abelian(H)) == (want[name] == 1)
assert len([H for H in ORDER8["C_4 x C_2"].subgroups_of_order(4) if not ORDER8["C_4 x C_2"].is_cyclic(H)]) == 1
assert len([H for H in D4.subgroups_of_order(4) if not D4.is_cyclic(H)]) == 2
assert sorted(len(H) for H in ORDER8["C_8"].subgroups()) == [1, 2, 4, 8]
assert sorted(len(H) for H in Q8.subgroups()) == [1, 2, 4, 4, 4, 8]
assert Q8.order_stats() == ((1, 1), (2, 1), (4, 6)) and D4.order_stats() == ((1, 1), (2, 5), (4, 2))
ok(U, "subgroups of order 2: C_8 1, Q_8 1, C_4 x C_2 3, D_4 5, C_2^3 7; the groups with one are those with no "
      "Klein subgroup and those whose abelian subgroups are all cyclic; C_4 x C_2 has 1 Klein subgroup and D_4 has 2")

# --- the theorem on abelian groups -------------------------------------------------------------

U = "grp.pgroups.abelian-unique-subgroup-of-order-p"
ABELIAN = [(2, ns) for ns in [(2,), (4,), (2, 2), (8,), (4, 2), (2, 2, 2), (16,), (8, 2), (4, 4), (4, 2, 2), (2, 2, 2, 2),
                              (32,), (16, 2), (8, 4), (8, 2, 2), (4, 4, 2), (64,), (8, 8), (16, 4)]] + \
          [(3, ns) for ns in [(3,), (9,), (3, 3), (27,), (9, 3), (3, 3, 3), (81,), (27, 3), (9, 9)]] + \
          [(5, ns) for ns in [(5,), (25,), (5, 5), (125,), (25, 5)]]
for p, ns in ABELIAN:
    A = abelian(*ns)
    n_p = len(A.elements_of_order(p)) // (p - 1)
    assert (n_p == 1) == A.is_cyclic() == (len(ns) == 1)
    assert n_p == (p ** len(ns) - 1) // (p - 1)
    if n_p == 1:                                           # the count of Proof B: at most p^k solutions of x^(p^k) = e
        k = 0
        while p ** k <= len(A):
            assert sum(1 for a in A.elements if p ** k % A.order(a) == 0) == p ** k
            k += 1
    # the p-th power map: kernel and image
    ker = [a for a in A.elements if A.power(a, p) == A.e] if True else None
    img = {A.power(a, p) for a in A.elements}
    assert len(ker) * len(img) == len(A)
instances(U, f"{len(ABELIAN)} abelian groups of orders up to 125 (p = 2, 3, 5): one subgroup of order p exactly when cyclic; "
             "kernel times image of the p-th power map is the order; in the cyclic ones x^(p^k) = e has p^k solutions")

# --- the lemma on a cyclic subgroup of index p --------------------------------------------------

U = "grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup"
tested = 0
for p, n in [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3), (3, 4), (5, 2), (5, 3)]:
    N = p ** (n - 1)
    for r in range(N):
        if pow(r, p, N) != 1 % N:
            continue
        for s in range(N):
            if (s * (r - 1)) % N:
                continue
            G = ext(p, n, r, s)
            single = len(G.elements_of_order(p)) == p - 1
            is_q = p == 2 and n >= 3 and r == N - 1 and s == N // 2
            assert G.is_quaternion() == is_q
            assert single == (G.is_cyclic() or is_q), (p, n, r, s)
            tested += 1
instances(U, f"all {tested} admissible data (r, s) at orders 4, 8, 16, 32, 64, 9, 27, 81, 25, 125: the group has one "
             "subgroup of order p exactly when it is cyclic or has the quaternion data (-1, 2^(n-2))")

# --- the main theorem, and the equivalences ----------------------------------------------------

U = "grp.pgroups.unique-subgroup-of-order-p"
for name, (p, G) in ALL.items():
    assert unique(G, p) == cyclic_or_quaternion(G), name
    if p % 2:
        assert unique(G, p) == G.is_cyclic(), name
for n in (3, 4, 5, 6):
    assert unique(Q(n), 2) and not Q(n).is_cyclic() and not Q(n).is_abelian()
instances(U, f"{len(ALL)} groups (all of order 8, 16 and 27, some of orders 2 to 81): one subgroup of order p exactly "
             "when cyclic or generalised quaternion; Q_8, Q_16, Q_32, Q_64 have one involution and are not cyclic")

U = "grp.pgroups.unique-subgroup-of-order-p.proof-maximal-normal-abelian-subgroup"
# For p = 2: in U(2^m), a subgroup of order at least 4 contains 1 + 2^(m-1); squares of units are 1 mod 8.
for m in range(3, 9):
    N = 2 ** m
    units = [a for a in range(N) if a % 2]
    assert all(a * a % 8 == 1 for a in units)
    sq_roots = [a for a in units if a * a % N == 1]
    assert sorted(sq_roots) == sorted({1, N - 1, 1 + N // 2, N // 2 - 1})
    # every subgroup of order >= 4, generated by one or two units, contains 1 + 2^(m-1)
    def gen_units(gs):
        return closure(gs, lambda a, b: a * b % N, 1)
    subs = {frozenset(gen_units([a, b])) for a in units for b in units}
    assert all((1 + N // 2) in H for H in subs if len(H) >= 4)
    # an outside element acting by 1 + 2^(m-1) can be corrected to an involution
    r = 1 + N // 2
    for s in range(N):
        if (s * (r - 1)) % N == 0:
            assert s % 2 == 0
            assert any((c * (1 + r) + s) % N == 0 for c in range(N))
# maximal normal abelian subgroups of the groups with one subgroup of order p are cyclic of index at most 2
for name, (p, G) in ALL.items():
    if not unique(G, p):
        continue
    normal_abelian = [H for H in G.subgroups() if G.is_abelian(H) and G.is_normal(H)]
    maximal = [H for H in normal_abelian if not any(H < K for K in normal_abelian)]
    for A in maximal:
        assert G.is_cyclic(A) and len(G) // len(A) in (1, 2), name
        assert all(any(G.mul(g, a) != G.mul(a, g) for a in A) for g in G.elements if g not in A)   # C_G(A) = A
instances(U, "units modulo 2^m, 3 <= m <= 8: odd squares are 1 mod 8, the square roots of 1 are the four listed, every "
             "subgroup of order >= 4 (two generators) contains 1 + 2^(m-1), and data (1 + 2^(m-1), s) always gives an "
             "outside involution; in every test group with one subgroup of order p each maximal normal abelian subgroup "
             "is cyclic, self-centralising and of index 1 or 2")

U = "grp.pgroups.every-abelian-subgroup-cyclic"
for name, (p, G) in SMALL.items():
    subs = G.subgroups()
    a = unique(G, p)
    b = all(G.is_cyclic(H) for H in subs if G.is_abelian(H))
    c = not any(G.is_elementary_rank_two(H, p) for H in subs)
    d = all(G.is_cyclic(H) for H in subs if len(H) == p * p)
    assert a == b == c == d, name
    # a second subgroup of order p, with a central one, generates C_p x C_p
    Z = G.centre()
    for P0 in [H for H in subs if len(H) == p and H <= Z]:
        for P in [H for H in subs if len(H) == p and H != P0]:
            assert G.is_elementary_rank_two(G.gen(list(P0) + list(P)), p)
T = Group([0], lambda a, b: 0, "trivial")
assert len(T.subgroups()) == 1 and T.is_cyclic()
instances(U, f"{len(SMALL)} groups of order at most 27 (all of order 8, 16, 27): the four conditions agree, and a "
             "central subgroup of order p with any other subgroup of order p generates C_p x C_p")

# --- odd p: a normal C_p x C_p -------------------------------------------------------------------

U = "grp.pgroups.odd-non-cyclic-has-normal-rank-two"
ODD = {k: v for k, v in ALL.items() if v[0] % 2}
count = 0
for name, (p, G) in ODD.items():
    normal_rank_two = [H for H in G.subgroups_of_order(p * p) if G.is_elementary_rank_two(H, p) and G.is_normal(H)]
    assert bool(normal_rank_two) == (not G.is_cyclic()), name
    if not G.is_cyclic():
        count += 1
        n_p = G.n_subgroups_of_order_p(p)
        assert n_p >= p + 1 and n_p % p == 1, name
for name in ("H_3", "M_27"):
    G = ORDER27[name]
    K = [g for g in G.elements if G.power(g, 3) == G.e]
    assert G.gen(K) == frozenset(K) and len(K) in (9, 27)
assert len([g for g in ORDER27["H_3"].elements if ORDER27["H_3"].order(g) <= 3]) == 27
assert len([g for g in ORDER27["M_27"].elements if ORDER27["M_27"].order(g) <= 3]) == 9
instances(U, f"{count} non-cyclic groups of order 9, 25, 27, 81: each has a normal C_p x C_p and at least p + 1 "
             "subgroups of order p; the cyclic ones have none; in H_3 and M_27 the elements with g^3 = e form a "
             "subgroup, of order 27 and 9")

U = "grp.pgroups.eg-order-27-subgroups-of-order-3"
want = {"C_27": 1, "C_9 x C_3": 4, "M_27": 4, "C_3^3": 13, "H_3": 13}
for name, G in ORDER27.items():
    assert G.n_subgroups_of_order_p(3) == want[name]
    assert want[name] % 3 == 1
assert ORDER27["M_27"].order_stats() == ORDER27["C_9 x C_3"].order_stats() == ((1, 1), (3, 8), (9, 18))
M27 = ORDER27["M_27"]
V = frozenset(g for g in M27.elements if M27.order(g) <= 3)
assert M27.is_elementary_rank_two(V, 3) and M27.is_normal(V)
H3 = ORDER27["H_3"]
assert len([H for H in H3.subgroups_of_order(9) if H3.is_normal(H) and H3.is_elementary_rank_two(H, 3)]) == 4
assert len(H3.subgroups_of_order(9)) == 4
ok(U, "subgroups of order 3: C_27 1, C_9 x C_3 4, M_27 4, C_3^3 13, H_3 13; in M_27 the elements of order at most 3 "
      "form a normal C_3 x C_3; H_3 has 4 subgroups of order 9, all normal and elementary abelian")

# --- the generalised quaternion groups -----------------------------------------------------------

U = "grp.pgroups.generalised-quaternion-properties"
for n in (3, 4, 5, 6):
    G = Q(n)
    N = 2 ** (n - 1)
    x, y, z = (1, 0), (0, 1), (N // 2, 0)
    X = G.gen([x])
    assert G.order(x) == N and G.conj(y, x) == G.inv(x) and G.mul(y, y) == z
    assert all(G.mul(g, g) == z and G.order(g) == 4 for g in G.elements if g not in X)       # part 1
    assert G.elements_of_order(2) == [z]
    assert all(z in H for H in G.subgroups() if len(H) > 1)
    assert G.centre() == frozenset([G.e, z])                                                  # part 2
    Gbar, coset = quotient(G, G.centre(), "Q/Z")
    xb, yb = coset[x], coset[y]
    assert len(Gbar) == 2 ** (n - 1) and Gbar.order(xb) == N // 2 and Gbar.order(yb) == 2
    assert Gbar.conj(yb, xb) == Gbar.inv(xb) and yb not in Gbar.gen([xb])
    if n == 3:
        assert all(Gbar.order(g) <= 2 for g in Gbar.elements) and len(Gbar) == 4               # V_4
    else:
        assert Gbar.is_dihedral()
    subs = G.subgroups()                                                                       # part 3
    for H in subs:
        assert G.is_cyclic(H) or G.is_quaternion(H)
        assert (H <= X) == G.is_cyclic(H) or len(H) == 4
    assert all(G.is_cyclic(H) for H in subs if len(H) == 4)
    for k in range(2, n):                                                                      # part 4
        of_order = [H for H in subs if len(H) == 2 ** k]
        assert len(of_order) == 2 ** (n - k) + 1
        assert sum(1 for H in of_order if H <= X) == 1
        if k >= 3:
            assert sum(1 for H in of_order if G.is_quaternion(H)) == 2 ** (n - k)
    assert len(subs) == 2 ** (n - 1) + n - 1
    assert all(len([H for H in subs if len(H) == 2 ** k]) % 2 == 1 for k in range(n + 1))
    normal = [H for H in subs if G.is_normal(H)]                                               # part 5
    inside = [H for H in normal if H <= X]
    assert len(inside) == n and len(normal) == n + 3
    assert sorted(len(H) for H in normal if not H <= X) == [2 ** (n - 1), 2 ** (n - 1), 2 ** n]
    for H in normal:
        if len(H) == 1:
            continue
        Qt, _ = quotient(G, H, "Q/N")
        m = len(Qt)
        assert m <= 2 or (m == 4 and all(Qt.order(g) <= 2 for g in Qt.elements)) or Qt.is_dihedral()
        assert not Qt.is_quaternion() and (m <= 2 or not Qt.is_cyclic())
instances(U, "Q_8, Q_16, Q_32, Q_64: outside elements have square z and order 4; one involution, in every non-trivial "
             "subgroup; centre {e, z}; Q/Z is V_4 (n = 3) or dihedral; every subgroup cyclic or quaternion; 2^(n-k) + 1 "
             "subgroups of order 2^k for 2 <= k < n and 2^(n-1) + n - 1 in all; n + 3 normal subgroups; proper quotients "
             "of order <= 2, V_4 or dihedral")

U = "grp.pgroups.eg-subgroups-of-q8-and-q16"
G = Q(3)
assert sorted((len(H), G.is_cyclic(H)) for H in G.subgroups()) == [(1, True), (2, True), (4, True), (4, True), (4, True), (8, False)]
G = Q(4)
subs = G.subgroups()
assert len(subs) == 11
assert sorted(len(H) for H in subs) == [1, 2, 4, 4, 4, 4, 4, 8, 8, 8, 16]
assert sum(1 for H in subs if len(H) == 8 and G.is_cyclic(H)) == 1
assert sum(1 for H in subs if len(H) == 8 and G.is_quaternion(H)) == 2
assert {H for H in subs if len(H) == 8 and G.is_quaternion(H)} == {G.gen([(2, 0), (0, 1)]), G.gen([(2, 0), (1, 1)])}
order4 = {H for H in subs if len(H) == 4}
assert order4 == {G.gen([(2, 0)])} | {G.gen([(c, 1)]) for c in range(4)}
assert G.gen([(0, 1)]) == frozenset([(0, 0), (0, 1), (4, 0), (4, 1)])
assert G.order_stats() == ((1, 1), (2, 1), (4, 10), (8, 4))
assert sum(1 for H in subs if G.is_normal(H)) == 7
assert sorted(len(H) for H in subs if not G.is_normal(H)) == [4, 4, 4, 4]
ok(U, "Q_8 has 6 subgroups (orders 1, 2, 4, 4, 4, 8), the proper ones cyclic; Q_16 has 11: orders 1, 2, five of order "
      "4 (all cyclic), three of order 8 (<x> and two Q_8), and 16; the four subgroups <x^c y> are the ones not normal")

# quaternions with coordinates u + v sqrt(2), u and v rational
def r2mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def r2add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def r2neg(a):
    return (-a[0], -a[1])


def qmul(a, b):
    a1, b1, c1, d1 = a
    a2, b2, c2, d2 = b
    m, ad, ng = r2mul, r2add, r2neg
    return (ad(m(a1, a2), ng(m(b1, b2)), ng(m(c1, c2)), ng(m(d1, d2))),
            ad(m(a1, b2), m(b1, a2), m(c1, d2), ng(m(d1, c2))),
            ad(m(a1, c2), ng(m(b1, d2)), m(c1, a2), m(d1, b2)),
            ad(m(a1, d2), m(b1, c2), ng(m(c1, b2)), m(d1, a2)))


U = "grp.pgroups.eg-finite-2-subgroups-of-the-quaternions"
O, I1, H2 = (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1, 2))
one, qi, qj = (I1, O, O, O), (O, I1, O, O), (O, O, I1, O)
zeta = (H2, H2, O, O)                       # (1 + i)/sqrt 2 = (sqrt 2 / 2)(1 + i)
minus_one = (r2neg(I1), O, O, O)
els = closure([zeta, qj], qmul, one)
HQ16 = Group(sorted(els), qmul, "<zeta, j> in the quaternions", check_assoc=False)
assert len(HQ16) == 16 and HQ16.order(zeta) == 8 and HQ16.power(zeta, 4) == minus_one
assert qmul(qj, qj) == minus_one and HQ16.conj(qj, zeta) == HQ16.inv(zeta) and qj not in HQ16.gen([zeta])
assert HQ16.is_quaternion() and HQ16.elements_of_order(2) == [minus_one]
HQ8 = Group(sorted(closure([qi, qj], qmul, one)), qmul, "<i, j>")
assert len(HQ8) == 8 and HQ8.is_quaternion() and HQ8.elements_of_order(2) == [minus_one]
assert len(closure([zeta], qmul, one)) == 8
# an isomorphism with the model: x^a y^b -> zeta^a j^b
G = Q(4)
f = {(a, b): qmul(HQ16.power(zeta, a), HQ16.power(qj, b)) for (a, b) in G.elements}
assert len(set(f.values())) == 16 and all(f[G.mul(u, v)] == qmul(f[u], f[v]) for u in G.elements for v in G.elements)
instances(U, "in the quaternions over Q(sqrt 2): zeta = (1 + i)/sqrt 2 has order 8, j zeta j^-1 = zeta^-1, j^2 = zeta^4 = -1, "
             "<zeta, j> has order 16, one involution, and x^a y^b -> zeta^a j^b is an isomorphism from Q_16; <i, j> is Q_8")

U = "grp.pgroups.eg-sd16-and-m16-are-not-on-the-list"
SD, M = F4["SD_16"], F4["M_16"]
assert len(SD.elements_of_order(2)) == 5 and len(M.elements_of_order(2)) == 3
assert sorted(SD.elements_of_order(2)) == sorted([(4, 0)] + [(c, 1) for c in (0, 2, 4, 6)])
assert sorted(M.elements_of_order(2)) == sorted([(4, 0), (0, 1), (4, 1)])
assert SD.gen([(4, 0), (0, 1)]) == frozenset([(0, 0), (4, 0), (0, 1), (4, 1)])
assert not SD.is_normal(SD.gen([(4, 0), (0, 1)]))
VM = M.gen([(4, 0), (0, 1)])
assert len(VM) == 4 and M.is_normal(VM) and not M.is_cyclic(VM)
assert sum(1 for H in SD.subgroups_of_order(8) if SD.is_quaternion(H)) == 1
ok(U, "SD_16 has the 5 involutions z, x^c y (c even) and M_16 the 3 involutions z, y, zy; each contains the Klein "
      "subgroup <z, y>, normal in M_16 and not in SD_16; SD_16 contains one Q_8")

# --- false statements ------------------------------------------------------------------------------

U = "grp.pgroups.false-unique-involution-cyclic"
assert len(Q8.elements_of_order(2)) == 1 and not Q8.is_cyclic() and max(Q8.order(g) for g in Q8.elements) == 4
assert not Q8.is_abelian()
assert [name for name, G in ORDER8.items() if len(G.elements_of_order(2)) == 1] == ["C_8", "Q_8"]
assert all(len(G.elements_of_order(2)) == 1 and G.is_cyclic() for G in (abelian(2), abelian(4)))
assert len(abelian(2, 2).elements_of_order(2)) == 3
ok(U, "Q_8 has one involution, is not abelian and has no element of order 8; no smaller 2-group is a witness")

U = "grp.pgroups.false-unique-involution-q8-or-cyclic"
G = Q(4)
assert len(G.elements_of_order(2)) == 1 and not G.is_cyclic() and len(G) == 16
assert [name for name, H in ORDER16.items() if len(H.elements_of_order(2)) == 1] == ["C_16", "Q_16"]
ok(U, "Q_16 has one involution and order 16; among the 14 groups of order 16 only C_16 and Q_16 have one")

U = "grp.pgroups.false-non-cyclic-has-normal-klein"


def klein_subgroups(G):
    return [H for H in G.subgroups_of_order(4) if not G.is_cyclic(H)]


assert klein_subgroups(Q8) == []
D8 = F4["D_8"]
assert len(klein_subgroups(D8)) == 4 and not any(D8.is_normal(H) for H in klein_subgroups(D8))
assert len(klein_subgroups(SD)) == 2 and not any(SD.is_normal(H) for H in klein_subgroups(SD))
assert len(klein_subgroups(D4)) == 2 and all(D4.is_normal(H) for H in klein_subgroups(D4))
assert D8.conj((1, 0), (0, 1)) == (2, 1)
ok(U, "Q_8 has no Klein subgroup; D_8 has 4 and SD_16 has 2, none normal; D_4 has 2, both normal")

U = "grp.pgroups.false-unique-subgroups-of-prime-order-cyclic"
els = [(a, b) for a in range(3) for b in range(4)]
DIC3 = Group(els, lambda u, v: ((u[0] + (-1) ** u[1] * v[0]) % 3, (u[1] + v[1]) % 4), "C_3 x| C_4", check_assoc=True)
assert len(DIC3) == 12 and not DIC3.is_abelian()
assert DIC3.elements_of_order(2) == [(0, 2)] and sorted(DIC3.elements_of_order(3)) == [(1, 0), (2, 0)]
assert len(DIC3.subgroups_of_order(2)) == 1 and len(DIC3.subgroups_of_order(3)) == 1
assert DIC3.order_stats() == ((1, 1), (2, 1), (3, 2), (4, 6), (6, 2))
assert all(DIC3.is_cyclic(H) for H in DIC3.subgroups() if len(H) in (3, 4))
assert len(DIC3.subgroups_of_order(4)) == 3
# no non-abelian group of smaller order that is not a p-group has the property: S_3 and D_5 (orders 6, 10)
def dihedral(m):
    els = [(a, b) for a in range(m) for b in range(2)]
    return Group(els, lambda u, v: ((u[0] + (-1) ** u[1] * v[0]) % m, (u[1] + v[1]) % 2), f"D_{m}")
assert len(dihedral(3).elements_of_order(2)) == 3 and len(dihedral(5).elements_of_order(2)) == 5
ok(U, "C_3 x| C_4 has order 12, is not abelian, has one involution b^2, two elements of order 3, six of order 4, two "
      "of order 6, and cyclic Sylow subgroups; S_3 and D_5 have 3 and 5 involutions")

# --- exercises ---------------------------------------------------------------------------------------

U = "x.grp.pgroups.unique-subgroup-of-order-p.01"
F5 = family(5)
want = {"C_32": 1, "C_16 x C_2": 3, "D_16": 17, "Q_32": 1, "SD_32": 9, "M_32": 3}
for name, k in want.items():
    assert ORDER32[name].n_subgroups_of_order_p(2) == k
want = {"C_27": 1, "C_9 x C_3": 4, "M_27": 4, "H_3": 13}
for name, k in want.items():
    assert ORDER27[name].n_subgroups_of_order_p(3) == k
ok(U, "subgroups of order 2 at order 32: C_32 1, C_16 x C_2 3, D_16 17, Q_32 1, SD_32 9, M_32 3; of order 3 at order "
      "27: C_27 1, C_9 x C_3 4, M_27 4, H_3 13")

U = "x.grp.pgroups.unique-subgroup-of-order-p.02"
G = Q(5)
subs = G.subgroups()
by_order = {k: [H for H in subs if len(H) == k] for k in (1, 2, 4, 8, 16, 32)}
assert [len(by_order[k]) for k in (1, 2, 4, 8, 16, 32)] == [1, 1, 9, 5, 3, 1] and len(subs) == 20
assert sum(1 for H in by_order[8] if G.is_quaternion(H)) == 4 and sum(1 for H in by_order[16] if G.is_quaternion(H)) == 2
assert all(G.is_cyclic(H) for H in by_order[4])
assert G.order_stats() == ((1, 1), (2, 1), (4, 18), (8, 4), (16, 8))
ok(U, "Q_32: elements of order 1, 2, 4, 8, 16 number 1, 1, 18, 4, 8; subgroups of order 1, 2, 4, 8, 16, 32 number "
      "1, 1, 9, 5, 3, 1 (20 in all), with 4 copies of Q_8 and 2 of Q_16")

U = "x.grp.pgroups.unique-subgroup-of-order-p.03"
assert unique(Q8, 2) and not Q8.is_cyclic()                                             # (a)
for name, (p, G) in SMALL.items():                                                       # (b)
    n_max = len(G.subgroups_of_order(len(G) // p))
    assert (n_max == 1) == (G.is_cyclic() and len(G) > 1) or len(G) == 1, name
    cz = G.is_cyclic(G.centre())                                                         # (c), (d)
    central_p = all(g in G.centre() for g in G.elements_of_order(p))
    assert unique(G, p) == (cz and central_p), name
assert D4.is_cyclic(D4.centre()) and len(D4.elements_of_order(2)) == 5
M16 = F4["M_16"]
assert M16.is_cyclic(M16.centre()) and len(M16.centre()) == 4 and len(M16.elements_of_order(2)) == 3
assert any(g not in M16.centre() for g in M16.elements_of_order(2))
assert all(g in abelian(2, 2).centre() for g in abelian(2, 2).elements_of_order(2))
for name, (p, G) in SMALL.items():                                                       # (e), subgroups
    if unique(G, p):
        assert all(len([K for K in G.subgroups_of_order(p) if K <= H]) == 1 for H in G.subgroups() if len(H) > 1), name
QZ, _ = quotient(Q8, Q8.centre(), "Q_8/Z")                                                        # (e), quotients
assert len(QZ) == 4 and len(QZ.elements_of_order(2)) == 3
ok(U, "(a) Q_8; (b) one subgroup of index p exactly when cyclic, on the groups of order at most 27; (c), (d) one "
      "subgroup of order p exactly when the centre is cyclic and holds every element of order p; D_4 and M_16 have "
      "cyclic centre and 5 and 3 involutions; V_4 has all involutions central; (e) holds for subgroups on the groups of "
      "order at most 27, and Q_8/Z(Q_8) is V_4, with 3 involutions")

U = "x.grp.pgroups.unique-subgroup-of-order-p.05"
for name, (p, G) in SMALL.items():
    n_p = G.n_subgroups_of_order_p(p)
    assert n_p % p == 1
    if not cyclic_or_quaternion(G):
        assert n_p >= p + 1, name
assert ORDER8["C_4 x C_2"].n_subgroups_of_order_p(2) == 3 and abelian(3, 3).n_subgroups_of_order_p(3) == 4
ok(U, "on the groups of order at most 27: the number of subgroups of order p is 1 mod p, and at least p + 1 unless "
      "the group is cyclic or quaternion; the bound is attained by C_4 x C_2 and C_3 x C_3")

U = "x.grp.pgroups.unique-subgroup-of-order-p.06"
inv = {name: len(G.elements_of_order(2)) for name, G in ORDER16.items()}
assert inv == {"C_16": 1, "C_8 x C_2": 3, "C_4 x C_4": 3, "C_4 x C_2^2": 7, "C_2^4": 15, "D_8": 9, "Q_16": 1, "SD_16": 5,
               "M_16": 3, "C_4 x| C_4": 3, "C_2 x D_4": 11, "C_2 x Q_8": 3, "(C_4 x C_2) x| C_2": 7, "C_4 o D_4": 7}
three = sorted(name for name, k in inv.items() if k == 3)
assert three == sorted(["C_8 x C_2", "C_4 x C_4", "M_16", "C_4 x| C_4", "C_2 x Q_8"])
sig = {name: (ORDER16[name].is_abelian(), ORDER16[name].order_stats(), len(ORDER16[name].centre()),
              len({ORDER16[name].mul(g, g) for g in ORDER16[name].elements})) for name in three}
assert sig["C_8 x C_2"] == (True, ((1, 1), (2, 3), (4, 4), (8, 8)), 16, 4)
assert sig["C_4 x C_4"] == (True, ((1, 1), (2, 3), (4, 12)), 16, 4)
assert sig["M_16"] == (False, ((1, 1), (2, 3), (4, 4), (8, 8)), 4, 4)
assert sig["C_4 x| C_4"] == (False, ((1, 1), (2, 3), (4, 12)), 4, 3)
assert sig["C_2 x Q_8"] == (False, ((1, 1), (2, 3), (4, 12)), 4, 2)
assert len(set(sig.values())) == 5
ok(U, "involutions in the 14 groups of order 16 (pairwise distinguished by invariants): one in C_16 and Q_16; three "
      "in C_8 x C_2, C_4 x C_4, M_16, C_4 x| C_4, C_2 x Q_8, told apart by commutativity, element orders and the number of squares. "
      "That the 14 are all the groups of order 16 is not checked")

U = "x.grp.pgroups.unique-subgroup-of-order-p.07"
assert not any(D8.is_normal(H) for H in klein_subgroups(D8)) and not D8.is_cyclic() and not D8.is_quaternion()
C3Q8 = direct(cyclic(3), Q8)
assert len(C3Q8) == 24 and not C3Q8.is_abelian() and len(C3Q8.elements_of_order(2)) == 1 and len(C3Q8.elements_of_order(3)) == 2
assert all(not G.is_cyclic() and G.n_subgroups_of_order_p(3) > 1 for name, G in ORDER27.items() if name != "C_27")
ok(U, "(a) D_8 (and SD_16) has no normal Klein subgroup; (b) no non-cyclic group of order 27 has one subgroup of "
      "order 3; (c) C_3 x Q_8 has order 24, one involution and one subgroup of order 3")

U = "x.grp.pgroups.unique-subgroup-of-order-p.08"
E = D4
K = [g for g in E.elements if E.mul(g, g) == E.e]
assert len(K) == 6 and E.gen(K) == E.set
K = [g for g in Q8.elements if Q8.mul(g, g) == Q8.e]
assert len(K) == 2
ok(U, "in D_4 the six solutions of g^2 = e are not a subgroup (they generate D_4); in Q_8 there are two")

U = "x.grp.pgroups.unique-subgroup-of-order-p.10"
for name, (p, G) in SMALL.items():
    meet = all(len(H & K) > 1 for H in G.subgroups() for K in G.subgroups() if len(H) > 1 and len(K) > 1)
    assert meet == unique(G, p), name
    if unique(G, p) and len(G) > p:
        # no decomposition as a product HK = G of proper subgroups with trivial intersection
        assert not any(len(H & K) == 1 and len(H) * len(K) == len(G)
                       for H in G.subgroups() for K in G.subgroups() if 1 < len(H) < len(G))
instances(U, "on the groups of order at most 27: any two non-trivial subgroups meet non-trivially exactly when there is "
             "one subgroup of order p, and then no two proper subgroups H, K have H cap K trivial and |H||K| = |G|")

U = "x.grp.pgroups.unique-subgroup-of-order-p.11"
for name, (p, G) in SMALL.items():
    core_free = [H for H in G.subgroups() if len(H) > 1 and not any(len(N) > 1 and N <= H and G.is_normal(N) for N in G.subgroups())]
    if unique(G, p):
        assert core_free == [], name
assert any(len(H) == 2 and not D4.is_normal(H) for H in D4.subgroups())
instances(U, "in each test group with one subgroup of order p every non-trivial subgroup contains a non-trivial normal "
             "subgroup, so a faithful transitive action is regular; D_4 has a core-free subgroup of order 2 (4 points)")

U = "x.grp.pgroups.unique-subgroup-of-order-p.12"
# GL_2(F_5): every Klein subgroup has a non-identity element fixing a non-zero vector; Q_8 in SL_2(F_3) has none
GL25 = matrix_group([((2, 0), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (1, 0))], 5, "GL_2(F_5)")
assert len(GL25) == 480
I2 = ((1, 0), (0, 1))
vecs5 = [(a, b) for a in range(5) for b in range(5) if (a, b) != (0, 0)]


def fixes(g, v, q):
    return ((g[0][0] * v[0] + g[0][1] * v[1]) % q, (g[1][0] * v[0] + g[1][1] * v[1]) % q) == v


invs = GL25.elements_of_order(2)
kleins = {frozenset([I2, a, b, GL25.mul(a, b)]) for a in invs for b in invs if a != b and GL25.mul(a, b) == GL25.mul(b, a)}
assert kleins and all(any(fixes(g, v, 5) for g in V if g != I2 for v in vecs5) for V in kleins)
for V in list(kleins)[:10]:                           # the identity of the solution: the sum over the 3 subgroups
    a, b, c = [g for g in V if g != I2]
    for v in vecs5:
        tot = [0, 0]
        for P in ((I2, a), (I2, b), (I2, c)):
            for g in P:
                tot[0] += g[0][0] * v[0] + g[0][1] * v[1]
                tot[1] += g[1][0] * v[0] + g[1][1] * v[1]
        full = [sum(g[0][0] * v[0] + g[0][1] * v[1] for g in V), sum(g[1][0] * v[0] + g[1][1] * v[1] for g in V)]
        assert [(t - f) % 5 for t, f in zip(tot, full)] == [2 * v[0] % 5, 2 * v[1] % 5]
SL23 = matrix_group([((1, 1), (0, 1)), ((1, 0), (1, 1))], 3, "SL_2(F_3)")
assert len(SL23) == 24
vecs3 = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
Q8m = frozenset(g for g in SL23.elements if SL23.order(g) in (1, 2, 4))
assert len(Q8m) == 8 and SL23.is_quaternion(Q8m)
assert not any(fixes(g, v, 3) for g in Q8m if g != I2 for v in vecs3)
ok(U, "every Klein subgroup of GL_2(F_5) has a non-identity element with a non-zero fixed vector, and the sum over "
      "its three subgroups of order 2 exceeds the sum over the group by 2v; Q_8 in SL_2(F_3) acts on F_3^2 with no "
      "such element")

U = "x.grp.pgroups.unique-subgroup-of-order-p.13"
want = {3: 8, 5: 8, 7: 16}
for q in (3, 5, 7):
    S = matrix_group([((1, 1), (0, 1)), ((1, 0), (1, 1))], q, f"SL_2(F_{q})")
    assert len(S) == q * (q * q - 1)
    minus = ((q - 1, 0), (0, q - 1))
    assert S.elements_of_order(2) == [minus]
    two_part = 1
    while len(S) % (2 * two_part) == 0:
        two_part *= 2
    assert two_part == want[q]
    two_elements = [g for g in S.elements if two_part % S.order(g) == 0]
    top = max(S.order(g) for g in two_elements)
    assert top == two_part // 2
    assert all((q - 1) % S.order(g) == 0 or (q + 1) % S.order(g) == 0 for g in two_elements)
    a = next(g for g in two_elements if S.order(g) == top)
    b = next(g for g in two_elements if S.conj(g, a) == S.inv(a) and g not in S.gen([a]))
    P = S.gen([a, b])
    assert len(P) == two_part and S.is_quaternion(P)
    al, be = {3: (1, 1), 5: (2, 0), 7: (2, 3)}[q]        # the explicit Q_8 of the solution
    assert (al * al + be * be + 1) % q == 0
    a0, b0 = ((al, be), (be, (-al) % q)), ((0, q - 1), (1, 0))
    assert a0 in S.elements and b0 in S.elements
    assert S.mul(a0, a0) == minus and S.mul(b0, b0) == minus and S.conj(b0, a0) == S.inv(a0) != a0
    E8 = S.gen([a0, b0])
    assert len(E8) == 8 and S.is_quaternion(E8)
ok(U, "SL_2(F_p), p = 3, 5, 7: orders 24, 120, 336; the only involution is -I; 2-elements have order dividing p - 1 "
      "or p + 1, at most half the 2-part of the order; a Sylow 2-subgroup is Q_8, Q_8, Q_16; the matrices a, b of the solution generate a Q_8")

U = "x.grp.pgroups.unique-subgroup-of-order-p.14"
for name, (p, G) in ALL.items():
    n = 0
    while p ** n < len(G):
        n += 1
    for k in range(1, n):
        single = len(G.subgroups_of_order(p ** k)) == 1
        if k >= 2:
            assert single == G.is_cyclic(), (name, k)
        else:
            assert single == cyclic_or_quaternion(G), (name, k)
instances(U, f"{len(ALL)} groups of order up to 81: exactly one subgroup of order p^k with 1 < k < n only in cyclic "
             "groups; with k = 1 in cyclic and quaternion groups")

U = "x.grp.pgroups.unique-subgroup-of-order-p.15"
TWO = {k: G for k, (p, G) in ALL.items() if p == 2}
for name, G in TWO.items():
    no_normal_klein = not any(G.is_normal(H) for H in klein_subgroups(G))
    all_normal_abelian_cyclic = all(G.is_cyclic(H) for H in G.subgroups() if G.is_abelian(H) and G.is_normal(H))
    assert no_normal_klein == all_normal_abelian_cyclic, name
    on_list = G.is_cyclic() or G.is_quaternion() or (len(G) >= 16 and (name.startswith("D_") or name.startswith("SD_")))
    assert no_normal_klein == on_list, name
for n in (4, 5, 6):                                    # every admissible datum, to catch groups under other names
    N = 2 ** (n - 1)
    for r in range(1, N, 2):
        if r * r % N != 1:
            continue
        for s in range(N):
            if (s * (r - 1)) % N:
                continue
            G = ext(2, n, r, s)
            nk = not any(G.is_normal(H) for H in klein_subgroups(G))
            assert nk == (G.is_cyclic() or r in (N - 1, N // 2 - 1)), (n, r, s)
for n in (4, 5):
    Mn = family(n)[f"M_{2 ** n}"]
    K = frozenset(g for g in Mn.elements if Mn.mul(g, g) == Mn.e)
    assert len(K) == 4 and Mn.gen(K) == K and Mn.is_normal(K)
instances(U, f"{len(TWO)} 2-groups (all of order 8 and 16, some of order 32 and 64) and every group of order 16, 32, 64 "
             "with a cyclic subgroup of index 2: no normal Klein subgroup exactly for the cyclic, quaternion, dihedral "
             "(order >= 16) and semidihedral groups; the same groups are those whose normal abelian subgroups are cyclic")

U = "x.grp.pgroups.unique-subgroup-of-order-p.16"
for q, d in [(3, 2), (5, 4), (7, 2), (17, 16), (97, 32)]:        # d = the 2-part of q - 1
    units = list(range(1, q))
    two = [a for a in units if pow(a, d, q) == 1]
    assert len(two) == d and any(pow(a, d // 2, q) != 1 for a in two)      # an element of order d: cyclic
    for k in range(0, 6):
        assert sum(1 for a in units if pow(a, 2 ** k, q) == 1) <= 2 ** k
assert len([g for g in HQ16.elements if HQ16.power(g, 4) == one]) == 12
assert len([g for g in HQ8.elements if HQ8.power(g, 4) == one]) == 8
assert sorted(g for g in HQ16.elements if qmul(g, g) == one) == sorted([one, minus_one])
ok(U, "the 2-power torsion of F_q^x is cyclic for q = 3, 5, 7, 17, 97 and x^(2^k) = 1 has at most 2^k solutions; in "
      "the quaternion groups of order 8 and 16 inside the quaternions x^4 = 1 has 8 and 12 solutions, x^2 = 1 has 2")

U = "x.grp.pgroups.unique-subgroup-of-order-p.17"
for n in (3, 4, 5, 6):
    G = Q(n)
    N = 2 ** (n - 1)
    X = G.gen([(1, 0)])
    D = G.gen([(2, 0)])                                # derived subgroup <x^2>
    assert G.is_normal(D) and len(D) == N // 2
    Qt, _ = quotient(G, D, "Q/Q'")
    assert len(Qt) == 4 and all(Qt.order(g) <= 2 for g in Qt.elements)
    comms = {G.mul(G.mul(a, b), G.mul(G.inv(a), G.inv(b))) for a in G.elements for b in G.elements}
    assert G.gen(comms) == D
    classes = set()
    for g in G.elements:
        classes.add(frozenset(G.conj(h, g) for h in G.elements))
    assert len(classes) == 2 ** (n - 2) + 3
    assert sorted(len(c) for c in classes) == sorted([1, 1] + [2] * (2 ** (n - 2) - 1) + [2 ** (n - 2)] * 2)
instances(U, "Q_8 to Q_64: derived subgroup <x^2> of index 4 with quotient V_4; 2^(n-2) + 3 conjugacy classes, of sizes "
             "1, 1, 2 (2^(n-2) - 1 times) and 2^(n-2) (twice)")

print("all checks passed")
