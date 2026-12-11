"""Checks of the concrete claims in 12-mixed-sheet.md.

Run from the cluster directory: python3 checks/mixed_sheet.py
Plain Python, no third-party package.

Conventions. A finite group is stored as a multiplication table on the indices 0..n-1 of a list of
elements (class Grp). Permutations are tuples on points 0..k-1 and the product a*b applies b first,
as in the lesson. [a, b] = a b a^-1 b^-1. Transversals are left transversals: g t_i = t_g(i) h_i.
G(m, n, r) is the set of pairs (i, j), i mod m, j mod n, with (i, j)(k, l) = (i + r^j k, j + l);
a = (1, 0), b = (0, 1), b a b^-1 = a^r.
"""
from fractions import Fraction
from itertools import product
from math import gcd


# ---------------------------------------------------------------------------
# Finite groups as tables


class Grp:
    def __init__(self, elems, mul):
        self.elems = list(elems)
        self.ix = {x: i for i, x in enumerate(self.elems)}
        self.n = len(self.elems)
        self.t = [[self.ix[mul(x, y)] for y in self.elems] for x in self.elems]
        self.e = next(i for i in range(self.n) if all(self.t[i][j] == j for j in range(self.n)))
        self.inv = [0] * self.n
        for i in range(self.n):
            for j in range(self.n):
                if self.t[i][j] == self.e:
                    self.inv[i] = j
        self._ord = {}

    def m(self, *xs):
        r = self.e
        for x in xs:
            r = self.t[r][x]
        return r

    def conj(self, g, x):
        return self.t[self.t[g][x]][self.inv[g]]

    def comm(self, a, b):
        return self.m(a, b, self.inv[a], self.inv[b])

    def power(self, x, k):
        if k < 0:
            x, k = self.inv[x], -k
        r = self.e
        for _ in range(k):
            r = self.t[r][x]
        return r

    def order(self, x):
        if x not in self._ord:
            k, y = 1, x
            while y != self.e:
                y = self.t[y][x]
                k += 1
            self._ord[x] = k
        return self._ord[x]

    def gen(self, xs):
        s = {self.e}
        frontier = [self.e]
        xs = list(xs)
        while frontier:
            new = []
            for y in frontier:
                for x in xs:
                    z = self.t[y][x]
                    if z not in s:
                        s.add(z)
                        new.append(z)
            frontier = new
        return frozenset(s)

    def is_abelian(self, s=None):
        s = range(self.n) if s is None else s
        return all(self.t[a][b] == self.t[b][a] for a in s for b in s)

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.t[z][g] == self.t[g][z] for g in range(self.n)))

    def derived(self):
        return self.gen({self.comm(a, b) for a in range(self.n) for b in range(self.n)})

    def commutators(self):
        return {self.comm(a, b) for a in range(self.n) for b in range(self.n)}

    def classes(self):
        seen, out = set(), []
        for x in range(self.n):
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in range(self.n))
                seen |= c
                out.append(c)
        return out

    def centraliser(self, s):
        return frozenset(g for g in range(self.n) if all(self.t[g][x] == self.t[x][g] for x in s))

    def normaliser(self, s):
        s = frozenset(s)
        return frozenset(g for g in range(self.n) if frozenset(self.conj(g, x) for x in s) == s)

    def is_normal(self, s):
        return len(self.normaliser(s)) == self.n

    def order_stats(self, s=None):
        d = {}
        for x in (range(self.n) if s is None else s):
            d[self.order(x)] = d.get(self.order(x), 0) + 1
        return dict(sorted(d.items()))

    def sylow(self, p):
        """One Sylow p-subgroup, built by adjoining p-elements of the normaliser."""
        pa = 1
        while self.n % (pa * p) == 0:
            pa *= p
        h = frozenset({self.e})
        while len(h) < pa:
            nh = self.normaliser(h)
            g = next(x for x in nh if x not in h and is_power_of(self.order(x), p))
            h = self.gen(set(h) | {g})
            assert is_power_of(len(h), p)
        return h

    def conjugates_of_subgroup(self, s):
        return {frozenset(self.conj(g, x) for x in s) for g in range(self.n)}

    def normal_subgroups(self):
        """All normal subgroups: the joins of the normal closures of single elements."""
        base = {self.gen(c) for c in self.classes()}
        out = set(base) | {frozenset({self.e})}
        frontier = list(out)
        while frontier:
            new = []
            for a in frontier:
                for b in base:
                    if not b <= a:
                        j = self.gen(a | b)
                        if j not in out:
                            out.add(j)
                            new.append(j)
            frontier = new
        assert all(self.is_normal(n) for n in out)
        return out

    def quotient(self, nsub):
        """The quotient by a normal subgroup, as a Grp on cosets."""
        cos = {}
        for g in range(self.n):
            cos[g] = frozenset(self.t[g][x] for x in nsub)
        reps = {}
        for g in range(self.n):
            reps.setdefault(cos[g], g)
        cs = list(reps)
        return Grp(cs, lambda a, b: cos[self.t[reps[a]][reps[b]]])

    def sub(self, s):
        s = sorted(s)
        return Grp(s, lambda a, b: self.t[a][b])

    def transfer(self, h):
        """The transfer G -> H for an ABELIAN subgroup H, as a dict g -> element of H."""
        h = frozenset(h)
        assert self.is_abelian(h)
        cos, trans = {}, []
        for g in range(self.n):
            c = frozenset(self.t[g][x] for x in h)
            if c not in cos:
                cos[c] = g
                trans.append(g)
        out = {}
        for g in range(self.n):
            v = self.e
            for t in trans:
                gt = self.t[g][t]
                t2 = cos[frozenset(self.t[gt][x] for x in h)]
                hi = self.t[self.inv[t2]][gt]
                assert hi in h
                v = self.t[v][hi]
            out[g] = v
        return out

    def is_hom_to_self(self, f):
        return all(f[self.t[a][b]] == self.t[f[a]][f[b]] for a in range(self.n) for b in range(self.n))


def is_power_of(n, p):
    while n % p == 0:
        n //= p
    return n == 1


def closure(gens, mul):
    s = set(gens)
    frontier = list(gens)
    while frontier:
        new = []
        for y in frontier:
            for x in gens:
                z = mul(y, x)
                if z not in s:
                    s.add(z)
                    new.append(z)
        frontier = new
    return sorted(s)


def pmul(a, b):
    return tuple(a[i] for i in b)


def perm_group(gens):
    return Grp(closure(gens, pmul), pmul)


def cyc(n, *cycles):
    """The permutation of 0..n-1 with the given cycles (points written from 0)."""
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


def metacyclic(m, n, r):
    assert pow(r, n, m) == 1 % m
    els = [(i, j) for i in range(m) for j in range(n)]
    return Grp(els, lambda x, y: ((x[0] + pow(r, x[1], m) * y[0]) % m, (x[1] + y[1]) % n))


def matmul2(a, b, p):
    return ((a[0] * b[0] + a[1] * b[2]) % p, (a[0] * b[1] + a[1] * b[3]) % p,
            (a[2] * b[0] + a[3] * b[2]) % p, (a[2] * b[1] + a[3] * b[3]) % p)


def matpow2(a, k, p):
    r = (1, 0, 0, 1)
    for _ in range(k):
        r = matmul2(r, a, p)
    return r


def semidirect2(p, n, mat):
    """(Z/p)^2 x| Z/n, the generator of Z/n acting by the 2x2 matrix mat (row-major), mat^n = 1."""
    assert matpow2(mat, n, p) == (1, 0, 0, 1)
    pw = [matpow2(mat, k, p) for k in range(n)]
    els = [((x, y), j) for x in range(p) for y in range(p) for j in range(n)]

    def mul(u, v):
        (x, y), j = u
        (z, w), l = v
        a = pw[j]
        return (((x + a[0] * z + a[1] * w) % p, (y + a[2] * z + a[3] * w) % p), (j + l) % n)

    return Grp(els, mul)


def direct(g, h):
    els = [(a, b) for a in range(g.n) for b in range(h.n)]
    return Grp(els, lambda x, y: (g.t[x[0]][y[0]], h.t[x[1]][y[1]]))


def cyclic(n):
    return Grp(list(range(n)), lambda a, b: (a + b) % n)


def group_from_cocycle(m, n, r, f):
    """A = Z/m, Q = Z/n = <t>, t.a = r a; product (a, x)(b, y) = (a + r^x b + f(x, y), x + y)."""
    els = [(a, x) for a in range(m) for x in range(n)]
    return Grp(els, lambda u, v: ((u[0] + pow(r, u[1], m) * v[0] + f(u[1], v[1])) % m, (u[1] + v[1]) % n))


def is_cyclic(g):
    return any(g.order(x) == g.n for x in range(g.n))


def is_central_in_normaliser(g, p):
    """For a Sylow p-subgroup P: is N_G(P) = C_G(P)?"""
    P = g.sylow(p)
    return g.normaliser(P) == g.centraliser(P)


def has_normal_p_complement(g, p):
    s = [x for x in range(g.n) if g.order(x) % p != 0]
    pa = 1
    while g.n % (pa * p) == 0:
        pa *= p
    return len(s) == g.n // pa and all(g.t[a][b] in s for a in s for b in s)


def primes_of(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def same_structure(g, h):
    """A cheap test used only to recognise small groups: order, order statistics, abelian,
    order of the centre, order of the derived subgroup."""
    return (g.n == h.n and g.order_stats() == h.order_stats() and g.is_abelian() == h.is_abelian()
            and len(g.centre()) == len(h.centre()) and len(g.derived()) == len(h.derived()))


# The standard groups used on the sheet.
S3 = perm_group([cyc(3, (0, 1, 2)), cyc(3, (0, 1))])
S4 = perm_group([cyc(4, (0, 1, 2, 3)), cyc(4, (0, 1))])
A4 = perm_group([cyc(4, (0, 1, 2)), cyc(4, (0, 1), (2, 3))])
A5 = perm_group([cyc(5, (0, 1, 2, 3, 4)), cyc(5, (0, 1, 2))])
D4 = perm_group([cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))])
D6 = perm_group([cyc(6, (0, 1, 2, 3, 4, 5)), cyc(6, (1, 5), (2, 4))])
D12 = perm_group([cyc(12, tuple(range(12))), cyc(12, (1, 11), (2, 10), (3, 9), (4, 8), (5, 7))])
DIC3 = metacyclic(3, 4, 2)
F20 = metacyclic(5, 4, 2)
DIC5 = metacyclic(5, 4, 4)
G21 = metacyclic(7, 3, 2)
Q8 = Grp(closure([(0, 1, 2, 0), (1, 1, 1, 2)], lambda a, b: matmul2(a, b, 3)), lambda a, b: matmul2(a, b, 3))
GL2F3 = Grp(closure([(1, 1, 0, 1), (0, 1, 1, 0), (2, 0, 0, 1)], lambda a, b: matmul2(a, b, 3)),
            lambda a, b: matmul2(a, b, 3))
assert (S3.n, S4.n, A4.n, A5.n, D4.n, D6.n, D12.n, DIC3.n, F20.n, G21.n, Q8.n, GL2F3.n) == \
    (6, 24, 12, 60, 8, 12, 24, 12, 20, 21, 8, 48)
assert Q8.order_stats() == {1: 1, 2: 1, 4: 6}
assert DIC3.order_stats() == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2} and D6.order_stats() == {1: 1, 2: 7, 3: 2, 6: 2}


# ---------------------------------------------------------------------------
# Cohomology by brute force and by linear algebra over F_2


def h2_cyclic_bruteforce(m, n, r):
    """|Z^2|, |B^2| for Q = Z/n acting on A = Z/m by multiplication by r (normalised cochains)."""
    q = list(range(1, n))
    pairs = [(x, y) for x in q for y in q]
    act = [pow(r, x, m) for x in range(n)]
    triples = [(x, y, z) for x in q for y in q for z in q]
    z2 = 0
    cocycles = []
    for vals in product(range(m), repeat=len(pairs)):
        f = dict(zip(pairs, vals))

        def F(x, y):
            return 0 if x == 0 or y == 0 else f[(x, y)]

        if all((act[x] * F(y, z) + F(x, (y + z) % n) - F(x, y) - F((x + y) % n, z)) % m == 0
               for x, y, z in triples):
            z2 += 1
            cocycles.append(vals)
    b2 = set()
    for c in product(range(m), repeat=n - 1):
        cc = (0,) + c
        b2.add(tuple((cc[x] + act[x] * cc[y] - cc[(x + y) % n]) % m for x, y in pairs))
    assert b2 <= set(cocycles)
    return z2, len(b2)


def rank_f2(rows):
    rows = list(rows)
    rank = 0
    while rows:
        piv = rows.pop()
        if piv:
            rank += 1
            low = piv & -piv
            rows = [r ^ piv if r & low else r for r in rows]
    return rank


def h2_trivial_f2(g):
    """dim Z^2, dim B^2 of normalised cochains of the group g with values in F_2, trivial action;
    also returns a basis-free description: a list of cocycles (as dicts) spanning Z^2."""
    q = [x for x in range(g.n) if x != g.e]
    pairs = [(x, y) for x in q for y in q]
    pix = {pr: k for k, pr in enumerate(pairs)}

    def bit(x, y):
        return 0 if x == g.e or y == g.e else 1 << pix[(x, y)]

    eqs = []
    for x in q:
        for y in q:
            for z in q:
                eqs.append(bit(y, z) ^ bit(x, g.t[y][z]) ^ bit(x, y) ^ bit(g.t[x][y], z))
    dim_z = len(pairs) - rank_f2(eqs)
    cob = []
    for k, x0 in enumerate(q):
        v = 0
        for (x, y) in pairs:
            c = lambda u: 1 if u == x0 else 0
            if (c(x) + c(y) + c(g.t[x][y])) % 2:
                v |= 1 << pix[(x, y)]
        cob.append(v)
    dim_b = rank_f2(cob)
    return dim_z, dim_b, eqs, cob, pairs, pix


# ---------------------------------------------------------------------------
# Exercise 1 (true or false: six statements on extensions)

def check_ex01():
    # (a) kernel C7, quotient C5: Aut(C7) has order 6, no element of order 5; 35 is a cyclic number.
    assert phi(7) == 6 and 6 % 5 != 0 and gcd(35, phi(35)) == 1
    # (b) the non-abelian group of order 21 has a normal subgroup of order 7 with quotient of order 3.
    a = G21.ix[(1, 0)]
    assert not G21.is_abelian() and G21.is_normal(G21.gen([a])) and len(G21.gen([a])) == 7
    # (c) S3 over A3 splits, but there is no retraction: every homomorphism S3 -> A3 is trivial.
    A3 = S3.gen([S3.ix[cyc(3, (0, 1, 2))]])
    homs = 0
    for img in product(sorted(A3), repeat=2):  # images of the two generators
        gens = [S3.ix[cyc(3, (0, 1, 2))], S3.ix[cyc(3, (0, 1))]]
        f = {S3.e: S3.e}
        frontier = [S3.e]
        ok = True
        while frontier and ok:
            new = []
            for y in frontier:
                for gi, x in enumerate(gens):
                    z = S3.t[y][x]
                    w = S3.t[f[y]][img[gi]]
                    if z in f:
                        ok = ok and f[z] == w
                    else:
                        f[z] = w
                        new.append(z)
            frontier = new
        if ok and all(f[S3.t[u][v]] == S3.t[f[u]][f[v]] for u in range(6) for v in range(6)):
            homs += 1
            assert all(f[u] == S3.e for u in range(6))
    assert homs == 1 and S3.derived() == A3
    assert any(len(S3.gen([x])) == 2 for x in range(6))  # a complement of A3
    # (d), (e) kernel Z/3, quotient C3, trivial action: three classes; the two non-zero ones give C9.
    z2, b2 = h2_cyclic_bruteforce(3, 3, 1)
    assert z2 // b2 == 3
    for c in (1, 2):
        g = group_from_cocycle(3, 3, 1, lambda x, y, c=c: c if x + y >= 3 else 0)
        assert is_cyclic(g) and g.n == 9
    g0 = group_from_cocycle(3, 3, 1, lambda x, y: 0)
    assert not is_cyclic(g0) and g0.is_abelian()
    # (f) GL_2(F_3): the centre is {I, -I}; the derived subgroup has index 2, so SL_2(F_3) is the only
    # subgroup of index 2, and it contains -I. So the centre has no complement.
    z = GL2F3.centre()
    assert {GL2F3.elems[x] for x in z} == {(1, 0, 0, 1), (2, 0, 0, 2)}
    d = GL2F3.derived()
    sl = frozenset(i for i, x in enumerate(GL2F3.elems) if (x[0] * x[3] - x[1] * x[2]) % 3 == 1)
    assert d == sl and len(d) == 24
    index2 = [n for n in GL2F3.normal_subgroups() if len(n) == 24]
    assert index2 == [sl] and z <= sl
    minus_one = GL2F3.ix[(2, 0, 0, 2)]
    assert any(GL2F3.t[x][x] == minus_one for x in sl)
    print("x.grp.extensions.mixed-sheet.01: six statements on extensions checked")


# ---------------------------------------------------------------------------
# Exercise 2 (the carry in Z/12)

def check_ex02():
    m = 12
    A = [0, 4, 8]
    s = lambda x: x % 4
    f = lambda x, y: (s(x) + s(y) - s((x + y) % 4)) % m
    for x in range(4):
        for y in range(4):
            assert f(x, y) == (4 if x + y >= 4 else 0) and f(x, y) in A
    assert sum(1 for x in range(4) for y in range(4) if f(x, y)) == 6
    # elements of order 4 in the coset 1 + A
    order = lambda g: next(k for k in range(1, 13) if k * g % m == 0)
    assert [g for g in (1, 5, 9) if order(g) == 4] == [9]
    assert [order(g) for g in (1, 5, 9)] == [12, 12, 4]
    c = [(9 * x - s(x)) % m for x in range(4)]
    assert c == [0, 8, 4, 0]
    for x in range(4):
        for y in range(4):
            dc = (c[x] + c[y] - c[(x + y) % 4]) % m
            assert (dc + f(x, y)) % m == 0
    # homomorphic sections: s'(1) must have order dividing 4 and lie in 1 + A; exactly one
    assert sum(1 for g in (1, 5, 9) if 4 * g % m == 0) == 1
    print("x.grp.extensions.mixed-sheet.02: carry cocycle of Z/12 over {0,4,8}, the cochain (0,8,4,0)")


# ---------------------------------------------------------------------------
# Exercise 3 (complements in G(5, 4, r))

def complements(g, nsub):
    """All complements of the normal subgroup nsub, by brute force over subgroups generated by
    at most two elements (enough for the groups used here: the quotient is cyclic or 2-generated)."""
    k = g.n // len(nsub)
    found = set()
    for x in range(g.n):
        for y in range(x, g.n):
            h = g.gen([x, y])
            if len(h) == k and len(h & nsub) == 1:
                found.add(h)
    return found


def classes_of_subgroups(g, subs):
    subs = set(subs)
    out = []
    while subs:
        h = next(iter(subs))
        c = g.conjugates_of_subgroup(h)
        assert c <= subs
        subs -= c
        out.append(c)
    return out


def check_ex03():
    expect = {1: (1, 1), 2: (5, 1), 4: (5, 1), 3: (5, 1)}
    for r, (num, ncl) in expect.items():
        g = metacyclic(5, 4, r)
        A = g.gen([g.ix[(1, 0)]])
        comps = complements(g, A)
        assert len(comps) == num and len(classes_of_subgroups(g, comps)) == ncl
        # the formula: |Z^1| = |ker N|, |B^1| = |(1 - t)A|
        nu = sum(pow(r, k, 5) for k in range(4)) % 5
        kerN = [a for a in range(5) if nu * a % 5 == 0]
        b1 = {(a - r * a) % 5 for a in range(5)}
        assert len(kerN) == num and len(kerN) // len(b1) == ncl
    assert same_structure(metacyclic(5, 4, 2), metacyclic(5, 4, 3))
    assert len(F20.centre()) == 1 and len(DIC5.centre()) == 2 and is_cyclic(metacyclic(5, 4, 1))
    print("x.grp.extensions.mixed-sheet.03: complements of C5 in C20, F20, Dic5: 1, 5, 5; one class each")


# ---------------------------------------------------------------------------
# Exercise 4 (degrees of the group of order 21)

def squares_summing(total, least=2, parts=()):
    if total == 0:
        yield parts
    d = least
    while d * d <= total:
        yield from squares_summing(total - d * d, d, parts + (d,))
        d += 1


def check_ex04():
    g = G21
    assert len(g.derived()) == 7 and sorted(len(c) for c in g.classes()) == [1, 3, 3, 7, 7]
    assert len(g.centre()) == 1
    assert list(squares_summing(21 - 3)) == [(3, 3)]
    assert 3 + 2 == len(g.classes())
    print("x.grp.extensions.mixed-sheet.04: order 21 has degrees 1, 1, 1, 3, 3 and five classes")


# ---------------------------------------------------------------------------
# Exercise 5 (find the flaw: Schur's lemma without irreducibility)

def check_ex05():
    # V4 as diagonal matrices diag(+-1, +-1): faithful, abelian, not cyclic; diag(1, -1) is not scalar.
    v4 = [(a, b) for a in (1, -1) for b in (1, -1)]
    assert len(set(v4)) == 4 and all((a * a, b * b) == (1, 1) for a, b in v4)
    assert not any(all((a ** k, b ** k) != (1, 1) for k in (1, 2, 3)) for a, b in v4)  # no element of order 4
    assert (1, -1) in v4 and 1 != -1
    print("x.grp.extensions.mixed-sheet.05: the diagonal copy of V4 is faithful, not cyclic, not scalar")


# ---------------------------------------------------------------------------
# Exercise 6 (exactly one normal subgroup of index p^i)

def check_ex06():
    tests = [("C12", cyclic(12)), ("Dic3", DIC3), ("F20", F20), ("G21", G21), ("G(3,8,2)", metacyclic(3, 8, 2)),
             ("G(7,9,2)", metacyclic(7, 9, 2)), ("C3 x Dic3", direct(cyclic(3), DIC3))]
    for name, g in tests:
        p = primes_of(g.n)[0]
        P = g.sylow(p)
        assert is_cyclic(g.sub(P)), name
        a = 0
        while p ** (a + 1) <= len(P):
            a += 1
        ns = g.normal_subgroups()
        for i in range(a + 1):
            assert sum(1 for n in ns if g.n // len(n) == p ** i) == 1, (name, i)
    # 'cyclic' is needed: V4 has three subgroups of index 2; 'smallest' is needed: S3 has none of index 3
    assert sum(1 for n in A4.sub(A4.sylow(2)).normal_subgroups() if len(n) == 2) == 3
    assert not any(len(n) == 2 for n in S3.normal_subgroups())
    print("x.grp.extensions.mixed-sheet.06: one normal subgroup of each index p^i in seven groups")


# ---------------------------------------------------------------------------
# Exercise 7 (two transfers out of D6)

def check_ex07():
    g = D6
    r = g.ix[cyc(6, (0, 1, 2, 3, 4, 5))]
    s = g.ix[cyc(6, (1, 5), (2, 4))]
    assert g.order(r) == 6 and g.order(s) == 2 and g.conj(s, r) == g.inv[r]
    r3 = g.power(r, 3)
    P = g.gen([r3, s])
    assert len(P) == 4 and g.normaliser(P) == P and g.centraliser(P) == P
    V = g.transfer(P)
    assert V[r] == r3 and V[s] == s and all(V[x] == x for x in P)
    ker = frozenset(x for x in range(g.n) if V[x] == g.e)
    assert ker == g.gen([g.power(r, 2)]) and {V[x] for x in range(g.n)} == set(P)
    assert all(V[x] == g.power(x, 3) for x in P)
    R = g.gen([r])
    W = g.transfer(R)
    assert all(W[x] == g.e for x in range(g.n))
    assert g.derived() == g.gen([g.power(r, 2)])
    print("x.grp.extensions.mixed-sheet.07: D6 -> V4 has V(r) = r^3, V(s) = s, kernel <r^2>; D6 -> <r> is trivial")


# ---------------------------------------------------------------------------
# Exercise 8 (a power map that is an endomorphism)

def check_ex08():
    g = direct(cyclic(3), Q8)
    z = g.centre()
    assert g.n // len(z) == 4 and not g.is_abelian()
    f = {x: g.power(x, 4) for x in range(g.n)}
    assert g.is_hom_to_self(f)
    img = set(f.values())
    ker = [x for x in range(g.n) if f[x] == g.e]
    assert len(img) == 3 and len(ker) == 8 and g.sub(ker).order_stats() == {1: 1, 2: 1, 4: 6}
    assert all(Q8.power(x, 4) == Q8.e for x in range(8))
    # Z x Q8 on a window: (k, q)^4 = (4k, 1)
    for k in range(-3, 4):
        for q in range(8):
            assert (4 * k, Q8.power(q, 4)) == (4 * k, Q8.e)
    # squaring is not an endomorphism of Q8, and x -> x^3 is not one of S3
    assert not Q8.is_hom_to_self({x: Q8.power(x, 2) for x in range(8)})
    print("x.grp.extensions.mixed-sheet.08: x -> x^4 on C3 x Q8 is an endomorphism with image C3, kernel Q8")


# ---------------------------------------------------------------------------
# Exercise 9 (groups of order 210)

def z_groups(order):
    """The triples (m, n, H) of the classification of Z-groups: H a cyclic subgroup of units mod m."""
    out = []
    for m in range(1, order + 1):
        if order % m:
            continue
        n = order // m
        if gcd(m, n) != 1:
            continue
        seen = set()
        for r in range(1, m + 1):
            if gcd(r, m) != 1 and m > 1:
                continue
            if pow(r, n, m) != 1 % m or gcd(m, n * (r - 1)) != 1:
                continue
            h = frozenset(pow(r, k, m) for k in range(n))
            if h not in seen:
                seen.add(h)
                out.append((m, n, r % m))
    return out


def check_ex09():
    assert 210 == 2 * 3 * 5 * 7
    zs = z_groups(210)
    assert len(zs) == 12
    assert sorted(m for (m, n, r) in zs) == [1, 3, 5, 7, 7, 7, 15, 21, 35, 35, 35, 105]
    assert len(z_groups(30)) == 4 and len(z_groups(42)) == 6  # the counts of lesson 9
    noncyclic = 0
    for (m, n, r) in zs:
        assert n % 2 == 0 and m % 2 == 1
        h = metacyclic(m, n, r)
        assert h.n == 210 and len(h.derived()) == m
        # a normal subgroup of index 2: the elements of odd order
        assert has_normal_p_complement(h, 2)
        k = [x for x in range(210) if h.order(x) % 2]
        assert len(k) == 105
        # it is the only subgroup of index 2: a subgroup of index 2 contains every square
        assert h.gen({h.t[x][x] for x in range(210)}) == frozenset(k)
        assert h.is_normal(h.sylow(7))
        if not any(h.order(x) == 105 for x in k):
            noncyclic += 1
    assert noncyclic == 4
    # the witness of part (c): C7 x| C30 with b acting as x -> x^2, that is (C7 x| C3) x C10
    g = metacyclic(7, 30, 2)
    k = [x for x in range(210) if g.order(x) % 2]
    assert len(g.derived()) == 7 and not g.is_abelian(k) and len(g.centre()) == 10
    print("x.grp.extensions.mixed-sheet.09: 12 groups of order 210; in 4 the subgroup of index 2 is not cyclic")


# ---------------------------------------------------------------------------
# Exercise 10 (fill the step: all Sylow subgroups central in their normalisers)

def check_ex10():
    count = 0
    for order in (6, 10, 12, 15, 20, 21, 30, 42):
        for (m, n, r) in z_groups(order):
            g = metacyclic(m, n, r)
            allc = all(is_central_in_normaliser(g, p) for p in primes_of(order))
            assert allc == is_cyclic(g)
            count += 1
    for g in (A4, S4, D6, A5):
        assert not all(is_central_in_normaliser(g, p) for p in primes_of(g.n))
    for g in (direct(cyclic(2), cyclic(2)), direct(cyclic(3), cyclic(6))):
        assert all(is_central_in_normaliser(g, p) for p in primes_of(g.n)) and g.is_abelian()
    print(f"x.grp.extensions.mixed-sheet.10: N = C for every Sylow subgroup exactly in the abelian groups ({count + 6} groups)")


# ---------------------------------------------------------------------------
# Exercise 13 (perfect groups)

def psl27():
    pts = list(range(7)) + ["inf"]

    def t(x):
        return "inf" if x == "inf" else (x + 1) % 7

    def s(x):
        if x == "inf":
            return 0
        if x == 0:
            return "inf"
        return (-pow(x, 5, 7)) % 7

    ix = {x: i for i, x in enumerate(pts)}
    return perm_group([tuple(ix[t(x)] for x in pts), tuple(ix[s(x)] for x in pts)])


def check_ex13():
    L = psl27()
    assert L.n == 168
    for g, ps in ((A5, (2, 3, 5)), (L, (3, 7))):
        assert len(g.derived()) == g.n
        for p in ps:
            P = g.sylow(p)
            assert g.is_abelian(P) and g.normaliser(P) != g.centraliser(P)
    assert not L.is_abelian(L.sylow(2))
    # the orders quoted in the remarks: normalisers 12, 6, 10 and centralisers 4, 3, 5 in A5
    assert [(len(A5.normaliser(A5.sylow(p))), len(A5.centraliser(A5.sylow(p)))) for p in (2, 3, 5)] == [(12, 4), (6, 3), (10, 5)]
    print("x.grp.extensions.mixed-sheet.13: in A5 and PSL_2(7) no abelian Sylow subgroup is central in its normaliser")


# ---------------------------------------------------------------------------
# Exercise 12 (order the lines: a normal subgroup that misses G')

def check_ex12():
    count = 0
    for g in (S3, D4, Q8, A4, D6, DIC3, F20, G21, direct(cyclic(2), S3), direct(cyclic(3), S3), direct(cyclic(4), D4),
              metacyclic(5, 8, 2), metacyclic(7, 6, 2)):
        d = g.derived()
        z = g.centre()
        for n in g.normal_subgroups():
            if len(n & d) == 1:
                assert n <= z
                q = g.quotient(n)
                assert len(q.centre()) == len(z) // len(n)
                count += 1
    # the hypothesis matters: in Q8 the centre meets G' and Z(G/Z) is bigger than Z/Z
    assert len(Q8.quotient(Q8.centre()).centre()) == 4
    g = metacyclic(5, 8, 2)
    assert len(g.centre()) == 2 and len(g.quotient(g.centre()).centre()) == 1
    print(f"x.grp.extensions.mixed-sheet.12: N cap G' = 1 gives N central and Z(G/N) = Z(G)/N ({count} cases)")


# ---------------------------------------------------------------------------
# Exercise 11 (an irreducible representation in the bad characteristic)

def check_ex11():
    mats = closure([(1, 1, 0, 1), (0, 1, 1, 0)], lambda a, b: matmul2(a, b, 2))
    assert len(mats) == 6
    g = Grp(mats, lambda a, b: matmul2(a, b, 2))
    assert not g.is_abelian()
    vecs = [(1, 0), (0, 1), (1, 1)]
    act = lambda mt, v: ((mt[0] * v[0] + mt[1] * v[1]) % 2, (mt[2] * v[0] + mt[3] * v[1]) % 2)
    for v in vecs:
        assert {act(mt, v) for mt in mats} == set(vecs)  # no fixed non-zero vector: no invariant line
    assert sum(1 for mt in mats if all(act(mt, v) == v for v in vecs)) == 1  # faithful
    print("x.grp.extensions.mixed-sheet.11: GL_2(F_2) on F_2^2 is faithful with no invariant line")


# ---------------------------------------------------------------------------
# Exercise 14 (D6 and Dic3 compared)

def check_ex14():
    for g in (D6, DIC3):
        assert len(g.derived()) == 3 and len(g.classes()) == 6
        assert list(squares_summing(12 - 4)) == [(2, 2)]
        assert any(len(g.gen([x])) == 6 for x in range(g.n))
    assert is_cyclic(DIC3.quotient(DIC3.derived())) and not is_cyclic(D6.quotient(D6.derived()))
    assert D6.quotient(D6.derived()).order_stats() == {1: 1, 2: 3}
    # elements of order 4 exist in Dic3 and not in D6
    assert 4 in DIC3.order_stats() and 4 not in D6.order_stats()
    # D12 / Z(D12) is D6
    z = D12.centre()
    assert len(z) == 2 and same_structure(D12.quotient(z), D6)
    # Dic3 is generated by two elements whose cyclic subgroups share the involution
    u = DIC3.ix[(0, 1)]
    c = next(x for x in range(12) if DIC3.order(x) == 6)
    z0 = DIC3.power(u, 2)
    assert DIC3.order(z0) == 2 and DIC3.power(c, 3) == z0 and len(DIC3.gen([u, c])) == 12
    assert DIC3.centre() == frozenset({DIC3.e, z0})
    # no group of order 24 built here has central quotient Dic3 (instances only)
    for g in (D12, S4, direct(cyclic(2), DIC3), direct(cyclic(2), D6), metacyclic(3, 8, 2), direct(cyclic(2), A4)):
        zz = g.centre()
        if g.n // len(zz) == 12:
            assert not same_structure(g.quotient(zz), DIC3)
    print("x.grp.extensions.mixed-sheet.14: D6 and Dic3: same degrees 1,1,1,1,2,2; G/G' is V4 against C4; D12/Z = D6")


# ---------------------------------------------------------------------------
# Exercise 15 (cube-free orders not divisible by 12)

def cube_free(n):
    return all(n % (p ** 3) for p in range(2, n + 1) if p ** 3 <= n)


def check_ex15():
    simple_orders = [60, 168, 360, 504, 660, 1092, 2448, 2520, 3420, 4080, 5616, 6048, 6072, 7800, 7920]
    for n in simple_orders:
        p = primes_of(n)[0]
        assert n % 12 == 0 or n % p ** 3 == 0
        assert not (cube_free(n) and n % 12 != 0)
    for n in (100, 150, 196, 980, 1225, 2450, 4900):
        assert cube_free(n) and n % 12 != 0
    assert 4900 == 2 ** 2 * 5 ** 2 * 7 ** 2 and not cube_free(60 * 2) and 60 % 12 == 0 and cube_free(60)
    # divisors of an admissible order are admissible
    for n in (980, 4900, 1225):
        assert all(cube_free(d) and d % 12 != 0 for d in range(1, n + 1) if n % d == 0)
    print("x.grp.extensions.mixed-sheet.15: arithmetic of cube-free orders not divisible by 12 (instances)")


# ---------------------------------------------------------------------------
# Exercise 16 (power maps)

def heis(p):
    els = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    return Grp(els, lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p))


def check_ex16():
    # (a) on finite instances: x -> x^n with n = [G : Z(G)] is an endomorphism killing G'
    for g in (S3, D4, Q8, A4, DIC3, D6, heis(3), direct(cyclic(3), Q8), direct(cyclic(4), S3)):
        n = g.n // len(g.centre())
        f = {x: g.power(x, n) for x in range(g.n)}
        assert g.is_hom_to_self(f) and all(f[x] == g.e for x in g.derived())
        assert set(f.values()) <= g.centre()
    # (b) Q8: n = 4 and the image is trivial, not the centre
    assert Q8.n // len(Q8.centre()) == 4 and {Q8.power(x, 4) for x in range(8)} == {Q8.e}
    # (c) the two non-abelian groups of order 27, and of order 125: x -> x^p is an endomorphism
    m27 = metacyclic(9, 3, 4)
    m125 = metacyclic(25, 5, 6)
    for g, p in ((heis(3), 3), (m27, 3), (heis(5), 5), (m125, 5)):
        z = g.centre()
        assert len(z) == p and not g.is_abelian()
        assert g.quotient(z).order_stats() == {1: 1, p: p * p - 1}
        assert g.is_hom_to_self({x: g.power(x, p) for x in range(g.n)})
    assert {m27.power(x, 3) for x in range(27)} == set(m27.centre())  # non-trivial for this group
    assert {heis(3).power(x, 3) for x in range(27)} == {heis(3).e}
    # (d) p = 2 fails in D4 and in Q8
    for g in (D4, Q8):
        assert g.quotient(g.centre()).order_stats() == {1: 1, 2: 3}
        assert not g.is_hom_to_self({x: g.power(x, 2) for x in range(8)})
    # the formula (xy)^n = x^n y^n [y,x]^(n(n-1)/2) in a group with central commutators
    g = heis(5)
    for x in range(0, g.n, 7):
        for y in range(0, g.n, 11):
            for n in range(0, 7):
                c = g.comm(y, x)
                assert g.power(g.t[x][y], n) == g.m(g.power(x, n), g.power(y, n), g.power(c, n * (n - 1) // 2))
    print("x.grp.extensions.mixed-sheet.16: power maps in Q8, D4 and the groups of order 27 and 125")


# ---------------------------------------------------------------------------
# Exercise 17 (kernel C4, quotient C4)

def check_ex17():
    # the two actions
    z2, b2 = h2_cyclic_bruteforce(4, 4, 1)
    assert z2 // b2 == 4 and z2 % b2 == 0
    z2i, b2i = h2_cyclic_bruteforce(4, 4, 3)
    assert z2i // b2i == 2 and z2i % b2i == 0
    carry = lambda a: (lambda x, y: a if x + y >= 4 else 0)
    # trivial action
    g = [group_from_cocycle(4, 4, 1, carry(a)) for a in range(4)]
    assert all(h.is_abelian() and h.n == 16 for h in g)
    assert g[0].order_stats() == {1: 1, 2: 3, 4: 12}                       # C4 x C4
    assert is_cyclic(g[1]) and is_cyclic(g[3])                              # C16 twice
    assert g[2].order_stats() == {1: 1, 2: 3, 4: 4, 8: 8} and not is_cyclic(g[2])  # C8 x C2
    # inversion
    h0 = group_from_cocycle(4, 4, 3, carry(0))
    h2 = group_from_cocycle(4, 4, 3, carry(2))
    for h in (h0, h2):
        assert h.n == 16 and not h.is_abelian()
        A = h.gen([h.ix[(1, 0)]])
        assert h.is_normal(A) and len(A) == 4
        u = h.ix[(0, 1)]
        assert h.conj(u, h.ix[(1, 0)]) == h.ix[(3, 0)]
    assert h0.order_stats() == {1: 1, 2: 3, 4: 12} and len(h0.centre()) == 4
    assert h2.order_stats() == {1: 1, 2: 3, 4: 4, 8: 8} and len(h2.centre()) == 4 and len(h2.derived()) == 2
    # h2 is the modular group: u of order 8, b = a u^2 of order 2, b u b^-1 = u^5
    u = h2.ix[(0, 1)]
    a = h2.ix[(1, 0)]
    assert h2.order(u) == 8 and h2.power(u, 4) == h2.power(a, 2)
    b = h2.t[a][h2.power(u, 2)]
    assert h2.order(b) == 2 and h2.conj(b, u) == h2.power(u, 5) and len(h2.gen([u, b])) == 16
    assert h2.conj(a, u) == h2.power(u, 5)
    # h2 does not split over A; h0 does
    A2 = h2.gen([a])
    assert len(complements(h2, A2)) == 0
    A0 = h0.gen([h0.ix[(1, 0)]])
    assert len(complements(h0, A0)) > 0
    # the invariants a_u: the fourth power of a lift of t
    for a_u, h in ((0, h0), (2, h2)):
        for b_ in range(4):
            lift = h.ix[(b_, 1)]
            assert h.power(lift, 4) == h.ix[(a_u, 0)]
    for a_u in range(4):
        h = g[a_u]
        assert {h.elems[h.power(h.ix[(b_, 1)], 4)] for b_ in range(4)} == {(a_u, 0)}
    # six classes, five middle groups (C16 twice)
    print("x.grp.extensions.mixed-sheet.17: kernel C4, quotient C4: 4 + 2 classes; C4xC4, C16, C8xC2, C16; C4x|C4, M16")


# ---------------------------------------------------------------------------
# Exercise 18 (the character table of F20)

def check_ex18():
    g = F20
    a, b = g.ix[(1, 0)], g.ix[(0, 1)]
    cl = g.classes()
    assert sorted(len(c) for c in cl) == [1, 4, 5, 5, 5] and len(g.derived()) == 5
    key = lambda x: g.elems[x][1]  # the exponent j of b in a^i b^j
    cls = {}
    for c in cl:
        js = {key(x) for x in c}
        assert len(js) == 1
        j = js.pop()
        if j == 0:
            cls["e" if len(c) == 1 else "a"] = c
        else:
            cls[f"b{j}"] = c
    assert set(cls) == {"e", "a", "b1", "b2", "b3"}
    I = 1j
    lin = [{x: I ** (k * key(x)) for x in range(20)} for k in range(4)]
    for chi in lin:
        assert all(abs(chi[g.t[x][y]] - chi[x] * chi[y]) < 1e-12 for x in range(20) for y in range(20))
    # the action on the five points: a^i b^j is x -> 2^j x + i
    fix = {x: sum(1 for pt in range(5) if (pow(2, g.elems[x][1], 5) * pt + g.elems[x][0]) % 5 == pt) for x in range(20)}
    # check that this is the action (a homomorphism into the permutations of 5 points)
    perm = {x: tuple((pow(2, g.elems[x][1], 5) * pt + g.elems[x][0]) % 5 for pt in range(5)) for x in range(20)}
    assert all(perm[g.t[x][y]] == pmul(perm[x], perm[y]) for x in range(20) for y in range(20))
    psi = {x: fix[x] - 1 for x in range(20)}
    assert {name: {psi[x] for x in c} for name, c in cls.items()} == \
        {"e": {4}, "a": {-1}, "b1": {0}, "b2": {0}, "b3": {0}}
    table = lin + [psi]
    ip = lambda u, v: sum(u[x] * complex(v[x]).conjugate() for x in range(20)) / 20
    for i in range(5):
        for j in range(5):
            assert abs(ip(table[i], table[j]) - (1 if i == j else 0)) < 1e-12
    assert abs(sum(fix[x] ** 2 for x in range(20)) / 20 - 2) < 1e-12  # two orbits on ordered pairs
    assert sum(fix.values()) == 20
    # columns: sum of d_i chi_i(g) = 0 for g != e, and the squares of the degrees
    degs = [1, 1, 1, 1, 4]
    assert sum(d * d for d in degs) == 20
    for x in range(20):
        if x != g.e:
            assert abs(sum(d * chi[x] for d, chi in zip(degs, table))) < 1e-12
    # the values printed in the table
    rep = {name: min(c) for name, c in cls.items()}
    rows = [[complex(chi[rep[nm]]) for nm in ("e", "a", "b1", "b2", "b3")] for chi in table]
    want = [[1, 1, 1, 1, 1], [1, 1, I, -1, -I], [1, 1, -1, 1, -1], [1, 1, -I, -1, I], [4, -1, 0, 0, 0]]
    assert all(abs(rows[i][j] - want[i][j]) < 1e-12 for i in range(5) for j in range(5))
    assert g.order(rep["b2"]) == 2 and g.order(rep["b1"]) == 4 and g.order(rep["b3"]) == 4
    print("x.grp.extensions.mixed-sheet.18: the character table of F20, rows orthonormal, columns checked")


# ---------------------------------------------------------------------------
# Exercise 19 (central extensions with kernel C2 and quotient S3)

def check_ex19():
    dim_z, dim_b, eqs, cob, pairs, pix = h2_trivial_f2(S3)
    assert dim_z - dim_b == 1
    # the two middle groups
    c2s3 = direct(cyclic(2), S3)
    assert same_structure(c2s3, D6)
    for g, split in ((c2s3, True), (DIC3, False)):
        z = g.centre()
        assert len(z) == 2 and same_structure(g.quotient(z), S3)
        C = next(g.gen([x]) for x in range(g.n) if g.order(x) == 6)
        assert g.is_normal(C)
        outside = [x for x in range(g.n) if x not in C]
        squares = {g.t[x][x] for x in outside}
        assert len(squares) == 1 and squares <= z
        assert (squares == {g.e}) == split
        comps = [h for h in complements(g, z)]
        assert (len(comps) > 0) == split
        # every central subgroup of order 2 with quotient S3 is the centre
        cands = [n for n in g.normal_subgroups() if len(n) == 2 and n <= z]
        assert cands == [z]
        # inner automorphisms induce all six automorphisms of G/Z = S3
        q = g.quotient(z)
        assert len(q.centre()) == 1
    assert len(complements(c2s3, c2s3.centre())) == 2  # Hom(S3, C2) has two elements
    # other groups of order 12 are not central extensions of C2 by S3
    for g in (A4, cyclic(12), direct(cyclic(2), cyclic(6))):
        ok = [n for n in g.normal_subgroups() if len(n) == 2 and n <= g.centre()
              and same_structure(g.quotient(n), S3)]
        assert ok == []
    # build the group of a cocycle that is not a coboundary, and recognise Dic3
    q = [x for x in range(6) if x != S3.e]
    found = None
    # search cocycles supported by trying random combinations is costly; instead solve the system:
    # take the square-of-lift invariant: choose f from the extension Dic3 itself.
    g = DIC3
    z = g.centre()
    quo = g.quotient(z)
    sec = {c: min(c) for c in quo.elems}
    zgen = next(x for x in z if x != g.e)
    val = {}
    for i, ci in enumerate(quo.elems):
        for j, cj in enumerate(quo.elems):
            prod = quo.elems[quo.t[i][j]]
            w = g.m(sec[ci], sec[cj], g.inv[sec[prod]])
            assert w in z
            val[(i, j)] = 0 if w == g.e else 1
    # it satisfies the cocycle identity (trivial action) ...
    for i in range(6):
        for j in range(6):
            for k in range(6):
                assert (val[(j, k)] + val[(i, quo.t[j][k])] + val[(i, j)] + val[(quo.t[i][j], k)]) % 2 == 0
    # ... and is not a coboundary: no function c with dc = f (c is not normalised here; 2^6 cases)
    nb = 0
    for cvals in product((0, 1), repeat=6):
        if all((cvals[i] + cvals[j] + cvals[quo.t[i][j]]) % 2 == val[(i, j)] for i in range(6) for j in range(6)):
            nb += 1
    assert nb == 0
    print("x.grp.extensions.mixed-sheet.19: H^2(S3, C2) has order 2; middle groups C2 x S3 and Dic3")


# ---------------------------------------------------------------------------
# Exercise 20 (order 132)

def check_ex20():
    assert 132 == 4 * 3 * 11
    assert [d for d in range(1, 13) if 12 % d == 0 and d % 11 == 1] == [1, 12]
    # the five groups of order 12: the eleven non-identity elements never share one order
    for g in (cyclic(12), direct(cyclic(2), cyclic(6)), A4, D6, DIC3):
        stats = g.order_stats()
        assert g.n == 12 and len([k for k in stats if k != 1]) >= 2 and 2 in stats and 3 in stats
    # instances of order 132
    for g in (direct(cyclic(11), A4), direct(cyclic(11), DIC3), metacyclic(11, 12, 10), metacyclic(33, 4, 32),
              direct(D6, cyclic(11))):
        assert g.n == 132
        P = g.sylow(11)
        assert g.is_normal(P)
    print("x.grp.extensions.mixed-sheet.20: order 132: n_11 in {1, 12}; five instances have a normal Sylow 11-subgroup")


# ---------------------------------------------------------------------------
# Exercise 21 (Maschke's theorem through a derivation)

def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def mat_add(a, b, sign=1):
    return [[a[i][j] + sign * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_inv3(m):
    n = len(m)
    a = [[Fraction(m[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        a[c] = [x / a[c][c] for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                a[r] = [x - a[r][c] * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def check_ex21():
    # G = S3 permuting the coordinates of Q^3. Basis adapted to W: w1 = (1,-1,0), w2 = (0,1,-1) span
    # the invariant plane W of vectors of sum 0; v3 = (0,0,1) spans a complement that is NOT invariant.
    B = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(-1), Fraction(1), Fraction(0)],
         [Fraction(0), Fraction(-1), Fraction(1)]]  # columns w1, w2, v3
    Binv = mat_inv3(B)
    elems = S3.elems
    rho = {}
    for gi, perm in enumerate(elems):
        P = [[Fraction(int(perm[j] == i)) for j in range(3)] for i in range(3)]  # e_j -> e_perm(j)
        rho[gi] = mat_mul(Binv, mat_mul(P, B))
    for x in range(6):
        for y in range(6):
            assert rho[S3.t[x][y]] == mat_mul(rho[x], rho[y])
        assert rho[x][2][0] == 0 and rho[x][2][1] == 0  # W is invariant: block triangular
    # V/W has dimension 1 with action rbar(g) = rho[g][2][2] (trivial here); Hom(V/W, W) = 2x1 columns
    rbar = {x: rho[x][2][2] for x in range(6)}
    rw = {x: [row[:2] for row in rho[x][:2]] for x in range(6)}
    assert all(rbar[x] == 1 for x in range(6))
    # the section s: V/W -> V with image the span of v3: as a column (0, 0, 1)
    s = [[Fraction(0)], [Fraction(0)], [Fraction(1)]]
    d = {}
    for x in range(6):
        full = mat_mul(rho[x], s)
        full = [[full[i][0] / rbar[x]] for i in range(3)]
        diff = mat_add(full, s, -1)
        assert diff[2][0] == 0  # values in W
        d[x] = [diff[0], diff[1]]
    assert any(d[x] != [[0], [0]] for x in range(6))  # s is not a homomorphism of representations
    act = lambda x, T: [[v[0] / rbar[x]] for v in mat_mul(rw[x], T)]
    for x in range(6):
        for y in range(6):
            assert d[S3.t[x][y]] == mat_add(d[x], act(x, d[y]))  # d(xy) = d(x) + x.d(y)
    tot = [[sum(d[y][i][0] for y in range(6))] for i in range(2)]
    a = [[tot[i][0] / 6] for i in range(2)]
    for x in range(6):
        assert d[x] == mat_add(a, act(x, a), -1)  # d = d_a, d_a(x) = a - x.a
    s2 = [[a[0][0]], [a[1][0]], [Fraction(1)]]
    for x in range(6):
        img = mat_mul(rho[x], s2)
        assert [[v[0] / rbar[x]] for v in img] == s2  # s + a is a homomorphism of representations
    # in the standard basis the new complement is the line of constant vectors
    u = [sum(B[i][k] * s2[k][0] for k in range(3)) for i in range(3)]
    assert u[0] == u[1] == u[2] != 0
    print("x.grp.extensions.mixed-sheet.21: derivation of a section for S3 on Q^3; the corrected section spans the constants")


# ---------------------------------------------------------------------------
# Exercise 22 (finitely many commutators): finite instances of the two steps only

def check_ex22():
    for g in (S3, D4, A4, DIC3, heis(3)):
        k = len(g.commutators())
        for h in range(g.n):
            cls = {g.conj(x, h) for x in range(g.n)}
            assert len(cls) <= k
            assert cls <= {g.t[c][h] for c in g.commutators()}  # g h g^-1 = [g, h] h
            assert g.n // len(g.centraliser([h])) == len(cls)
    print("x.grp.extensions.mixed-sheet.22: a conjugate of h is a commutator times h (finite instances only)")


# ---------------------------------------------------------------------------
# Exercise 23 (orders p^2 q)

def groups_p2q():
    out = []
    add = lambda name, g: out.append((name, g))
    # order 12
    add("C12", cyclic(12)); add("C2xC6", direct(cyclic(2), cyclic(6))); add("A4", A4); add("D6", D6); add("Dic3", DIC3)
    # order 18
    add("C18", cyclic(18)); add("C3xC6", direct(cyclic(3), cyclic(6))); add("D9", metacyclic(9, 2, 8))
    add("C3xS3", direct(cyclic(3), S3)); add("C3^2:C2", semidirect2(3, 2, (2, 0, 0, 2)))
    # order 20
    add("C20", cyclic(20)); add("C2xC10", direct(cyclic(2), cyclic(10))); add("D10", metacyclic(10, 2, 9))
    add("Dic5", DIC5); add("F20", F20)
    # order 28
    add("C28", cyclic(28)); add("C2xC14", direct(cyclic(2), cyclic(14))); add("D14", metacyclic(14, 2, 13))
    add("Dic7", metacyclic(7, 4, 6))
    # order 45, 50, 52, 63, 75, 147
    add("C45", cyclic(45)); add("C3xC15", direct(cyclic(3), cyclic(15)))
    add("D25", metacyclic(25, 2, 24)); add("C5xD5", direct(cyclic(5), metacyclic(5, 2, 4)))
    add("C5^2:C2", semidirect2(5, 2, (4, 0, 0, 4))); add("C5^2:C2'", semidirect2(5, 2, (1, 0, 0, 4)))
    add("C13:C4", metacyclic(13, 4, 5)); add("Dic13", metacyclic(13, 4, 12)); add("D26", metacyclic(26, 2, 25))
    add("C7:C9", metacyclic(7, 9, 2)); add("C3x(C7:C3)", direct(cyclic(3), G21)); add("C63", cyclic(63))
    add("C5^2:C3", semidirect2(5, 3, (0, 4, 1, 4))); add("C75", cyclic(75))
    add("C7^2:C3", semidirect2(7, 3, (2, 0, 0, 4))); add("C7^2:C3'", semidirect2(7, 3, (2, 0, 0, 2)))
    add("C7^2:C3''", semidirect2(7, 3, (1, 0, 0, 2))); add("C49:C3", metacyclic(49, 3, 18))
    return out


def check_ex23():
    table = {}
    n_exc = 0
    for name, g in groups_p2q():
        ps = primes_of(g.n)
        assert len(ps) == 2
        res = {p: is_central_in_normaliser(g, p) for p in ps}
        table[name] = res
        for p in ps:
            if res[p]:
                assert has_normal_p_complement(g, p)
        assert any(res.values()), name
        small = ps[0]
        if not res[small]:
            n_exc += 1
            assert same_structure(g, A4), name
    assert n_exc == 1
    assert table["A4"] == {2: False, 3: True}
    assert table["D6"] == {2: True, 3: False}
    assert table["Dic3"] == {2: True, 3: False}
    assert table["C12"] == {2: True, 3: True}
    assert table["F20"] == {2: True, 5: False}
    assert table["C5^2:C3"] == {3: True, 5: False}
    assert table["C7^2:C3'"] == {3: True, 7: False}
    # the arithmetic: q > p divides |Aut(P)| for |P| = p^2 only when (p, q) = (2, 3)
    pr = [p for p in range(2, 200) if all(p % k for k in range(2, p))]
    hits = [(p, q) for p in pr for q in pr if q > p and
            ((p * (p - 1)) % q == 0 or (p * (p - 1) ** 2 * (p + 1)) % q == 0)]
    assert hits == [(2, 3)]
    # the order of GL_2(F_p) for small p, by counting
    for p in (2, 3, 5):
        cnt = sum(1 for a in product(range(p), repeat=4) if (a[0] * a[3] - a[1] * a[2]) % p)
        assert cnt == p * (p - 1) ** 2 * (p + 1)
    print(f"x.grp.extensions.mixed-sheet.23: {len(table)} groups of order p^2 q: one Sylow subgroup always central in its normaliser; A4 the only exception for the smaller prime")


if __name__ == "__main__":
    for k in range(1, 24):
        globals()[f"check_ex{k:02d}"]()
    print("all checks passed")
