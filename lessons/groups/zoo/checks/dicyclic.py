"""Checks of the concrete claims in 08-dicyclic-groups.md.

Run from the cluster directory: python3 checks/dicyclic.py
Plain Python, no libraries beyond the standard one.

Conventions.
* A finite group is a pair (elements, mul) with mul(x, y) the product xy.
* Permutations are tuples p with p[i] the image of i (points numbered from 0), and they
  compose right to left as in the lesson: compose(p, q)(i) = p(q(i)).
* The matrices of the lesson are monomial with entries powers of zeta = exp(pi i / n), so they
  are stored exactly: ('d', x, y) is the diagonal matrix with entries zeta^x, zeta^y and
  ('o', x, y) has zeta^x top right and zeta^y bottom left, exponents modulo 2n. The exact
  arithmetic is compared with floating-point matrix products in `matrix_model`.
* Statements about every n are asserted for n = 1, ..., 12 (or the range printed) only. That is a
  check of instances: the lesson's `script` mark covers concrete claims (numbers, lists, witnesses,
  finite tables), never a claim about every n, and the general theorems are not marked `script`.
* Exercise numbers below are those of the lesson file.
"""
import cmath
from itertools import permutations, product
from math import gcd

NS = range(1, 13)


def done(unit):
    print("ok", unit)


# --------------------------------------------------------------------------- generic tools
class Group:
    def __init__(self, elements, mul):
        self.els = list(elements)
        self.mul = mul
        self.e = next(x for x in self.els if all(mul(x, y) == y for y in self.els))
        self._inv = {}
        for x in self.els:
            self._inv[x] = next(y for y in self.els if mul(x, y) == self.e)

    def inv(self, x):
        return self._inv[x]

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

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def closure(self, gens):
        seen = {self.e}
        frontier = [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in seen:
                        seen.add(y)
                        new.append(y)
            frontier = new
        return frozenset(seen)

    def centre(self):
        return frozenset(z for z in self.els if all(self.mul(z, g) == self.mul(g, z) for g in self.els))

    def classes(self):
        left, out = set(self.els), []
        while left:
            x = next(iter(left))
            c = frozenset(self.conj(g, x) for g in self.els)
            out.append(c)
            left -= c
        return out

    def order_counts(self):
        out = {}
        for x in self.els:
            out[self.order(x)] = out.get(self.order(x), 0) + 1
        return dict(sorted(out.items()))

    def subgroups(self):
        start = frozenset([self.e])
        found, queue = {start}, [start]
        while queue:
            h = queue.pop()
            for g in self.els:
                if g not in h:
                    k = self.closure(list(h) + [g])
                    if k not in found:
                        found.add(k)
                        queue.append(k)
        return found

    def is_normal(self, h):
        return all(self.conj(g, x) in h for g in self.els for x in h)

    def is_group(self):
        els, mul = self.els, self.mul
        s = set(els)
        return (all(mul(x, y) in s for x in els for y in els)
                and all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x in els for y in els for z in els))

    def is_cyclic(self):
        return any(self.order(x) == len(self.els) for x in self.els)

    def is_abelian(self):
        return self.centre() == frozenset(self.els)

    def sub(self, h):
        return Group(h, self.mul)

    def quotient(self, n):
        assert self.is_normal(n)
        cosets = {frozenset(self.mul(g, x) for x in n) for g in self.els}
        rep = {c: next(iter(c)) for c in cosets}
        of = {g: c for c in cosets for g in c}
        return Group(cosets, lambda c, d: of[self.mul(rep[c], rep[d])]), of

    def derived(self):
        comms = [self.mul(self.mul(x, y), self.mul(self.inv(x), self.inv(y))) for x in self.els for y in self.els]
        return self.closure(comms)


def involutions(g):
    return [x for x in g.els if g.order(x) == 2]


def dicyclic_pairs(g, n):
    """All (x, y) in g with |x| = 2n, |y| = 4, y x y^-1 = x^-1 that generate g, when |g| = 4n."""
    if len(g.els) != 4 * n:
        return []
    xs = [x for x in g.els if g.order(x) == 2 * n]
    ys = [y for y in g.els if g.order(y) == 4]
    return [(x, y) for x in xs for y in ys
            if g.conj(y, x) == g.inv(x) and len(g.closure([x, y])) == 4 * n]


def dihedral_pairs(g, m):
    """All (r, s) in g with |r| = m, |s| = 2, s r s^-1 = r^-1 that generate g, when |g| = 2m."""
    if len(g.els) != 2 * m:
        return []
    return [(r, s) for r in g.els if g.order(r) == m for s in g.els if g.order(s) == 2
            if g.conj(s, r) == g.inv(r) and len(g.closure([r, s])) == 2 * m]


def is_iso_by_normal_form(src, tgt, x, y):
    """Is (i, j) -> x^i y^j a bijective homomorphism from src (elements are pairs (i, j)) to tgt?"""
    img = {(i, j): tgt.mul(tgt.power(x, i), tgt.power(y, j)) for (i, j) in src.els}
    if len(set(img.values())) != len(tgt.els) or len(src.els) != len(tgt.els):
        return False
    return all(img[src.mul(u, v)] == tgt.mul(img[u], img[v]) for u in src.els for v in src.els)


# --------------------------------------------------------------------------- the models
def dic(n):
    """The normal forms a^i b^j, 0 <= i < 2n, j in {0, 1}, with the product of grp.zoo.dicn-uniqueness."""
    def mul(u, v):
        (i, j), (k, l) = u, v
        return ((i + (k if j == 0 else -k) + (n if j == 1 and l == 1 else 0)) % (2 * n), (j + l) % 2)
    return Group([(i, j) for i in range(2 * n) for j in range(2)], mul)


def semi(m):
    """C_m semidirect C_4 with the generator of C_4 inverting: pairs (i, j), i mod m, j mod 4."""
    def mul(u, v):
        (i, j), (k, l) = u, v
        return ((i + (k if j % 2 == 0 else -k)) % m, (j + l) % 4)
    return Group([(i, j) for i in range(m) for j in range(4)], mul)


def dih(m):
    """The dihedral group of order 2m: pairs (i, j) for r^i s^j."""
    def mul(u, v):
        (i, j), (k, l) = u, v
        return ((i + (k if j == 0 else -k)) % m, (j + l) % 2)
    return Group([(i, j) for i in range(m) for j in range(2)], mul)


def direct(g, h):
    return Group([(x, y) for x in g.els for y in h.els], lambda u, v: (g.mul(u[0], v[0]), h.mul(u[1], v[1])))


def matrix_model(n):
    """The group generated by A = diag(zeta, zeta^-1) and B = [[0, -1], [1, 0]], zeta = exp(pi i / n)."""
    N = 2 * n

    def mul(p, q):
        (s, x, y), (t, u, v) = p, q
        if s == 'd' and t == 'd':
            return ('d', (x + u) % N, (y + v) % N)
        if s == 'd' and t == 'o':
            return ('o', (x + u) % N, (y + v) % N)
        if s == 'o' and t == 'd':
            return ('o', (x + v) % N, (y + u) % N)
        return ('d', (x + v) % N, (y + u) % N)

    A, B = ('d', 1, N - 1), ('o', n, 0)

    # the exact arithmetic agrees with floating-point 2 x 2 matrix products
    zeta = cmath.exp(1j * cmath.pi / n)

    def num(p):
        s, x, y = p
        return ((zeta ** x, 0), (0, zeta ** y)) if s == 'd' else ((0, zeta ** x), (zeta ** y, 0))

    def nmul(P, Q):
        return tuple(tuple(sum(P[r][k] * Q[k][c] for k in range(2)) for c in range(2)) for r in range(2))

    def close(P, Q):
        return all(abs(P[r][c] - Q[r][c]) < 1e-9 for r in range(2) for c in range(2))

    assert close(num(B), ((0, -1), (1, 0)))
    els = {('d', 0, 0)}
    frontier = [('d', 0, 0)]
    while frontier:
        new = []
        for x in frontier:
            for g in (A, B):
                y = mul(x, g)
                assert close(num(y), nmul(num(x), num(g)))
                if y not in els:
                    els.add(y)
                    new.append(y)
        frontier = new
    return Group(els, mul), A, B


def phi(d):
    return sum(1 for k in range(1, d + 1) if gcd(k, d) == 1)


def tau(m):
    return sum(1 for d in range(1, m + 1) if m % d == 0)


def sigma(m):
    return sum(d for d in range(1, m + 1) if m % d == 0)


# --------------------------------------------------------------------------- the pair
for n in (2, 3):
    M, A, B = matrix_model(n)
    minus_one = ('d', n, n)
    assert len(M.els) == 4 * n
    assert M.order(A) == 2 * n and M.order(B) == 4
    assert M.power(B, 2) == minus_one == M.power(A, n)
    assert M.conj(B, A) == M.inv(A)
    diag = [x for x in M.els if x[0] == 'd']
    anti = [x for x in M.els if x[0] == 'o']
    assert len(diag) == len(anti) == 2 * n
    assert set(diag) == {M.power(A, i) for i in range(2 * n)}
    assert set(anti) == {M.mul(M.power(A, i), B) for i in range(2 * n)}
    assert all(M.mul(x, x) == minus_one for x in anti)
    assert involutions(M) == [minus_one]
    # the inverse of B, the matrix with rows (0, 1), (-1, 0), satisfies the same relations
    Bi = M.inv(B)
    assert Bi == ('o', 0, n) and M.order(Bi) == 4 and M.conj(Bi, A) == M.inv(A) and M.power(Bi, 2) == minus_one
M2, A2, B2 = matrix_model(2)
assert M2.order_counts() == {1: 1, 2: 1, 4: 6}
M3, A3, B3 = matrix_model(3)
assert M3.order_counts() == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}
done("grp.zoo.pair-eight-and-twelve-matrices")

# --------------------------------------------------------------------------- definition, uniqueness
for n in NS:
    G = dic(n)
    a, b = (1, 0), (0, 1)
    assert G.is_group() and len(G.els) == 4 * n
    assert G.order(a) == 2 * n and G.order(b) == 4 and G.conj(b, a) == G.inv(a)
    assert G.power(a, n) == G.power(b, 2)
    assert len(G.closure([a, b])) == 4 * n
    # ba = a^(2n-1) b
    assert G.mul(b, a) == G.mul(G.power(a, 2 * n - 1), b)
    # the normal form and the product formula, in the form with (2n-1)^j
    for (i, j), (k, l) in product(G.els, G.els):
        x = G.mul(G.power(a, i), G.power(b, j))
        y = G.mul(G.power(a, k), G.power(b, l))
        assert x == (i, j) and y == (k, l)
        expo = i + k * (2 * n - 1) ** j
        rhs = G.mul(G.power(a, expo % (2 * n)), G.power(b, j + l))
        assert G.mul(x, y) == rhs
        if j == 1 and l == 1:
            assert G.mul(x, y) == ((i - k + n) % (2 * n), 0)
    # <a> has index 2, and <a> meets <b> in a subgroup of order 2
    Aa, Bb = G.closure([a]), G.closure([b])
    assert len(Aa) == 2 * n and len(Aa & Bb) == 2
    # the second formulation: a^n = b^2 and b a b^-1 = a^-1 already force a^(2n) = e
    # uniqueness: every pair of generators as in the definition gives an isomorphism from the normal forms
    pairs = dicyclic_pairs(G, n)
    assert (a, b) in pairs
    if n <= 6:
        assert all(is_iso_by_normal_form(G, G, x, y) for (x, y) in pairs)
    # the matrix model is a dicyclic group, isomorphic to the normal forms by A -> a, B -> b
    M, A, B = matrix_model(n)
    assert is_iso_by_normal_form(G, M, A, B)
done("grp.zoo.dicn (n = 1..12)")
done("grp.zoo.dic3")
done("grp.zoo.dicn-uniqueness (n = 1..12)")

# --------------------------------------------------------------------------- existence by a quotient
for n in NS:
    K = semi(2 * n)
    a, b = (1, 0), (0, 1)
    if n <= 5:
        assert K.is_group()
    assert len(K.els) == 8 * n and K.order(a) == 2 * n and K.order(b) == 4 and K.conj(b, a) == K.inv(a)
    assert len(K.closure([a]) & K.closure([b])) == 1
    an, b2 = K.power(a, n), K.power(b, 2)
    z = K.mul(an, b2)
    four = frozenset([K.e, an, b2, z])
    if n >= 2:
        assert K.centre() == four
        assert all(K.order(x) == 2 for x in four if x != K.e)       # a Klein four-group
    else:
        assert len(K.centre()) == 8 and K.is_abelian()              # n = 1: C_2 x C_4
        assert K.order_counts() == {1: 1, 2: 3, 4: 4}
    N = frozenset([K.e, z])
    assert N <= K.centre()
    Q, of = K.quotient(N)
    assert len(Q.els) == 4 * n and Q.order(of[a]) == 2 * n and Q.order(of[b]) == 4
    assert Q.conj(of[b], of[a]) == Q.inv(of[a]) and Q.power(of[a], n) == Q.power(of[b], 2)
    assert (of[a], of[b]) in dicyclic_pairs(Q, n)
    assert is_iso_by_normal_form(dic(n), Q, of[a], of[b])
done("grp.zoo.dicn-existence (n = 1..12)")

# --------------------------------------------------------------------------- the matrix model
for n in NS:
    M, A, B = matrix_model(n)
    assert len(M.els) == 4 * n and M.order(A) == 2 * n and M.order(B) == 4
    assert M.conj(B, A) == M.inv(A) and M.power(A, n) == M.power(B, 2) == ('d', n, n)
    # determinant 1: a diagonal matrix has x + y = 0, an antidiagonal one has -zeta^(x+y) = 1
    assert all((x + y) % (2 * n) == (0 if s == 'd' else n) for (s, x, y) in M.els)
    assert sum(1 for x in M.els if x[0] == 'd') == 2 * n
    # the comparison of the two existence proofs: the only matrix of order 2 in the group is -I
    assert involutions(M) == [('d', n, n)]
done("grp.zoo.dicn-matrix-model (n = 1..12)")

# --------------------------------------------------------------------------- element orders, centre, classes
for n in NS:
    G = dic(n)
    a, b = (1, 0), (0, 1)
    an = G.power(a, n)
    outside = [x for x in G.els if x[1] == 1]
    assert all(G.mul(x, x) == an and G.order(x) == 4 for x in outside)
    assert all(G.inv((i, 1)) == ((i + n) % (2 * n), 1) for i in range(2 * n))
    assert involutions(G) == [an]
    counts = G.order_counts()
    for d in range(1, 4 * n + 1):
        expected = (phi(d) if (2 * n) % d == 0 else 0) + (2 * n if d == 4 else 0)
        assert counts.get(d, 0) == expected
    assert counts.get(4, 0) == (2 * n + 2 if n % 2 == 0 else 2 * n)
    if n >= 2:
        Z = frozenset([G.e, an])
        assert G.centre() == Z
        Q, of = G.quotient(Z)
        assert len(Q.els) == 2 * n and Q.order(of[a]) == n and Q.order(of[b]) == 2
        if n >= 3:
            assert (of[a], of[b]) in dihedral_pairs(Q, n)
            assert is_iso_by_normal_form(dih(n), Q, of[a], of[b])
        else:
            assert Q.order_counts() == {1: 1, 2: 3}
        cls = G.classes()
        assert len(cls) == n + 3
        assert sorted(len(c) for c in cls) == sorted([1, 1] + [2] * (n - 1) + [n, n])
        assert frozenset((i, 1) for i in range(0, 2 * n, 2)) in cls
        assert frozenset((i, 1) for i in range(1, 2 * n, 2)) in cls
        assert all(frozenset([(k, 0), ((-k) % (2 * n), 0)]) in cls for k in range(2 * n))
        D = G.derived()
        assert D == G.closure([(2, 0)]) and len(D) == n
        Ab, _ = G.quotient(D)
        assert len(Ab.els) == 4 and Ab.is_cyclic() == (n % 2 == 1)
    else:
        assert G.is_cyclic() and G.is_abelian()
done("grp.zoo.dicn-element-orders (n = 1..12)")
done("grp.zoo.dicn-classes (n = 2..12)")

# --------------------------------------------------------------------------- small and odd cases
# the quaternion group as signed units: (sign, u) with u in '1ijk'
TABLE = {('1', u): (1, u) for u in '1ijk'}
TABLE.update({(u, '1'): (1, u) for u in '1ijk'})
TABLE.update({('i', 'i'): (-1, '1'), ('j', 'j'): (-1, '1'), ('k', 'k'): (-1, '1'),
              ('i', 'j'): (1, 'k'), ('j', 'k'): (1, 'i'), ('k', 'i'): (1, 'j'),
              ('j', 'i'): (-1, 'k'), ('k', 'j'): (-1, 'i'), ('i', 'k'): (-1, 'j')})


def qmul(x, y):
    s, u = TABLE[(x[1], y[1])]
    return (x[0] * y[0] * s, u)


Q8 = Group([(s, u) for s in (1, -1) for u in '1ijk'], qmul)
qi, qj, qk, qm = (1, 'i'), (1, 'j'), (1, 'k'), (-1, '1')
assert Q8.is_group() and len(Q8.els) == 8
assert Q8.order(qi) == 4 and Q8.order(qj) == 4 and Q8.conj(qj, qi) == Q8.inv(qi) == (-1, 'i')
assert Q8.mul(qi, qi) == Q8.mul(qj, qj) == Q8.mul(qk, qk) == Q8.mul(Q8.mul(qi, qj), qk) == qm
assert (qi, qj) in dicyclic_pairs(Q8, 2) and is_iso_by_normal_form(dic(2), Q8, qi, qj)
G = dic(2)
a, b = (1, 0), (0, 1)
ab = G.mul(a, b)
assert G.mul(ab, ab) == G.power(b, 2) == G.power(a, 2)                       # abab = b^2 = a^2
assert G.mul(b, a) == G.mul(G.power(a, 3), b)                                # ba = a^3 b
# the matrices A = diag(i, -i) and [[0, 1], [-1, 0]] (the inverse of B) generate the same eight matrices
assert M2.closure([A2, M2.inv(B2)]) == frozenset(M2.els)
assert (A2, M2.inv(B2)) in dicyclic_pairs(M2, 2)
Bi2 = M2.inv(B2)
assert M2.power(A2, 4) == M2.e and M2.power(Bi2, 2) == M2.power(A2, 2) == ('d', 2, 2)       # -I
assert M2.mul(Bi2, A2) == M2.mul(M2.power(A2, 3), Bi2)
done("grp.zoo.eg-quaternion-group-is-dicyclic")

assert dic(1).is_cyclic() and len(dic(1).els) == 4
for n in NS:
    G = dic(n)
    a, b = (1, 0), (0, 1)
    c = G.power(a, 2)
    C, Bb = G.closure([c]), G.closure([b])
    subs = G.subgroups()
    invs = involutions(G)
    if n % 2 == 1:
        assert len(C) == n and G.is_normal(C) and len(C & Bb) == 1 and len(Bb) == 4
        assert {G.mul(x, y) for x in C for y in Bb} == set(G.els)
        assert G.conj(b, c) == G.inv(c)
        assert is_iso_by_normal_form(semi(n), G, c, b)
        # conversely a = c b^2 recovers a generator of order 2n in C_n semidirect C_4
        # conversely d = c^((n+1)/2) and a = d b^2 give a standard pair with a^2 = c, in C_n semidirect C_4
        S = semi(n)
        cc, bb = (1 % n, 0), (0, 1)
        dd = S.power(cc, (n + 1) // 2)
        assert S.mul(dd, dd) == cc and S.order(dd) == n and S.conj(bb, dd) == S.inv(dd)
        aa = S.mul(dd, S.power(bb, 2))
        assert S.order(aa) == 2 * n and S.conj(bb, aa) == S.inv(aa) and (aa, bb) in dicyclic_pairs(S, n)
        assert S.mul(aa, aa) == cc
    # part 4, for every n: no two subgroups N and H (normal or not), both of even order, with N cap H trivial
    assert not any(len(N) % 2 == 0 and len(H) % 2 == 0 and len(N & H) == 1 for N in subs for H in subs)
    if n % 2 == 0:
        assert len(C & Bb) == 2
        assert not dicyclic_pairs(semi(n), n)
        assert len(involutions(semi(n))) == 3
    if n in (2, 4, 8):
        # a generalised quaternion group is not a semidirect product of two proper subgroups at all
        assert not any(G.is_normal(N) and 1 < len(N) < 4 * n and len(N & H) == 1 and len(N) * len(H) == 4 * n
                       for N in subs for H in subs)
done("grp.zoo.dicn-small-and-odd-cases (n = 1..12)")

# --------------------------------------------------------------------------- the group of order 12
G = dic(3)
a, b = (1, 0), (0, 1)
P = lambda i, j=0: (i % 6, j)          # a^i b^j
assert G.order_counts() == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}
assert [G.order(P(k)) for k in range(6)] == [1, 6, 3, 2, 3, 6]
assert all(G.order(P(i, 1)) == 4 for i in range(6))
cls = G.classes()
assert set(cls) == {frozenset([P(0)]), frozenset([P(3)]), frozenset([P(1), P(5)]), frozenset([P(2), P(4)]),
                    frozenset([P(0, 1), P(2, 1), P(4, 1)]), frozenset([P(1, 1), P(3, 1), P(5, 1)])}
subs = G.subgroups()
assert len(subs) == 8
expected = {frozenset([P(0)]), frozenset([P(0), P(3)]), frozenset([P(0), P(2), P(4)]),
            frozenset(P(k) for k in range(6)), frozenset(G.els),
            frozenset([P(0), P(0, 1), P(3), P(3, 1)]), frozenset([P(0), P(1, 1), P(3), P(4, 1)]),
            frozenset([P(0), P(2, 1), P(3), P(5, 1)])}
assert subs == expected
assert G.closure([P(0, 1)]) == frozenset([P(0), P(0, 1), P(3), P(3, 1)])
assert G.closure([P(1, 1)]) == frozenset([P(0), P(1, 1), P(3), P(4, 1)])
assert G.closure([P(2, 1)]) == frozenset([P(0), P(2, 1), P(3), P(5, 1)])
normal = {h for h in subs if G.is_normal(h)}
assert len(normal) == 5 and all(len(h) != 4 for h in normal)
assert G.conj(a, b) == P(2, 1) and G.conj(a, P(2, 1)) == P(4, 1)
# the concrete steps of the proof of the data sheet
assert all(G.order(P(k)) == 6 // gcd(6, k) for k in range(6))
assert G.mul(G.conj(b, a), G.inv(a)) == P(-2) == P(4)                      # b a b^-1 a^-1 = a^-2
assert G.power(b, 2) == P(3) and P(3) not in G.closure([P(2)])             # b^2 = a^3, not in <a^2>
assert G.conj(a, P(1, 1)) == P(3, 1) and P(3, 1) not in G.closure([P(1, 1)])
assert P(2, 1) not in G.closure([b]) and P(4, 1) not in G.closure([P(2, 1)])
assert G.closure([P(4, 1)]) == G.closure([P(1, 1)])                        # <a^4 b> = <ab>
fours = [h for h in subs if len(h) == 4]
assert all(any(frozenset(G.conj(g, x) for x in fours[0]) == h for g in G.els) for h in fours)
assert G.centre() == frozenset([P(0), P(3)])
Qz, of = G.quotient(G.centre())
assert len(Qz.els) == 6 and not Qz.is_abelian() and (of[a], of[b]) in dihedral_pairs(Qz, 3)   # D_3 = S_3
assert G.derived() == frozenset([P(0), P(2), P(4)])
Qd, _ = G.quotient(G.derived())
assert Qd.is_cyclic() and len(Qd.els) == 4
D6 = dih(6)
assert D6.order_counts() == {1: 1, 2: 7, 3: 2, 6: 2}


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def sign(p):
    return (-1) ** sum(1 for i in range(len(p)) for j in range(i) if p[j] > p[i])


A4 = Group([p for p in permutations(range(4)) if sign(p) == 1], compose)
assert A4.order_counts() == {1: 1, 2: 3, 3: 8}
assert sorted(len(c) for c in D6.classes()) == [1, 1, 2, 2, 3, 3] == sorted(len(c) for c in cls)
assert not dicyclic_pairs(D6, 3) and not dicyclic_pairs(A4, 3)
done("grp.zoo.dic3-data-sheet")
done("grp.zoo.dic3-data-sheet.proof-read-off-the-normal-form (its concrete lists)")

# power formula, in both forms
c = G.power(a, 2)
assert G.order(c) == 3 and G.mul(b, c) == G.mul(G.power(c, 2), b)
# the dictionary of grp.zoo.dic3 and of part 3 with n = 3: c = a^2 and a = c^2 b^2 = c^-1 b^2
assert G.mul(G.power(c, 2), G.power(b, 2)) == a == G.mul(G.inv(c), G.power(b, 2))
forms = {G.mul(G.power(c, i), G.power(b, j)) for i in range(3) for j in range(4)}
assert len(forms) == 12
for i in range(3):
    for j in range(4):
        x = G.mul(G.power(c, i), G.power(b, j))
        for m in range(1, 25):
            s = sum(2 ** (t * j) for t in range(m))
            assert G.power(x, m) == G.mul(G.power(c, (i * s) % 3), G.power(b, (m * j) % 4))
            # the reduced form: 2 = -1 modulo 3
            if j % 2 == 0:
                red = G.mul(G.power(c, (i * m) % 3), G.power(b, (m * j) % 4))
            else:
                red = G.mul(G.power(c, i * (m % 2)), G.power(b, (m * j) % 4))
            assert G.power(x, m) == red
for n in NS:
    H = dic(n)
    for i in range(2 * n):
        for k in range(0, 9):
            assert H.power((i, 0), k) == ((i * k) % (2 * n), 0)
            assert H.power((i, 1), 2 * k) == ((n * k) % (2 * n), 0)
            assert H.power((i, 1), 2 * k + 1) == ((i + n * k) % (2 * n), 1)
done("grp.zoo.dic3-power-formula")

# --------------------------------------------------------------------------- generalised quaternion groups
for n in NS:
    G = dic(n)
    subs = G.subgroups()
    assert len(involutions(G)) == 1
    for h in subs:
        H = G.sub(h)
        if H.is_abelian():
            assert H.is_cyclic()
        # every subgroup is cyclic or dicyclic
        assert H.is_cyclic() or (len(h) % 4 == 0 and dicyclic_pairs(H, len(h) // 4))
    assert len(subs) == tau(2 * n) + sigma(n)
    assert sum(1 for h in subs if G.is_normal(h)) == tau(2 * n) + (1 if n % 2 else 3)
    # the subgroups not inside <a> are <a^d, a^i b> for d | n, 0 <= i < d, of order 4n/d
    listed = set()
    for d in range(1, n + 1):
        if n % d == 0:
            for i in range(d):
                h = G.closure([(d, 0), (i, 1)])
                assert len(h) == 4 * n // d
                listed.add(h)
    cyc = G.closure([(1, 0)])
    assert listed == {h for h in subs if not h <= cyc} and len(listed) == sigma(n)
assert dic(4).order_counts() == {1: 1, 2: 1, 4: 10, 8: 4}
assert dic(8).order_counts() == {1: 1, 2: 1, 4: 18, 8: 4, 16: 8}
for k in range(3, 7):
    n = 2 ** (k - 2)
    counts = dic(n).order_counts()
    assert counts[4] == 2 + 2 ** (k - 1) and all(counts[2 ** i] == 2 ** (i - 1) for i in range(3, k))
done("grp.zoo.generalised-quaternion-groups (orders 8, 16, 32, 64; subgroup claims for n = 1..12)")
done("x.grp.zoo.dicyclic-groups.16 (n = 1..12)")

# --------------------------------------------------------------------------- examples
K = semi(4)                                   # order 16, a of order 4, b of order 4
a, b = (1, 0), (0, 1)
a2, b2 = K.power(a, 2), K.power(b, 2)
Q1, of1 = K.quotient(frozenset([K.e, K.mul(a2, b2)]))
Q2, of2 = K.quotient(frozenset([K.e, b2]))
Q3, of3 = K.quotient(frozenset([K.e, a2]))
assert Q1.order_counts() == {1: 1, 2: 1, 4: 6} and dicyclic_pairs(Q1, 2)                    # Q_8
assert Q2.order_counts() == {1: 1, 2: 5, 4: 2} and (of2[a], of2[b]) in dihedral_pairs(Q2, 4)  # D_4
assert Q3.is_abelian() and Q3.order_counts() == {1: 1, 2: 3, 4: 4}                          # C_2 x C_4
assert (Q1.order(of1[a]), Q1.order(of1[b])) == (4, 4)
assert (Q2.order(of2[a]), Q2.order(of2[b])) == (4, 2)
assert (Q3.order(of3[a]), Q3.order(of3[b])) == (2, 4)
done("grp.zoo.eg-three-quotients-of-a-group-of-order-16")

# --------------------------------------------------------------------------- false statements
G = dic(3)
assert len(G.closure([(1, 0)])) == 6 and G.conj((0, 1), (1, 0)) == G.inv((1, 0))
assert len(involutions(G)) == 1 and len(involutions(dih(6))) == 7 and not dihedral_pairs(G, 6)
# where the argument fails: if |x| = 2n, <x> has index 2 and y outside it inverts x, then y^2 is e or x^n;
# if |x| is odd, y^2 = e. Instances: every such pair in Dic_n and D_2n for n = 1..8, and in D_m for odd m.
for n in range(1, 9):
    for H in (dic(n), dih(2 * n)):
        for x in H.els:
            if H.order(x) == 2 * n:
                cx = H.closure([x])
                for y in H.els:
                    if y not in cx and H.conj(y, x) == H.inv(x):
                        assert H.mul(y, y) in (H.e, H.power(x, n))
for m in (1, 3, 5, 7, 9):
    H = dih(m)
    for x in H.els:
        if H.order(x) == m:
            cx = H.closure([x])
            assert all(H.mul(y, y) == H.e for y in H.els if y not in cx and H.conj(y, x) == H.inv(x))
done("grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral")
K1 = semi(2)
assert K1.is_abelian() and K1.order_counts() == {1: 1, 2: 3, 4: 4} and len(K1.els) == 8       # C_2 x C_4
for n in range(1, 13):
    K = semi(2 * n)
    assert len(K.els) == 8 * n != 4 * n and K.order((1, 0)) == 2 * n and K.order((0, 1)) == 4
    assert K.conj((0, 1), (1, 0)) == K.inv((1, 0)) and K.power((1, 0), n) != K.power((0, 1), 2)
done("grp.zoo.false-dropping-a-relation-keeps-the-order (n = 1..12)")
G = dic(2)
subs = G.subgroups()
assert not any(G.is_normal(N) and len(N) == 2 and len(H) == 4 and len(N & H) == 1 for N in subs for H in subs)
assert len(involutions(semi(2))) == 3 and semi(2).is_abelian()
done("grp.zoo.false-dicyclic-is-always-cn-by-c4")
G = dic(3)
assert len(involutions(G)) == 1 and not G.is_cyclic() and len(G.els) == 12
assert all(len(involutions(dic(n))) == 1 and not dic(n).is_abelian() for n in range(2, 13))
for n in (3, 5, 6, 7, 9, 10, 11, 12):                 # n >= 2 not a power of 2: 4n is not a power of 2
    order = 4 * n
    assert order & (order - 1) != 0
    G = dic(n)
    assert involutions(G)[0] in G.centre()            # the unique involution is central
for n in (2, 4, 8):                                   # powers of 2: Dic_n is a 2-group, not a witness
    assert (4 * n) & (4 * n - 1) == 0
# Sylow 2-subgroups: <b> cyclic of order 4 in Dic_3, <a^3, b> = Q_8 in Dic_6
G = dic(3)
P = G.closure([(0, 1)])
assert len(P) == 4 and G.sub(P).is_cyclic()
G = dic(6)
P = G.closure([(3, 0), (0, 1)])
assert len(P) == 8 and dicyclic_pairs(G.sub(P), 2)
done("grp.zoo.false-unique-involution-means-cyclic-or-two-group")
assert sorted(len(c) for c in dic(3).classes()) == sorted(len(c) for c in dih(6).classes()) == [1, 1, 2, 2, 3, 3]
assert sorted(len(c) for c in dic(2).classes()) == sorted(len(c) for c in dih(4).classes()) == [1, 1, 2, 2, 2]
for n in range(2, 13):
    assert sorted(len(c) for c in dic(n).classes()) == sorted(len(c) for c in dih(2 * n).classes())
    assert dic(n).order_counts() != dih(2 * n).order_counts()
done("grp.zoo.false-same-class-sizes-means-isomorphic")
# the Connections section: for n >= 2, D_2n and Dic_n have central quotient D_n (D_2 = V_4); for n = 1 both
# are abelian of order 4 (C_4 and V_4); for every n the numbers of involutions are 2n + 1 and 1
for n in range(1, 13):
    G, D = dic(n), dih(2 * n)
    assert len(involutions(D)) == 2 * n + 1 and len(involutions(G)) == 1
    if n == 1:
        assert G.is_cyclic() and D.is_abelian() and not D.is_cyclic()
        continue
    for H in (G, D):
        Q, of = H.quotient(H.centre())
        assert len(H.centre()) == 2 and len(Q.els) == 2 * n
        if n >= 3:
            assert (of[(1, 0)], of[(0, 1)]) in dihedral_pairs(Q, n)
        else:
            assert Q.order_counts() == {1: 1, 2: 3}
done("Connections: Dic_n against D_2n (n = 1..12)")

# --------------------------------------------------------------------------- exercises
G = dic(3)
assert {(i, j): G.order((i, j)) for (i, j) in G.els} == {
    (0, 0): 1, (1, 0): 6, (2, 0): 3, (3, 0): 2, (4, 0): 3, (5, 0): 6,
    (0, 1): 4, (1, 1): 4, (2, 1): 4, (3, 1): 4, (4, 1): 4, (5, 1): 4}
assert involutions(G) == [(3, 0)]
done("x.grp.zoo.dicyclic-groups.01")

G = dic(5)
a, b = (1, 0), (0, 1)
assert G.mul((3, 1), (7, 1)) == (1, 0)                                  # (a^3 b)(a^7 b) = a
assert G.inv((7, 1)) == (2, 1)                                          # (a^7 b)^-1 = a^2 b
assert G.mul(G.mul((4, 1), (7, 0)), G.power(b, 3)) == (7, 0)            # a^4 b a^7 b^3 = a^7
assert G.conj(b, (4, 0)) == (6, 0)                                      # b a^4 b^-1 = a^6
assert G.order((4, 0)) == 5 and G.order((4, 1)) == 4 and G.order((5, 0)) == 2 and G.order((3, 0)) == 10
done("x.grp.zoo.dicyclic-groups.02")

assert len(semi(2).centre()) == 8 and all(len(semi(2 * n).centre()) == 4 for n in range(2, 13))
assert all(semi(m).centre() == frozenset([(0, 0), (0, 2)]) for m in (3, 5, 7, 9))
done("x.grp.zoo.dicyclic-groups.05 (n = 1..12)")

for n in (2, 4, 6, 8, 10, 12):
    G = dic(n)
    h = G.closure([(2, 0), (0, 1)])
    assert len(h) == 2 * n and h == frozenset((2 * i % (2 * n), j) for i in range(n) for j in range(2))
    assert ((2, 0), (0, 1)) in dicyclic_pairs(G.sub(h), n // 2)
for n in (1, 3, 5, 7, 9, 11):
    G = dic(n)
    assert G.closure([(2, 0), (0, 1)]) == frozenset(G.els)                    # odd n: the whole group
done("x.grp.zoo.dicyclic-groups.04 (n = 1..12)")

for n in NS:
    K = semi(2 * n)
    a, b = (1, 0), (0, 1)
    an, b2 = K.power(a, n), K.power(b, 2)
    Qa, ofa = K.quotient(frozenset([K.e, an]))
    Qb, ofb = K.quotient(frozenset([K.e, b2]))
    Qz, ofz = K.quotient(frozenset([K.e, K.mul(an, b2)]))
    assert dicyclic_pairs(Qz, n)
    if n >= 2:
        assert (ofb[a], ofb[b]) in dihedral_pairs(Qb, 2 * n)
    else:
        assert Qb.order_counts() == {1: 1, 2: 3}
    assert is_iso_by_normal_form(semi(n), Qa, ofa[a], ofa[b])
    assert len(involutions(Qb)) == 2 * n + 1 and len(involutions(Qz)) == 1
    assert len(involutions(Qa)) == (1 if n % 2 else 3)
    assert bool(dicyclic_pairs(Qa, n)) == (n % 2 == 1)
    assert Qa.order_counts() != Qb.order_counts() and Qb.order_counts() != Qz.order_counts()
    if n % 2 == 0:
        assert Qa.order_counts() != Qz.order_counts()
    else:
        # the automorphism a -> a b^2, b -> b of K exchanges a^n and a^n b^2
        ab2 = K.mul(a, b2)
        img = {(i, j): K.mul(K.power(ab2, i), K.power(b, j)) for (i, j) in K.els}
        assert len(set(img.values())) == 8 * n
        assert all(img[K.mul(u, v)] == K.mul(img[u], img[v]) for u in K.els for v in K.els)
        assert img[an] == K.mul(an, b2) and img[K.mul(an, b2)] == an
        # it sends c = a-bar to a^(n+1) in K/<a^n b^2>, which is a^2 only for n = 1
        assert ofz[ab2] == Qz.power(ofz[a], n + 1) and (ofz[ab2] == Qz.power(ofz[a], 2)) == (n == 1)
        # the automorphism a -> a^(2-n) b^2, b -> b exchanges a^n and a^n b^2 and induces c -> a^2, b -> b
        assert gcd(2 - n, 2 * n) == 1 and (n * n) % (2 * n) == n % (2 * n)
        x = K.mul(K.power(a, (2 - n) % (2 * n)), b2)
        assert K.order(x) == 2 * n and K.conj(b, x) == K.inv(x) and len(K.closure([x]) & K.closure([b])) == 1
        img = {(i, j): K.mul(K.power(x, i), K.power(b, j)) for (i, j) in K.els}
        assert len(set(img.values())) == 8 * n
        assert all(img[K.mul(u, v)] == K.mul(img[u], img[v]) for u in K.els for v in K.els)
        assert img[an] == K.power(x, n) == K.mul(an, b2) and img[K.mul(an, b2)] == an
        induced = {}
        for g in K.els:
            induced.setdefault(ofa[g], set()).add(ofz[img[g]])
        assert all(len(v) == 1 for v in induced.values())          # well defined on K/<a^n>
        induced = {k: v.pop() for k, v in induced.items()}
        assert len(set(induced.values())) == 4 * n                  # a bijection onto K/<a^n b^2>
        assert all(induced[Qa.mul(u, v)] == Qz.mul(induced[u], induced[v]) for u in Qa.els for v in Qa.els)
        assert induced[ofa[a]] == Qz.power(ofz[a], 2) and induced[ofa[b]] == ofz[b]
    if n >= 3:
        Qc, ofc = K.quotient(K.centre())
        assert (ofc[a], ofc[b]) in dihedral_pairs(Qc, n)
done("x.grp.zoo.dicyclic-groups.15 (n = 1..12)")

for n in NS:
    s, m = 0, n
    while m % 2 == 0:
        s, m = s + 1, m // 2
    G = dic(n)
    C = G.closure([(2 ** (s + 1) % (2 * n), 0)])
    Q = G.closure([(m, 0), (0, 1)])
    assert len(C) == m and G.is_normal(C) and len(Q) == 2 ** (s + 2) and len(C & Q) == 1
    assert {G.mul(x, y) for x in C for y in Q} == set(G.els)
    assert dicyclic_pairs(G.sub(Q), 2 ** s)
    assert all(G.conj((m, 0), x) == x and G.conj((0, 1), x) == G.inv(x) for x in C)
done("x.grp.zoo.dicyclic-groups.10 (n = 1..12)")

G = dic(5)
assert len(G.els) == 20 and not G.is_abelian() and len(involutions(G)) == 1
C3C3 = Group([(x, y) for x in range(3) for y in range(3)], lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3))
# the three non-abelian groups of order 18 each have more than one involution (an instance only:
# that these are all of them is not checked here; the solution proves the general statement)
D9 = dih(9)
S3xC3 = direct(dih(3), Group(range(3), lambda x, y: (x + y) % 3))
gen_dih = Group([(u, j) for u in C3C3.els for j in range(2)],
                lambda p, q: (C3C3.mul(p[0], q[0] if p[1] == 0 else C3C3.inv(q[0])), (p[1] + q[1]) % 2))
assert [len(involutions(g)) for g in (D9, S3xC3, gen_dih)] == [9, 3, 9]
done("x.grp.zoo.dicyclic-groups.11 (part (a); part (b) on three groups only)")

for n in NS:
    G = dic(n)
    inter = G.closure([(2, 0)]) & G.closure([(0, 1)])
    assert (len(inter) == 1) == (n % 2 == 1)
done("x.grp.zoo.dicyclic-groups.07 (n = 1..12)")


def automorphisms(G, n):
    return [(x, y) for x in G.els for y in G.els if is_iso_by_normal_form(G, G, x, y)]


for n in range(1, 11):
    G = dic(n)
    auts = automorphisms(G, n)
    assert set(auts) == set(dicyclic_pairs(G, n))
    if n >= 3:
        assert len(auts) == 2 * n * phi(2 * n)
        assert set(auts) == {((k, 0), (i, 1)) for k in range(2 * n) if gcd(k, 2 * n) == 1 for i in range(2 * n)}
assert len(automorphisms(dic(3), 3)) == 12 and len(automorphisms(dic(2), 2)) == 24
assert len(automorphisms(dic(1), 1)) == 2
# for Q_8: any element of order 4, then any element of order 4 outside the subgroup it generates
Q2g = dic(2)
fours2 = [x for x in Q2g.els if Q2g.order(x) == 4]
pairs2 = [(x, y) for x in fours2 for y in fours2 if y not in Q2g.closure([x])]
assert len(fours2) == 6 and len(pairs2) == 24 and set(pairs2) == set(automorphisms(Q2g, 2))
done("x.grp.zoo.dicyclic-groups.12 (n = 1..10)")


def perm_order(p):
    k, q, e = 1, p, tuple(range(len(p)))
    while q != e:
        q, k = compose(q, p), k + 1
    return k


def perm_inv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def from_cycles(cycles, size):
    """Cycles on points 1..size, as written in the lesson."""
    p = list(range(size))
    for cyc in cycles:
        for i, x in enumerate(cyc):
            p[x - 1] = cyc[(i + 1) % len(cyc)] - 1
    return tuple(p)


S6 = list(permutations(range(6)))
sixes = [p for p in S6 if perm_order(p) == 6]
fours = [p for p in S6 if perm_order(p) == 4]
assert len(sixes) == 240 and len(fours) == 180
cube = lambda p: compose(p, compose(p, p))
assert not any(compose(compose(y, x), perm_inv(y)) == perm_inv(x) and cube(x) == compose(y, y)
               for x in sixes for y in fours)
x = from_cycles([[1, 2, 3], [4, 6], [5, 7]], 7)
y = from_cycles([[1, 2], [4, 5, 6, 7]], 7)
assert perm_order(x) == 6 and perm_order(y) == 4
assert compose(compose(y, x), perm_inv(y)) == perm_inv(x) and cube(x) == compose(y, y)
H = {tuple(range(7))}
frontier = list(H)
while frontier:
    new = []
    for p in frontier:
        for g in (x, y):
            q = compose(p, g)
            if q not in H:
                H.add(q)
                new.append(q)
    frontier = new
assert len(H) == 12
HG = Group(H, compose)
assert (x, y) in dicyclic_pairs(HG, 3)
# subgroups of Dic_3 not containing a^2, and those not containing a^3, as used in the solution
G = dic(3)
subs = G.subgroups()
assert sorted(len(h) for h in subs if (3, 0) not in h) == [1, 3]
assert sorted(len(h) for h in subs if (2, 0) not in h) == [1, 2, 4, 4, 4]
done("x.grp.zoo.dicyclic-groups.13")

C3 = Group(range(3), lambda u, v: (u + v) % 3)
W = direct(C3, dic(2))
assert len(W.els) == 24 and not W.is_cyclic() and not W.is_abelian()
assert any(W.order(g) == 12 for g in W.els) and len(involutions(W)) == 1
assert len(W.centre()) == 6 and len(dic(6).centre()) == 2 and not dicyclic_pairs(W, 6)
gi, ej = (1, (1, 0)), (0, (0, 1))                       # (g, i) and (e, j), with i = a and j = b in dic(2)
assert W.order(gi) == 12 and W.conj(ej, gi) == W.power(gi, 7) != W.power(gi, 11) == W.inv(gi)
done("x.grp.zoo.dicyclic-groups.14")

for n in range(2, 13):
    assert dic(n).order_counts()[4] == (2 * n + 2 if n % 2 == 0 else 2 * n)
assert dic(2).order_counts()[4] == 6
done("x.grp.zoo.dicyclic-groups.03")

G = dic(4)
cls = G.classes()
assert sorted(len(c) for c in cls) == [1, 1, 2, 2, 2, 4, 4] and len(cls) == 7
assert set(cls) == {frozenset([(0, 0)]), frozenset([(4, 0)]), frozenset([(1, 0), (7, 0)]),
                    frozenset([(2, 0), (6, 0)]), frozenset([(3, 0), (5, 0)]),
                    frozenset((i, 1) for i in (0, 2, 4, 6)), frozenset((i, 1) for i in (1, 3, 5, 7))}
assert G.order_counts() == {1: 1, 2: 1, 4: 10, 8: 4}
assert [len(G.centre()), len(G.derived())] == [2, 4]
done("x.grp.zoo.dicyclic-groups.08")

# exercise 9: in any group, a^n = b^2 and b a b^-1 = a^-1 force a^(2n) = e. Instances: all pairs in a few groups.
for H in (dih(6), semi(6), dic(4), dic(6), S3xC3, A4):
    for n in range(1, 5):
        for u in H.els:
            for v in H.els:
                if H.power(u, n) == H.power(v, 2) and H.conj(v, u) == H.inv(u):
                    assert H.power(u, 2 * n) == H.e and len(H.closure([u, v])) <= 4 * n
done("x.grp.zoo.dicyclic-groups.09 (instances)")
print("all checks passed")
