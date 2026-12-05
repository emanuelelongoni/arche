"""Checks of the concrete claims in 02-split-extensions.md.

Run from the cluster directory: python3 checks/split_extensions.py
Plain Python, with sympy only for the symbolic check on the Heisenberg group.
Groups are built as explicit sets of elements with a multiplication; permutations are
tuples p with p[i] the image of i (points numbered from 0 here, from 1 in the lesson),
and they compose right to left, as in the lesson: (p q)(i) = p(q(i)).
"""
from itertools import product
from math import gcd

import sympy


def done(unit):
    print("ok", unit)


class Group:
    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        assert e in self.elements
        self.set = set(self.elements)

    def __len__(self):
        return len(self.elements)

    def inv(self, g):
        return next(h for h in self.elements if self.mul(g, h) == self.e)

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def closure(self, gens):
        out = {self.e}
        frontier = [self.e]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = self.mul(x, g)
                if y not in out:
                    out.add(y)
                    frontier.append(y)
        return frozenset(out)

    def subgroups(self):
        cyclic = {self.closure([g]) for g in self.elements}
        subs = set(cyclic)
        frontier = list(cyclic)
        while frontier:
            a = frontier.pop()
            for c in cyclic:
                if not c <= a:
                    j = self.closure(list(a | c))
                    if j not in subs:
                        subs.add(j)
                        frontier.append(j)
        return subs

    def is_normal(self, h):
        return all(self.mul(self.mul(g, x), self.inv(g)) in h for g in self.elements for x in h)

    def normal_subgroups(self):
        return [h for h in self.subgroups() if self.is_normal(h)]

    def is_abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.elements for b in self.elements)

    def product_set(self, a, b):
        return frozenset(self.mul(x, y) for x in a for y in b)

    def complements(self, n):
        """Subgroups K with N K = G and N cap K = {e}."""
        out = []
        for k in self.subgroups():
            if k & n == {self.e} and self.product_set(n, k) == self.set:
                out.append(k)
        return out

    def cosets(self, n):
        """Left cosets of the normal subgroup n, the coset of e first."""
        seen, out = set(), []
        for g in [self.e] + self.elements:
            if g not in seen:
                c = frozenset(self.mul(g, x) for x in n)
                seen |= c
                out.append(c)
        return out


def quotient_mul(G, cosets):
    index = {}
    for i, c in enumerate(cosets):
        for g in c:
            index[g] = i

    def qmul(i, j):
        return index[G.mul(next(iter(cosets[i])), next(iter(cosets[j])))]
    return index, qmul


def sections(G, n):
    """All sections of G -> G/N, as tuples s with s[i] in the i-th coset; and which are homomorphic."""
    cosets = G.cosets(n)
    index, qmul = quotient_mul(G, cosets)
    allsec = list(product(*[sorted(c, key=repr) for c in cosets]))
    m = len(cosets)
    homs = [s for s in allsec
            if all(G.mul(s[i], s[j]) == s[qmul(i, j)] for i in range(m) for j in range(m))]
    normalised = [s for s in allsec if s[0] == G.e]
    return allsec, normalised, homs


def check_sections_biject_complements(G, n):
    _, _, homs = sections(G, n)
    comps = G.complements(n)
    images = [frozenset(s) for s in homs]
    assert len(set(images)) == len(images)            # s -> s(Q) is injective
    assert set(images) == set(comps)                  # and onto the complements
    return len(homs)


# ---------- the groups --------------------------------------------------------------------

def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def direct(A, B):
    els = [(a, b) for a in A.elements for b in B.elements]
    return Group(els, lambda x, y: (A.mul(x[0], y[0]), B.mul(x[1], y[1])), (A.e, B.e))


def dihedral(n):
    """D_n of order 2n: (i, f) is r^i s^f, with s r s^-1 = r^-1."""
    els = [(i, f) for f in range(2) for i in range(n)]
    return Group(els, lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % n, (x[1] + y[1]) % 2), (0, 0))


def r_(i):
    return (i, 0)


def rs_(i):
    return (i, 1)


QUNIT = {('1', '1'): (1, '1'), ('1', 'i'): (1, 'i'), ('1', 'j'): (1, 'j'), ('1', 'k'): (1, 'k'),
         ('i', '1'): (1, 'i'), ('i', 'i'): (-1, '1'), ('i', 'j'): (1, 'k'), ('i', 'k'): (-1, 'j'),
         ('j', '1'): (1, 'j'), ('j', 'i'): (-1, 'k'), ('j', 'j'): (-1, '1'), ('j', 'k'): (1, 'i'),
         ('k', '1'): (1, 'k'), ('k', 'i'): (1, 'j'), ('k', 'j'): (-1, 'i'), ('k', 'k'): (-1, '1')}


def q8():
    els = [(s, u) for s in (1, -1) for u in '1ijk']

    def mul(x, y):
        sign, u = QUNIT[(x[1], y[1])]
        return (x[0] * y[0] * sign, u)
    return Group(els, mul, (1, '1'))


def perm_mul(p, q):
    return tuple(p[q[i]] for i in range(len(q)))


def symmetric(n):
    from itertools import permutations
    return Group(list(permutations(range(n))), perm_mul, tuple(range(n)))


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = p[j], length + 1
        s *= (-1) ** (length - 1)
    return s


def cycle(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a] = b
    return tuple(p)


def matmul2(a, b, p):
    (a11, a12, a21, a22), (b11, b12, b21, b22) = a, b
    return ((a11 * b11 + a12 * b21) % p, (a11 * b12 + a12 * b22) % p,
            (a21 * b11 + a22 * b21) % p, (a21 * b12 + a22 * b22) % p)


def gl2(p):
    els = [m for m in product(range(p), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % p]
    return Group(els, lambda a, b: matmul2(a, b, p), (1, 0, 0, 1))


def det2(m, p):
    return (m[0] * m[3] - m[1] * m[2]) % p


def small_groups_below(n):
    """Every group of order < n, for n <= 8, up to isomorphism, by grp.classification.order-up-to-7."""
    assert n <= 8
    gs = [cyclic(k) for k in range(1, n)]
    if n > 4:
        gs.append(direct(cyclic(2), cyclic(2)))
    if n > 6:
        gs.append(dihedral(3))
    return gs


# --- grp.extensions.pair-d4-and-q8-over-c4 --------------------------------------------------
D4, Q8 = dihedral(4), q8()
assert len(D4) == 8 and len(Q8) == 8
R = D4.closure([r_(1)])
assert len(R) == 4 and D4.is_normal(R)
S = D4.closure([rs_(0)])
assert D4.order(rs_(0)) == 2 and S in D4.complements(R)
# s r s^-1 = r^-1: the quotient acts on <r> by inversion
assert D4.mul(D4.mul(rs_(0), r_(1)), D4.inv(rs_(0))) == r_(3)
assert all(D4.mul(D4.mul(g, r_(1)), D4.inv(g)) == r_(3) for g in D4.elements if g not in R)
I = Q8.closure([(1, 'i')])
assert len(I) == 4 and Q8.is_normal(I)
assert all(Q8.order(g) == 4 for g in Q8.elements if g not in I)
assert Q8.complements(I) == []
# j i j^-1 = -i: inversion again
j = (1, 'j')
assert Q8.mul(Q8.mul(j, (1, 'i')), Q8.inv(j)) == (-1, 'i')
assert all(Q8.mul(Q8.mul(g, (1, 'i')), Q8.inv(g)) == (-1, 'i') for g in Q8.elements if g not in I)
assert all(Q8.mul(g, g) == (-1, '1') for g in Q8.elements if g not in I)
# D4 and Q8 are not isomorphic: 5 versus 1 element of order 2
assert sum(D4.order(g) == 2 for g in D4.elements) == 5 and sum(Q8.order(g) == 2 for g in Q8.elements) == 1
done("grp.extensions.pair-d4-and-q8-over-c4")

# --- grp.extensions.split-iff-complement (bijection, instances) -------------------------------
C4C2 = direct(cyclic(4), cyclic(2))
S3, S4 = symmetric(3), symmetric(4)
instances = [(D4, R), (Q8, I), (C4C2, C4C2.closure([(1, 0)])), (S3, S3.closure([cycle(3, (0, 1, 2))]))]
for G, N in instances:
    check_sections_biject_complements(G, N)
for G in [D4, Q8, C4C2, S3]:
    for N in G.normal_subgroups():
        check_sections_biject_complements(G, N)
done("grp.extensions.split-iff-complement (instances: s -> s(Q) is a bijection onto complements)")

# --- grp.extensions.eg-s4-over-v4 -----------------------------------------------------------
V = frozenset({cycle(4), cycle(4, (0, 1), (2, 3)), cycle(4, (0, 2), (1, 3)), cycle(4, (0, 3), (1, 2))})
assert S4.is_normal(V) and V in S4.subgroups()
comps = S4.complements(V)
stabs = [frozenset(g for g in S4.elements if g[i] == i) for i in range(4)]
assert len(comps) == 4 and set(comps) == set(stabs)
assert all(all(g[x] != x for x in range(4)) for g in V if g != cycle(4))
assert len(S4) == 24 and len(stabs[3]) == 6 and stabs[3] & V == {cycle(4)}
nonid = sorted(g for g in V if g != cycle(4))
acts = {tuple(nonid.index(perm_mul(perm_mul(h, v), S4.inv(h))) for v in nonid) for h in stabs[3]}
assert len(acts) == 6     # S_3 acts faithfully, as all permutations of the three involutions of V
assert not any(S4.is_normal(k) for k in comps)
# all four are conjugate (conjugate by a permutation moving one fixed point to another)
for i in range(4):
    g = cycle(4, (0, i)) if i else cycle(4)
    conj = frozenset(perm_mul(perm_mul(g, k), S4.inv(g)) for k in stabs[0])
    assert conj == stabs[i]
assert check_sections_biject_complements(S4, V) == 4
done("grp.extensions.eg-s4-over-v4")

# --- grp.extensions.eg-s3-times-c2 ------------------------------------------------------------
S3C2 = direct(S3, cyclic(2))
N = frozenset((g, 0) for g in S3.elements)
assert S3C2.is_normal(N)
comps = S3C2.complements(N)
assert len(comps) == 4
normal_comps = [k for k in comps if S3C2.is_normal(k)]
assert normal_comps == [frozenset({(cycle(3), 0), (cycle(3), 1)})]
# the complement generated by ((1 2), c) acts on S3 x 1 as conjugation by (1 2), which is not trivial
t = (cycle(3, (0, 1)), 1)
assert S3C2.closure([t]) in comps
moved = [g for g in S3.elements if S3C2.mul(S3C2.mul(t, (g, 0)), S3C2.inv(t)) != (g, 0)]
assert len(moved) == 4    # (1 2) centralises e and (1 2) only
assert check_sections_biject_complements(S3C2, N) == 4
done("grp.extensions.eg-s3-times-c2")

# --- grp.extensions.false-every-extension-splits ----------------------------------------------
C4 = cyclic(4)
assert C4.complements(frozenset({0, 2})) == []
assert [g for g in C4.elements if C4.order(g) == 2] == [2]
for G in small_groups_below(4):
    assert all(G.complements(N) for N in G.normal_subgroups())
done("grp.extensions.false-every-extension-splits")

# --- grp.extensions.false-split-means-direct --------------------------------------------------
A3 = S3.closure([cycle(3, (0, 1, 2))])
assert S3.complements(A3) and not any(S3.is_normal(k) for k in S3.complements(A3))
assert len(S3.complements(A3)) == 3
assert not S3.is_abelian() and direct(cyclic(3), cyclic(2)).is_abelian()
for G in small_groups_below(6):
    assert G.is_abelian()
done("grp.extensions.false-split-means-direct")

# --- grp.extensions.false-complement-passes-down ----------------------------------------------
N = C4C2.closure([(1, 0)])
M = C4C2.closure([(2, 0)])
assert C4C2.closure([(0, 1)]) in C4C2.complements(N)
assert C4C2.is_normal(M) and M <= N and C4C2.complements(M) == []
order4 = [h for h in C4C2.subgroups() if len(h) == 4]
assert len(order4) == 3 and all((2, 0) in h for h in order4)
# where the argument fails: M has no complement inside N, so (by Exercise 8) none in G
Ngrp = Group(sorted(N), C4C2.mul, (0, 0))
assert Ngrp.complements(M) == []
# D4 is a second witness: <r> has a complement, its subgroup <r^2> has none
Z = D4.closure([r_(2)])
assert D4.complements(R) and D4.complements(Z) == []


def passes_down(G):
    for N in G.normal_subgroups():
        if len(N) < len(G) and G.complements(N):
            for M in G.normal_subgroups():
                if M <= N and not G.complements(M):
                    return False
    return True


assert not passes_down(C4C2) and not passes_down(D4)
for G in small_groups_below(8):
    assert passes_down(G)
    bad = [N for N in G.normal_subgroups() if not G.complements(N)]
    assert bad == [] or (len(G) == 4 and G.is_abelian() and any(G.order(g) == 4 for g in G.elements)
                         and bad == [frozenset({0, 2})])
assert [N for N in C4.normal_subgroups() if not C4.complements(N)] == [frozenset({0, 2})]
done("grp.extensions.false-complement-passes-down")

# --- grp.extensions.false-free-abelian-quotient-splits ----------------------------------------
a, b, c, u, v = sympy.symbols('a b c u v', integer=True)


def H(x, y, z):
    return sympy.Matrix([[1, x, z], [0, 1, y], [0, 0, 1]])


X, Y, Zc = H(1, 0, 0), H(0, 1, 0), H(0, 0, 1)
# H(x, y, z) H(x', y', z') = H(x + x', y + y', z + z' + x y'): the centre is the z-axis
assert sympy.simplify(H(a, b, c) * H(u, v, 0) - H(a + u, b + v, c + a * v)) == sympy.zeros(3)
# any lifts x z^a and y z^b of the two basis elements of G/Z have commutator z
xl, yl = X * Zc ** a, Y * Zc ** b
assert sympy.simplify(xl - H(1, 0, a)) == sympy.zeros(3) and sympy.simplify(yl - H(0, 1, b)) == sympy.zeros(3)
comm = xl.inv() * yl.inv() * xl * yl
assert sympy.simplify(comm - Zc) == sympy.zeros(3)
done("grp.extensions.false-free-abelian-quotient-splits")

# --- x.grp.extensions.split-extensions.01 -----------------------------------------------------
allsec, normd, homs = sections(C4, frozenset({0, 2}))
assert (len(allsec), len(normd), len(homs)) == (4, 2, 0)
allsec, normd, homs = sections(S3, A3)
assert (len(allsec), len(normd), len(homs)) == (9, 3, 3)
assert {s[1] for s in homs} == {cycle(3, (0, 1)), cycle(3, (0, 2)), cycle(3, (1, 2))}
N = C4C2.closure([(1, 0)])
allsec, normd, homs = sections(C4C2, N)
assert (len(allsec), len(normd), len(homs)) == (16, 4, 2)
assert {s[1] for s in homs} == {(0, 1), (2, 1)}
assert all(C4C2.is_normal(k) for k in C4C2.complements(N))
done("x.grp.extensions.split-extensions.01")

# --- x.grp.extensions.split-extensions.03 -----------------------------------------------------
klein1 = D4.closure([r_(2), rs_(0)])
klein2 = D4.closure([r_(2), rs_(1)])
expected_d4 = {frozenset({r_(0)}): 1, Z: 0, R: 4, klein1: 2, klein2: 2, frozenset(D4.elements): 1}
assert set(D4.normal_subgroups()) == set(expected_d4)
for N, k in expected_d4.items():
    assert len(D4.complements(N)) == k
assert set(D4.complements(klein1)) == {D4.closure([rs_(1)]), D4.closure([rs_(3)])}
assert set(D4.complements(klein2)) == {D4.closure([rs_(0)]), D4.closure([rs_(2)])}
assert set(D4.complements(R)) == {D4.closure([rs_(i)]) for i in range(4)}


def conj_class(G, K):
    return {frozenset(G.mul(G.mul(g, k), G.inv(g)) for k in K) for g in G.elements}


assert conj_class(D4, D4.closure([rs_(0)])) == {D4.closure([rs_(0)]), D4.closure([rs_(2)])}
assert conj_class(D4, D4.closure([rs_(1)])) == {D4.closure([rs_(1)]), D4.closure([rs_(3)])}
ZQ = frozenset({(1, '1'), (-1, '1')})
expected_q8 = {frozenset({(1, '1')}): 1, ZQ: 0, I: 0, Q8.closure([(1, 'j')]): 0, Q8.closure([(1, 'k')]): 0,
               frozenset(Q8.elements): 1}
assert set(Q8.normal_subgroups()) == set(expected_q8)
for N, k in expected_q8.items():
    assert len(Q8.complements(N)) == k
assert [g for g in Q8.elements if Q8.order(g) == 2] == [(-1, '1')]
done("x.grp.extensions.split-extensions.03")

# --- x.grp.extensions.split-extensions.04 (instances) ------------------------------------------
for n in range(2, 6):
    Sn = symmetric(n)
    An = frozenset(g for g in Sn.elements if sign(g) == 1)
    t = cycle(n, (0, 1))
    assert Sn.closure([t]) in Sn.complements(An)
for p in (2, 3, 5):
    G = gl2(p)
    SL = frozenset(m for m in G.elements if det2(m, p) == 1)
    D = frozenset((x, 0, 0, 1) for x in range(1, p))
    assert G.closure(list(D)) == D and D & SL == {G.e} and G.product_set(SL, D) == G.set
    assert len(G) == (p * p - 1) * (p * p - p)
done("x.grp.extensions.split-extensions.04 (instances only)")

# --- x.grp.extensions.split-extensions.05 (instances) ------------------------------------------
V4 = direct(cyclic(2), cyclic(2))
Na = V4.closure([(1, 0)])
cs = V4.complements(Na)
assert set(cs) == {V4.closure([(0, 1)]), V4.closure([(1, 1)])}
# not conjugate: V4 is abelian, so each subgroup is its own only conjugate
assert V4.is_abelian()
# (a) instance: in D4, <r> has complement <s>; modulo the centre, <r>/Z has complement <s>Z/Z
cosets = D4.cosets(Z)
index, qmul = quotient_mul(D4, cosets)
imgR, imgS = {index[g] for g in R}, {index[g] for g in S}
assert len(imgR) == 2 and len(imgS) == 2 and imgR & imgS == {0} and len(imgR | imgS) == 3
# (b) instance: the four complements of <r> in D4 are all of order 2, so isomorphic to D4/<r>
assert all(len(k) == 2 for k in D4.complements(R))
# (d) witness: C4 x C2, N = C4 x 0 complemented, H = <(1,1)>, N cap H has no complement in H
N = C4C2.closure([(1, 0)])
Hs = C4C2.closure([(1, 1)])
assert C4C2.complements(N) and len(Hs) == 4 and N & Hs == {(0, 0), (2, 0)}
Hg = Group(sorted(Hs), C4C2.mul, (0, 0))
assert Hg.complements(N & Hs) == []
done("x.grp.extensions.split-extensions.05 (witnesses of (c) and (d); instances of (a) and (b))")

# --- x.grp.extensions.split-extensions.06 -----------------------------------------------------
SL23 = Group([m for m in gl2(3).elements if det2(m, 3) == 1], lambda x, y: matmul2(x, y, 3), (1, 0, 0, 1))
assert len(SL23) == 24
minus = (2, 0, 0, 2)
centre = frozenset(g for g in SL23.elements if all(SL23.mul(g, h) == SL23.mul(h, g) for h in SL23.elements))
assert centre == {SL23.e, minus}
assert [g for g in SL23.elements if SL23.order(g) == 2] == [minus]
assert SL23.complements(centre) == []
# SL_2(F_3) acts on the 4 lines of F_3^2; the kernel is {I, -I} and the image is A_4
lines = [(1, 0), (0, 1), (1, 1), (1, 2)]


def line_of(vec):
    x, y = vec
    for i, (p, q) in enumerate(lines):
        if (x * q - y * p) % 3 == 0:
            return i


def on_lines(m):
    return tuple(line_of(((m[0] * p + m[1] * q) % 3, (m[2] * p + m[3] * q) % 3)) for (p, q) in lines)


images = {on_lines(m) for m in SL23.elements}
assert {m for m in SL23.elements if on_lines(m) == (0, 1, 2, 3)} == centre
assert images == {g for g in S4.elements if sign(g) == 1}
# the image H has index 2 in S_4, so contains every square; every 3-cycle c is (c^2)^2, and
# every double transposition is the square of a 4-cycle, e.g. (1 3)(2 4) = (1 2 3 4)^2
four = cycle(4, (0, 1, 2, 3))
assert perm_mul(four, four) == cycle(4, (0, 2), (1, 3))
squares = {perm_mul(g, g) for g in S4.elements}
assert squares == {g for g in S4.elements if sign(g) == 1}
double = {g for g in S4.elements if S4.order(g) == 2 and sign(g) == 1}
assert len(double) == 3 and double <= {perm_mul(g, g) for g in S4.elements if S4.order(g) == 4}
# Aut(C_2) is trivial, so the only split extension of C_2 by A_4 is the direct product
C2 = cyclic(2)
assert [f for f in product(C2.elements, repeat=2) if f[0] == C2.e and len(set(f)) == 2
        and all(f[C2.mul(a, b)] == C2.mul(f[a], f[b]) for a in C2.elements for b in C2.elements)] == [(0, 1)]
for m in SL23.elements:
    for k in SL23.elements:
        assert on_lines(SL23.mul(m, k)) == perm_mul(on_lines(m), on_lines(k))
# A4 has 3 elements of order 2, so a complement (a copy of A4) would contain an involution
A4 = Group(sorted(images), perm_mul, tuple(range(4)))
assert sum(A4.order(g) == 2 for g in A4.elements) == 3
assert len(gl2(3)) == 48
C2A4 = direct(cyclic(2), A4)
assert sum(C2A4.order(g) == 2 for g in C2A4.elements) == 7
assert len({frozenset(((v[0] * k) % 3, (v[1] * k) % 3) for k in range(3)) for v in product(range(3), repeat=2)
            if v != (0, 0)}) == 4
done("x.grp.extensions.split-extensions.06")

# --- x.grp.extensions.split-extensions.07 -----------------------------------------------------
i_, j_, k_ = (1, 'i'), (1, 'j'), (1, 'k')
assert Q8.mul(i_, i_) == (-1, '1') and Q8.mul(i_, j_) == k_
cosets = Q8.cosets(ZQ)
assert len(cosets) == 4
index, qmul = quotient_mul(Q8, cosets)
assert all(qmul(x, x) == 0 for x in range(4))     # Q8 / {1, -1} has exponent 2: it is V4
assert Q8.complements(ZQ) == []
done("x.grp.extensions.split-extensions.07")

# --- x.grp.extensions.split-extensions.08 (instances) ------------------------------------------
for G, N in [(S4, V), (D4, R), (S3C2, frozenset((g, 0) for g in S3.elements))]:
    K = G.complements(N)[0]
    for Hs in G.subgroups():
        if N <= Hs:
            HK = Hs & K
            assert HK & N == {G.e} and G.product_set(N, HK) == Hs
done("x.grp.extensions.split-extensions.08 (instances only)")

# --- x.grp.extensions.split-extensions.09 (instances) ------------------------------------------
for n in range(1, 61):
    G = cyclic(n)
    for d in range(1, n + 1):
        if n % d == 0:
            sub = frozenset(range(0, n, n // d))
            assert len(sub) == d
            has = any(k & sub == {0} and len(k) * d == n for k in [frozenset(range(0, n, d))])
            # the only candidate is the unique subgroup of order n/d, generated by d
            assert has == (gcd(d, n // d) == 1)
for n in range(1, 25):
    G = cyclic(n)
    for d in range(1, n + 1):
        if n % d == 0:
            sub = frozenset(range(0, n, n // d))
            assert bool(G.complements(sub)) == (gcd(d, n // d) == 1)
done("x.grp.extensions.split-extensions.09 (instances only)")

# --- x.grp.extensions.split-extensions.10 (instances) ------------------------------------------


def frattini(G):
    subs = G.subgroups()
    maximal = [h for h in subs if len(h) < len(G) and not any(h < k < G.set for k in subs)]
    out = G.set
    for h in maximal:
        out = out & h
    return frozenset(out)


p_groups = [cyclic(8), C4C2, direct(V4, cyclic(2)), D4, Q8, cyclic(9), direct(cyclic(3), cyclic(3)),
            direct(cyclic(2), cyclic(2)), cyclic(2)]
for G in p_groups:
    Phi = frattini(G)
    for N in G.normal_subgroups():
        if len(N) in (2, 3) and len(G) % len(N) == 0:
            assert bool(G.complements(N)) == (not N <= Phi)
assert frattini(D4) == Z and frattini(Q8) == ZQ
assert frattini(C4C2) == C4C2.closure([(2, 0)])
done("x.grp.extensions.split-extensions.10 (instances only)")

# --- x.grp.extensions.split-extensions.12 (instances) ------------------------------------------
table = {}
for n in range(3, 17):
    G = dihedral(n)
    Zn = frozenset(g for g in G.elements if all(G.mul(g, h) == G.mul(h, g) for h in G.elements))
    if n % 2:
        assert Zn == {G.e}
    else:
        assert Zn == {r_(0), r_(n // 2)}
    cs = G.complements(Zn)
    table[n] = len(cs)
    if n % 2 == 0:
        assert bool(cs) == (n % 4 == 2)
        if n % 4 == 2:
            assert set(cs) == {G.closure([r_(2), rs_(0)]), G.closure([r_(2), rs_(1)])}
            K = G.closure([r_(2), rs_(0)])
            assert K in cs and G.is_normal(K)
            # K is dihedral of order n: r^2 has order n/2 and s r^2 s^-1 = r^-2; its n/2 reflections
            assert G.order(r_(2)) == n // 2 and G.mul(G.mul(rs_(0), r_(2)), rs_(0)) == r_(n - 2)
            assert len(K) == n and sum(G.order(g) == 2 for g in K) == n // 2
        # the subgroups of index 2 are <r>, <r^2, s>, <r^2, rs>
        idx2 = {h for h in G.subgroups() if len(h) == n}
        assert idx2 == {G.closure([r_(1)]), G.closure([r_(2), rs_(0)]), G.closure([r_(2), rs_(1)])}
    else:
        assert cs == [frozenset(G.elements)]
assert [n for n in range(3, 17) if n % 2 == 0 and table[n]] == [6, 10, 14]
done("x.grp.extensions.split-extensions.12 (instances only)")

# --- x.grp.extensions.split-extensions.13 (instances) ------------------------------------------


def order_profile(G):
    prof = {}
    for g in G.elements:
        k = G.order(g)
        prof[k] = prof.get(k, 0) + 1
    return tuple(sorted(prof.items()))


def abelian_groups_upto(n):
    """Products of at most three cyclic groups of order > 1, of order at most n."""
    out = []
    for a in range(1, n + 1):
        for b in range(1, n // a + 1):
            for c in range(1, n // (a * b) + 1):
                out.append(direct(direct(cyclic(a), cyclic(b)), cyclic(c)))
    return out


def as_cyclic_product_profile(sub, G):
    return order_profile(Group(sorted(sub, key=repr), G.mul, G.e))


checked = 0
for G in abelian_groups_upto(16):
    for N in G.subgroups():
        cosets = G.cosets(N)
        index, qmul = quotient_mul(G, cosets)
        Qg = Group(range(len(cosets)), qmul, 0)
        Ng = Group(sorted(N, key=repr), G.mul, G.e)
        # for finite abelian groups, equal counts of elements of each order means isomorphic
        if order_profile(direct(Ng, Qg)) == order_profile(G):
            assert G.complements(N)
            checked += 1
assert checked > 100
done("x.grp.extensions.split-extensions.13 (instances only)")
