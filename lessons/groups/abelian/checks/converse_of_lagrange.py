"""Checks of the concrete claims in 03-converse-of-lagrange.md.

Run from the cluster directory: python3 checks/converse_of_lagrange.py
Plain Python, no external packages. Every group is built here as a list of elements with a
multiplication rule and is then turned into a multiplication table; subgroups are found by brute force.
Points of permutations are numbered from 0 here, from 1 in the lesson. Permutations compose right to
left, as in the lesson: (s t)(i) = s(t(i)).
"""
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Groups as multiplication tables


class Group:
    def __init__(self, elements, mul, name):
        self.el = list(elements)
        self.name = name
        self.idx = {g: i for i, g in enumerate(self.el)}
        assert len(self.idx) == len(self.el), name
        n = len(self.el)
        self.T = [[self.idx[mul(a, b)] for b in self.el] for a in self.el]
        es = [i for i in range(n) if all(self.T[i][j] == j for j in range(n))]
        assert len(es) == 1, name
        self.e = es[0]
        self.n = n

    def check_group_axioms(self):
        n, T, e = self.n, self.T, self.e
        for a in range(n):
            assert any(T[a][b] == e for b in range(n)), self.name
        for a in range(n):
            for b in range(n):
                ab = T[a][b]
                for c in range(n):
                    assert T[ab][c] == T[a][T[b][c]], self.name

    def i(self, g):
        return self.idx[g]

    def mul(self, a, b):
        return self.T[a][b]

    def power(self, a, k):
        x = self.e
        for _ in range(k):
            x = self.T[x][a]
        return x

    def order(self, a):
        k, x = 1, a
        while x != self.e:
            x, k = self.T[x][a], k + 1
        return k

    def is_abelian(self):
        return all(self.T[a][b] == self.T[b][a] for a in range(self.n) for b in range(self.n))

    def closure(self, S):
        H = set(S) | {self.e}
        todo = list(H)
        while todo:
            x = todo.pop()
            for y in list(H):
                for z in (self.T[x][y], self.T[y][x]):
                    if z not in H:
                        H.add(z)
                        todo.append(z)
        return frozenset(H)

    def gen(self, *gs):
        return self.closure([self.i(g) for g in gs])

    def is_subgroup(self, S):
        S = set(S)
        return self.e in S and all(self.T[a][b] in S for a in S for b in S)

    def subgroups(self):
        start = frozenset([self.e])
        found = {start}
        todo = [start]
        while todo:
            H = todo.pop()
            for g in range(self.n):
                if g not in H:
                    K = self.closure(H | {g})
                    if K not in found:
                        found.add(K)
                        todo.append(K)
        return found

    def centre(self):
        return frozenset(a for a in range(self.n) if all(self.T[a][b] == self.T[b][a] for b in range(self.n)))

    def is_normal(self, H):
        inv = {a: next(b for b in range(self.n) if self.T[a][b] == self.e) for a in range(self.n)}
        return all(self.T[self.T[g][h]][inv[g]] in H for g in range(self.n) for h in H)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def subgroup_orders(G, subs=None):
    subs = subs if subs is not None else G.subgroups()
    count = {}
    for H in subs:
        count[len(H)] = count.get(len(H), 0) + 1
    return count


def is_clt(G, subs=None):
    orders = subgroup_orders(G, subs)
    return all(d in orders for d in divisors(G.n))


# --- constructions ---------------------------------------------------------

def cyclic_product(ns, name=None):
    """C_{n1} x ... x C_{nk}; the element (i1, ..., ik) stands for a1^i1 ... ak^ik."""
    els = list(product(*[range(n) for n in ns]))
    return Group(els, lambda x, y: tuple((a + b) % n for a, b, n in zip(x, y, ns)), name or f"C{ns}")


def pmul(s, t):
    """(s t)(i) = s(t(i))."""
    return tuple(s[t[i]] for i in range(len(t)))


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


def cyc(n, *cycles):
    """A permutation of 0..n-1 from 1-based cycles, as the lesson writes them."""
    p = list(range(n))
    for c in cycles:
        c = [x - 1 for x in c]
        for k in range(len(c)):
            p[c[k]] = c[(k + 1) % len(c)]
    return tuple(p)


def symmetric(n):
    return Group(list(permutations(range(n))), pmul, f"S{n}")


def alternating(n):
    return Group([p for p in permutations(range(n)) if sign(p) == 1], pmul, f"A{n}")


def metacyclic(m, k, t, name):
    """C_m x| C_k: (i, j)(i', j') = (i + t^j i', j + j'), with t^k = 1 mod m."""
    assert pow(t, k, m) == 1 % m
    els = [(i, j) for i in range(m) for j in range(k)]
    return Group(els, lambda x, y: ((x[0] + pow(t, x[1], m) * y[0]) % m, (x[1] + y[1]) % k), name)


def dihedral(n):
    """D_n of order 2n."""
    return metacyclic(n, 2, n - 1, f"D{n}")


def dicyclic(n):
    """Dic_n of order 4n: a of order 2n, x^2 = a^n, x a x^-1 = a^-1. (i, j) stands for a^i x^j."""
    m = 2 * n

    def mul(u, v):
        (i1, j1), (i2, j2) = u, v
        if j1 == 0:
            return ((i1 + i2) % m, j2)
        if j2 == 0:
            return ((i1 - i2) % m, 1)
        return ((i1 - i2 + n) % m, 0)

    return Group([(i, j) for i in range(m) for j in range(2)], mul, f"Dic{n}")


def direct(G, H, name):
    els = [(g, h) for g in range(G.n) for h in range(H.n)]
    return Group(els, lambda x, y: (G.T[x[0]][y[0]], H.T[x[1]][y[1]]), name)


def sl2_f3():
    els = [(a, b, c, d) for a, b, c, d in product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]

    def mul(x, y):
        a, b, c, d = x
        p, q, r, s = y
        return ((a * p + b * r) % 3, (a * q + b * s) % 3, (c * p + d * r) % 3, (c * q + d * s) % 3)

    return Group(els, mul, "SL2(F3)")


# ---------------------------------------------------------------------------
# grp.abelian.pair-c2xc6-and-a4

# C_2 x C_6 = <a> x <b>, |a| = 2, |b| = 6; (i, j) stands for a^i b^j.
C2C6 = cyclic_product((2, 6), "C2xC6")
C2C6.check_group_axioms()
subs_c2c6 = C2C6.subgroups()
assert subgroup_orders(C2C6, subs_c2c6) == {1: 1, 2: 3, 3: 1, 4: 1, 6: 3, 12: 1}
assert len(subs_c2c6) == 10
by_order = {}
for x in range(C2C6.n):
    by_order.setdefault(C2C6.order(x), set()).add(C2C6.el[x])
assert by_order == {1: {(0, 0)}, 2: {(1, 0), (0, 3), (1, 3)}, 3: {(0, 2), (0, 4)},
                    6: {(0, 1), (0, 5), (1, 1), (1, 2), (1, 4), (1, 5)}}
g = C2C6.gen
a, b = (1, 0), (0, 1)


def ab(i, j):
    return (i % 2, j % 6)


assert {g(ab(1, 0)), g(ab(0, 3)), g(ab(1, 3))} == {H for H in subs_c2c6 if len(H) == 2}
assert {g(ab(0, 2))} == {H for H in subs_c2c6 if len(H) == 3}
assert {g(ab(1, 0), ab(0, 3))} == {H for H in subs_c2c6 if len(H) == 4}
assert g(ab(1, 0), ab(0, 3)) == frozenset(C2C6.i(x) for x in [ab(0, 0), ab(1, 0), ab(0, 3), ab(1, 3)])
assert {g(ab(0, 1)), g(ab(1, 1)), g(ab(1, 2))} == {H for H in subs_c2c6 if len(H) == 6}
assert g(ab(1, 2)) == g(ab(1, 0), ab(0, 2))
assert g(ab(1, 1)) == frozenset(C2C6.i(ab(i, j)) for i, j in [(0, 0), (1, 1), (0, 2), (1, 3), (0, 4), (1, 5)])
# H = <a>, K = <b^2>: HK has 6 elements and is the subgroup <a b^2>
H, K = g(ab(1, 0)), g(ab(0, 2))
HK = frozenset(C2C6.mul(h, k) for h in H for k in K)
assert len(HK) == 6 and HK == g(ab(1, 2))

A4 = alternating(4)
A4.check_group_axioms()
subs_a4 = A4.subgroups()
assert subgroup_orders(A4, subs_a4) == {1: 1, 2: 3, 3: 4, 4: 1, 12: 1}
assert len(subs_a4) == 10
orders_a4 = [A4.order(x) for x in range(A4.n)]
assert orders_a4.count(1) == 1 and orders_a4.count(2) == 3 and orders_a4.count(3) == 8
H = A4.gen(cyc(4, (1, 2), (3, 4)))
K = A4.gen(cyc(4, (1, 2, 3)))
HK = frozenset(A4.mul(h, k) for h in H for k in K)
assert len(HK) == 6 and not A4.is_subgroup(HK)
# the product (1 2 3)(1 2)(3 4) lies in KH but not in HK
x = A4.i(pmul(cyc(4, (1, 2, 3)), cyc(4, (1, 2), (3, 4))))
assert x not in HK and A4.el[x] == cyc(4, (1, 3, 4))
assert HK == frozenset(A4.i(t) for t in [cyc(4), cyc(4, (1, 2, 3)), cyc(4, (1, 3, 2)), cyc(4, (1, 2), (3, 4)),
                                         cyc(4, (2, 4, 3)), cyc(4, (1, 4, 3))])
assert A4.el[A4.mul(A4.i(cyc(4, (1, 2), (3, 4))), A4.i(cyc(4, (1, 2, 3))))] == cyc(4, (2, 4, 3))
assert A4.el[A4.mul(A4.i(cyc(4, (1, 2), (3, 4))), A4.i(cyc(4, (1, 3, 2))))] == cyc(4, (1, 4, 3))
done("grp.abelian.pair-c2xc6-and-a4")

# ---------------------------------------------------------------------------
# grp.abelian.clt-groups: cyclic groups are CLT, A_4 is not

for n in range(1, 31):
    assert is_clt(cyclic_product((n,)))
assert not is_clt(A4, subs_a4)
done("grp.abelian.clt-groups")

# ---------------------------------------------------------------------------
# grp.abelian.converse-of-lagrange: every abelian group of order at most 32, built as a product of
# cyclic groups of prime-power order, is CLT; and the intermediate-subgroup form holds in them.


def prime_power_partitions(n):
    """All lists of prime powers (as the orders of cyclic factors) with product n."""
    fac, m, p = {}, n, 2
    while m > 1:
        while m % p == 0:
            fac[p] = fac.get(p, 0) + 1
            m //= p
        p += 1

    def partitions(k, largest=None):
        largest = largest or k
        if k == 0:
            yield []
            return
        for first in range(min(k, largest), 0, -1):
            for rest in partitions(k - first, first):
                yield [first] + rest

    lists = [[]]
    for p, k in fac.items():
        lists = [l + [p ** e for e in part] for l in lists for part in partitions(k)]
    return lists


ABELIAN = {}
for n in range(1, 33):
    for ns in prime_power_partitions(n):
        G = cyclic_product(tuple(ns) or (1,), f"C{ns}")
        ABELIAN[(n, tuple(ns))] = (G, G.subgroups())

for (n, ns), (G, subs) in ABELIAN.items():
    assert G.n == n and is_clt(G, subs)
done("grp.abelian.converse-of-lagrange (all abelian groups of order at most 32)")

# grp.abelian.intermediate-subgroups: for H <= K and every d dividing [K:H], some L between with [L:H] = d
for (n, ns), (G, subs) in ABELIAN.items():
    if n > 16:
        continue
    for Hs in subs:
        for Ks in subs:
            if Hs <= Ks:
                idx = len(Ks) // len(Hs)
                got = {len(L) // len(Hs) for L in subs if Hs <= L <= Ks}
                assert got == set(divisors(idx)), (ns, len(Hs), len(Ks))
done("grp.abelian.intermediate-subgroups (all abelian groups of order at most 16)")

# grp.abelian.cauchy-abelian: element of order p for each prime p dividing |G|; and |G| divides the
# product of the orders of the elements (proof B)
for (n, ns), (G, subs) in ABELIAN.items():
    orders = [G.order(x) for x in range(G.n)]
    prod_orders = 1
    for o in orders:
        prod_orders *= o
    assert prod_orders % n == 0
    for p in range(2, n + 1):
        if n % p == 0 and all(p % q for q in range(2, p)):
            assert p in orders
done("grp.abelian.cauchy-abelian (all abelian groups of order at most 32)")

# grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time, the comparison after it ("Which
# generalises"): the two examples about the p-th power map on non-abelian groups of prime power order.
# The unit is a proof and stays marked `attacked` only; these are its only concrete claims.
# Q_8 as the quaternion units (a, b, c, d) = a + bi + cj + dk: (ij)^2 = k^2 = -1, while i^2 j^2 = 1.
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


Q8 = Group([tuple(s if t == u else 0 for t in range(4)) for u in range(4) for s in (1, -1)], qmul, "Q8")
Q8.check_group_axioms()
q1, qm1 = Q8.i((1, 0, 0, 0)), Q8.i((-1, 0, 0, 0))
qi, qj, qk = Q8.i((0, 1, 0, 0)), Q8.i((0, 0, 1, 0)), Q8.i((0, 0, 0, 1))
assert Q8.n == 8 and not Q8.is_abelian() and Q8.mul(qi, qj) == qk
assert Q8.power(Q8.mul(qi, qj), 2) == Q8.power(qk, 2) == qm1
assert Q8.power(qi, 2) == Q8.power(qj, 2) == qm1 and Q8.mul(qm1, qm1) == q1 == Q8.e
# the upper unitriangular 3 x 3 matrices over F_3 (entries above the diagonal (x, y, z), as in
# [[1, x, y], [0, 1, z], [0, 0, 1]]): a non-abelian group of order 27 in which every x^3 = e,
# so that x -> x^3 is the trivial homomorphism.
U3 = Group(list(product(range(3), repeat=3)),
           lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1] + u[0] * v[2]) % 3, (u[2] + v[2]) % 3), "UT3(F3)")
U3.check_group_axioms()
assert U3.n == 27 and not U3.is_abelian()
assert all(U3.power(x, 3) == U3.e for x in range(U3.n))
done("grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time (the two examples in the comparison)")

# ---------------------------------------------------------------------------
# grp.abelian.eg-chain-in-c4xc6

C4C6 = cyclic_product((4, 6), "C4xC6")
g = C4C6.gen
assert {C4C6.el[x] for x in range(C4C6.n) if C4C6.order(x) == 2} == {(2, 0), (0, 3), (2, 3)}
assert [L for L in C4C6.subgroups() if len(L) == 8] == [g((1, 0), (0, 3))]  # exactly one subgroup of order 8
# other chains: N_1 = <b^3> or <a^2 b^3> also lead, by index-2 steps, to the same subgroup of order 8
for n1 in [(0, 3), (2, 3)]:
    N1 = g(n1)
    assert len(N1) == 2 and N1 < g((2, 0), (0, 3)) < g((1, 0), (0, 3))
L1 = g((2, 0))
L2 = g((2, 0), (0, 3))
L3 = g((1, 0), (0, 3))
assert [len(L) for L in (L1, L2, L3)] == [2, 4, 8]
assert L1 < L2 < L3
# b^3 N_1 has order 2 in G/N_1: b^3 is not in N_1 and b^6 = e
assert C4C6.i((0, 3)) not in L1
# Proof B for d = 12: G_2 = <a, b^3> of order 8, G_3 = <b^2> of order 3, G_2[2] = {e, a^2, b^3, a^2 b^3}
G2 = frozenset(x for x in range(C4C6.n) if 8 % C4C6.order(x) == 0)
G3 = frozenset(x for x in range(C4C6.n) if 3 % C4C6.order(x) == 0)
assert G2 == L3 and len(G3) == 3 and G3 == g((0, 2))
G2p = frozenset(x for x in G2 if 2 % C4C6.order(x) == 0)
assert G2p == frozenset(C4C6.i(t) for t in [(0, 0), (2, 0), (0, 3), (2, 3)])
A = frozenset(C4C6.mul(u, v) for u in G2p for v in G3)
assert len(A) == 12 and A == g((2, 0), (0, 1))
# the p-th power map on G_2: image <a^2> of order 2, so |G_2| = |G_2[2]| |G_2^2| = 4 * 2
sq = frozenset(C4C6.mul(x, x) for x in G2)
assert sq == g((2, 0)) and len(G2p) * len(sq) == len(G2)
done("grp.abelian.eg-chain-in-c4xc6")

# ---------------------------------------------------------------------------
# grp.abelian.eg-a4-not-clt

three_cycles = [x for x in range(A4.n) if A4.order(x) == 3]
two_part_a4 = frozenset(x for x in range(A4.n) if A4.order(x) in (1, 2))
for x in three_cycles:
    assert any(A4.mul(y, y) == x for y in three_cycles)
    assert A4.mul(A4.mul(x, x), A4.mul(x, x)) == x  # x = (x^2)^2
assert 6 not in subgroup_orders(A4, subs_a4)
assert len(A4.centre()) == 1


def centraliser(G, x):
    return frozenset(y for y in range(G.n) if G.T[x][y] == G.T[y][x])


assert centraliser(A4, A4.i(cyc(4, (1, 2, 3)))) == A4.gen(cyc(4, (1, 2, 3)))
assert centraliser(A4, A4.i(cyc(4, (1, 2), (3, 4)))) == two_part_a4
done("grp.abelian.eg-a4-not-clt")

# grp.abelian.eg-s4-is-clt
S4 = symmetric(4)
subs_s4 = S4.subgroups()
assert is_clt(S4, subs_s4)
assert len(S4.gen(cyc(4, (1, 2)))) == 2
assert len(S4.gen(cyc(4, (1, 2, 3)))) == 3
assert len(S4.gen(cyc(4, (1, 2, 3, 4)))) == 4
stab4 = frozenset(x for x in range(S4.n) if S4.el[x][3] == 3)
assert len(stab4) == 6 and S4.is_subgroup(stab4)
assert len(S4.gen(cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3)))) == 8
A4_in_S4 = frozenset(x for x in range(S4.n) if sign(S4.el[x]) == 1)
assert len(A4_in_S4) == 12 and S4.is_subgroup(A4_in_S4)
assert len(S4.centre()) == 1
done("grp.abelian.eg-s4-is-clt")

# ---------------------------------------------------------------------------
# grp.abelian.clt-groups, the remark: instances only. The three cited facts (supersolvable => CLT,
# CLT => solvable, [G:Z(G)] < 12 => CLT) are not proved and not checked in general. Here: every group in
# the standard list of groups of order at most 15 (the list is taken from the classification, not checked
# here), and a few more, is checked against each of them, and against the reduction of the third fact to
# the first ([G:Z(G)] < 12 => supersolvable).


def normal_subgroups(G, subs):
    return [H for H in subs if G.is_normal(H)]


def is_supersolvable(G, subs):
    # supersolvable iff a chain of subgroups normal in G climbs from {e} to G by steps of prime index
    # (a cyclic factor between two normal subgroups refines into prime steps of normal subgroups)
    norm = normal_subgroups(G, subs)
    reach, todo = {frozenset([G.e])}, [frozenset([G.e])]
    while todo:
        N = todo.pop()
        for M in norm:
            if N < M and M not in reach:
                q = len(M) // len(N)
                if all(q % r for r in range(2, q)):
                    reach.add(M)
                    todo.append(M)
    return frozenset(range(G.n)) in reach


def is_solvable(G):
    H = frozenset(range(G.n))
    while len(H) > 1:
        inv = {a: next(b for b in range(G.n) if G.T[a][b] == G.e) for a in H}
        D = G.closure([G.T[G.T[a][b]][G.T[inv[a]][inv[b]]] for a in H for b in H])
        if D == H:
            return False
        H = D
    return True


small = [cyclic_product((n,)) for n in range(1, 16)]
small += [cyclic_product((2, 2)), cyclic_product((2, 4)), cyclic_product((2, 2, 2)), cyclic_product((3, 3)),
          cyclic_product((2, 6))]
small += [dihedral(n) for n in (3, 4, 5, 6, 7)] + [dicyclic(2), dicyclic(3), A4]
assert sorted(G.n for G in small) == sorted(
    [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 12, 12, 12, 13, 14, 14, 15])
more = [dihedral(n) for n in range(8, 13)] + [dicyclic(n) for n in (4, 5, 6)]
more += [S4, direct(A4, cyclic_product((2,)), "A4xC2"), sl2_f3(), metacyclic(7, 3, 2, "C7:C3"),
         metacyclic(5, 4, 2, "F20"), direct(dihedral(4), cyclic_product((2,)), "D4xC2"),
         direct(dicyclic(2), cyclic_product((3,)), "Q8xC3"), direct(dihedral(3), cyclic_product((4,)), "S3xC4")]
table = []
for G in small + more:
    if G.n <= 24:
        G.check_group_axioms()
    subs = G.subgroups()
    index = G.n // len(G.centre())
    clt = is_clt(G, subs)
    ss = is_supersolvable(G, subs)
    solv = is_solvable(G)
    table.append((G.name, G.n, index, clt, ss, solv))
    if ss:
        assert clt, G.name  # fact (i), instance
    if clt:
        assert solv, G.name  # fact (ii), instance
    if index < 12:
        assert ss and clt, G.name  # the reduction and fact (iii), instances
    if G.n < 12:
        assert ss and clt, G.name  # every group of order below 12 is supersolvable; used in exercise 06
non_clt = sorted((name, n, index) for name, n, index, clt, ss, solv in table if not clt)
assert non_clt == [("A4", 12, 12), ("SL2(F3)", 24, 12)], non_clt
# S4 is CLT and not supersolvable; A4 is solvable, not supersolvable and not CLT
info = {name: (clt, ss, solv) for name, n, index, clt, ss, solv in table}
assert info["S4"] == (True, False, True)
assert info["A4"] == (False, False, True)
# the facts the remark takes from elsewhere in the lesson: Z(A4) = {e}, Z(SL2(F3)) has order 2
assert len(A4.centre()) == 1 and len(sl2_f3().centre()) == 2
done("grp.abelian.clt-groups (remark, instances: %d groups)" % len(table))

# ---------------------------------------------------------------------------
# grp.abelian.false-converse-of-lagrange-nonabelian

assert not any(A4.is_normal(Hs) for Hs in subs_a4 if len(Hs) in (2, 3))
three_part = frozenset(x for x in range(A4.n) if A4.order(x) in (1, 3))
assert len(three_part) == 9 and not A4.is_subgroup(three_part)
two_part = frozenset(x for x in range(A4.n) if A4.order(x) in (1, 2))
assert len(two_part) == 4 and A4.is_subgroup(two_part) and A4.is_normal(two_part)
# the two conjugations named in the lesson
c, t = cyc(4, (1, 2, 4)), cyc(4, (1, 2), (3, 4))
cinv = tuple(sorted(range(4), key=lambda i: c[i]))
assert pmul(pmul(c, t), cinv) == cyc(4, (1, 3), (2, 4))
assert pmul(pmul(t, cyc(4, (1, 2, 3))), t) == cyc(4, (1, 4, 2))
assert cyc(4, (1, 4, 2)) not in [cyc(4), cyc(4, (1, 2, 3)), cyc(4, (1, 3, 2))]
done("grp.abelian.false-converse-of-lagrange-nonabelian")

# grp.abelian.false-subgroup-of-given-order-unique and grp.abelian.false-cyclic-subgroup-of-every-order
V4 = cyclic_product((2, 2), "V4")
assert subgroup_orders(V4) == {1: 1, 2: 3, 4: 1}
assert max(V4.order(x) for x in range(V4.n)) == 2
done("grp.abelian.false-subgroup-of-given-order-unique")
done("grp.abelian.false-cyclic-subgroup-of-every-order")

# grp.abelian.false-clt-passes-to-subgroups-and-quotients
A4C2 = direct(A4, cyclic_product((2,)), "A4xC2")
assert is_clt(A4C2) and is_clt(S4, subs_s4) and not is_clt(A4, subs_a4)
# A4 x C2 -> A4, (x, c) -> x, is a surjective homomorphism with kernel of order 2
proj = lambda u: A4C2.el[u][0]
for u in range(A4C2.n):
    for v in range(A4C2.n):
        assert proj(A4C2.mul(u, v)) == A4.mul(proj(u), proj(v))
assert len([u for u in range(A4C2.n) if proj(u) == A4.e]) == 2
# the subgroups of A4 x C2 of orders 6 and 8 named in the lesson
assert len(A4C2.closure([A4C2.i((A4.i(cyc(4, (1, 2, 3))), 1))])) == 6
assert len(A4C2.closure([A4C2.i((x, c)) for x in two_part for c in (0, 1)])) == 8
assert len(A4C2.closure([A4C2.i((A4.e, 1))])) == 2
assert len(A4C2.closure([A4C2.i((A4.i(cyc(4, (1, 2, 3))), 0))])) == 3
assert len(A4C2.closure([A4C2.i((x, 0)) for x in two_part])) == 4
assert len(A4C2.closure([A4C2.i((x, 0)) for x in range(12)])) == 12
# the subgroup of order 6 projects onto <(1 2 3)>, of order 3
six = A4C2.closure([A4C2.i((A4.i(cyc(4, (1, 2, 3))), 1))])
assert {proj(u) for u in six} == set(A4.gen(cyc(4, (1, 2, 3))))
done("grp.abelian.false-clt-passes-to-subgroups-and-quotients")

# ---------------------------------------------------------------------------
# Exercises

# 01: subgroups of orders 2 and 4 of C_2 x C_4 = <a> x <b>
C2C4 = cyclic_product((2, 4), "C2xC4")
g = C2C4.gen
subs = C2C4.subgroups()
assert {H for H in subs if len(H) == 2} == {g((1, 0)), g((0, 2)), g((1, 2))}
four = {H for H in subs if len(H) == 4}
assert four == {g((0, 1)), g((1, 1)), g((1, 0), (0, 2))}
assert g((1, 1)) == frozenset(C2C4.i(t) for t in [(0, 0), (1, 1), (0, 2), (1, 3)])
cyclic_four = {H for H in four if any(C2C4.order(x) == 4 for x in H)}
assert len(cyclic_four) == 2 and g((1, 0), (0, 2)) not in cyclic_four
done("x.grp.abelian.converse-of-lagrange.01")

# 02: C_2^3 has 7 subgroups of order 2 and 7 of order 4
C222 = cyclic_product((2, 2, 2))
assert subgroup_orders(C222) == {1: 1, 2: 7, 4: 7, 8: 1}
assert 7 * 6 // 6 == 7
done("x.grp.abelian.converse-of-lagrange.02")

# 03: abelian groups of order 30 and 16
for ns in prime_power_partitions(30):
    G = cyclic_product(tuple(ns))
    assert 15 in subgroup_orders(G) and any(G.order(x) == 15 for x in range(G.n))
for ns in prime_power_partitions(16):
    G = cyclic_product(tuple(ns))
    assert 8 in subgroup_orders(G)
assert max(cyclic_product((2, 2, 2, 2)).order(x) for x in range(16)) == 2
assert max(cyclic_product((4, 4)).order(x) for x in range(16)) == 4
done("x.grp.abelian.converse-of-lagrange.03")

# 04: (b) A4: every proper subgroup is CLT, A4 is not; (c) groups of order 2p are CLT (D_p and C_2p)
assert all(is_clt(Group([A4.el[x] for x in Hs], pmul, "sub")) for Hs in subs_a4 if len(Hs) < 12)
for p in (3, 5, 7, 11, 13):
    assert is_clt(dihedral(p)) and is_clt(cyclic_product((2 * p,)))
# (a) the splitting d = d1 d2 with d1 = gcd(d, m), d2 = d / d1 dividing n
for m in range(1, 61):
    for n in range(1, 61):
        for d in divisors(m * n):
            d1 = gcd(d, m)
            assert m % d1 == 0 and n % (d // d1) == 0
done("x.grp.abelian.converse-of-lagrange.04")

# 05: C_2 x C_6 has exactly one subgroup of order 3 and one of order 4; no non-cyclic abelian group of
# smaller order has a unique subgroup of an order d with 1 < d < |G|
assert subgroup_orders(C2C6, subs_c2c6)[3] == 1 and subgroup_orders(C2C6, subs_c2c6)[4] == 1
assert sum(1 for x in range(C2C6.n) if C2C6.order(x) == 3) == 2
for (n, ns), (G, subs) in ABELIAN.items():
    if n < 12:
        noncyclic = not any(G.order(x) == n for x in range(n))
        if noncyclic:
            counts = subgroup_orders(G, subs)
            assert all(counts[d] > 1 for d in divisors(n) if 1 < d < n), ns
noncyclic_small = sorted(ns for (n, ns), (G, subs) in ABELIAN.items()
                         if n < 12 and not any(G.order(x) == n for x in range(n)))
assert noncyclic_small == [(2, 2), (2, 2, 2), (3, 3), (4, 2)], noncyclic_small
done("x.grp.abelian.converse-of-lagrange.05")

# 06: every n < 12 is 1, a prime power, or 2p; the groups of order < 12 in the standard list are CLT
# (asserted above); A4 is not CLT
for n in range(1, 12):
    ps = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
    assert len(ps) <= 1 or (n % 2 == 0 and len(ps) == 2 and n // 2 in ps and (n // 2) % 2 == 1)
assert [n for n in range(1, 12) if len([p for p in range(2, n + 1) if n % p == 0 and
                                        all(p % q for q in range(2, p))]) == 2] == [6, 10]
done("x.grp.abelian.converse-of-lagrange.06")

# 07: the flawed step, in C_6 = <g> with p = 2 and a = g^2
C6 = cyclic_product((6,))
N = C6.gen((2,))
assert len(N) == 3
gN_order = next(k for k in range(1, 7) if C6.power(C6.i((1,)), k) in N)
assert gN_order == 2 and C6.order(C6.i((1,))) == 6
assert C6.order(C6.power(C6.i((1,)), 3)) == 2
done("x.grp.abelian.converse-of-lagrange.07")

# 10: in A4 the subgroup <(1 2 3)> has index 4 and lies in no subgroup strictly between it and A4
K3 = A4.gen(cyc(4, (1, 2, 3)))
assert [L for L in subs_a4 if K3 < L < frozenset(range(12))] == []
assert 12 // len(K3) == 4
done("x.grp.abelian.converse-of-lagrange.10")

# 13: SL_2(F_3)
SL = sl2_f3()
SLsubs = SL.subgroups()
orders_sl = [SL.order(x) for x in range(SL.n)]
assert SL.n == 24
assert {k: orders_sl.count(k) for k in set(orders_sl)} == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
minus_I = SL.i((2, 0, 0, 2))
assert orders_sl[minus_I] == 2
assert SL.centre() == frozenset([SL.e, minus_I])
for x in range(SL.n):
    if orders_sl[x] == 4:
        assert SL.mul(x, x) == minus_I
    if orders_sl[x] == 3:
        assert SL.order(SL.mul(minus_I, x)) == 6
assert 12 not in subgroup_orders(SL, SLsubs)
done("x.grp.abelian.converse-of-lagrange.13")

# 14: exactly one subgroup of order d iff, for every prime p dividing d whose power in d is below its
# power in |G|, the elements of p-power order form a cyclic group. Checked for every abelian group of
# order at most 32.


def p_part(n, p):
    q = 1
    while n % p == 0:
        n //= p
        q *= p
    return q


for (n, ns), (G, subs) in ABELIAN.items():
    counts = subgroup_orders(G, subs)
    for d in divisors(n):
        predicted = True
        for p in range(2, n + 1):
            if d % p == 0 and all(p % q for q in range(2, p)) and p_part(d, p) < p_part(n, p):
                Gp = [x for x in range(n) if p_part(n, p) % G.order(x) == 0]
                if not any(G.order(x) == len(Gp) for x in Gp):
                    predicted = False
        assert (counts[d] == 1) == predicted, (ns, d)
# part (a): C_2 x C_6 has exactly one subgroup of order d for d = 1, 3, 4, 12; C_4 x C_2 for d = 1, 8
assert [d for d in divisors(12) if subgroup_orders(C2C6, subs_c2c6)[d] == 1] == [1, 3, 4, 12]
assert [d for d in divisors(8) if subgroup_orders(C2C4)[d] == 1] == [1, 8]
C2C12 = cyclic_product((2, 4, 3))
assert [d for d in divisors(24) if subgroup_orders(C2C12)[d] == 1] == [1, 3, 8, 24]
done("x.grp.abelian.converse-of-lagrange.14 (all abelian groups of order at most 32)")

# 15: subgroups of order 9 in C_3 x C_9
C3C9 = cyclic_product((3, 9))
nine = [H for H in C3C9.subgroups() if len(H) == 9]
assert len(nine) == 4
assert sum(1 for x in range(27) if C3C9.order(x) == 9) == 18
cyc9 = [H for H in nine if any(C3C9.order(x) == 9 for x in H)]
assert len(cyc9) == 3
noncyc = [H for H in nine if H not in cyc9]
assert noncyc == [C3C9.gen((1, 0), (0, 3))]
assert noncyc[0] == frozenset(x for x in range(27) if 3 % C3C9.order(x) == 0)
assert set(cyc9) == {C3C9.gen((0, 1)), C3C9.gen((1, 1)), C3C9.gen((2, 1))}
done("x.grp.abelian.converse-of-lagrange.15")
