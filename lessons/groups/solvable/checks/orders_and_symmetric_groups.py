"""Checks of the concrete claims in 05-orders-and-symmetric-groups.md.

Run from anywhere: python3 lessons/groups/solvable/checks/orders_and_symmetric_groups.py
Needs sympy (pip install sympy) for the derived series of S_6 and S_7.

Small groups are handled by brute force. A group is a set of hashable elements with a
multiplication mul(x, y) meaning "x after y" (the lesson's convention: permutations compose
right to left). Permutations are tuples p with p[i] the image of i; points are numbered from 0
here and from 1 in the lesson. The commutator is [x, y] = x y x^-1 y^-1, as fixed for the
cluster. Each block names the unit whose claims it asserts and prints one line.
"""
from itertools import permutations as _perms, product, combinations
from math import gcd

from sympy import factorint, divisors
from sympy.combinatorics.named_groups import SymmetricGroup


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------- brute-force groups

def closure(gens, mul, e):
    elems = {e}
    frontier = [e]
    gens = list(gens)
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in elems:
                    elems.add(y)
                    new.append(y)
        frontier = new
    return frozenset(elems)


class Grp:
    def __init__(self, elements, mul, inv, e):
        self.G = frozenset(elements)
        self.mul, self.inv, self.e = mul, inv, e

    def gen(self, gens):
        return closure(gens, self.mul, self.e)

    def comm(self, x, y):
        m, i = self.mul, self.inv
        return m(m(x, y), m(i(x), i(y)))

    def derived(self, H):
        return self.gen({self.comm(x, y) for x in H for y in H})

    def series(self, H=None):
        H = self.G if H is None else H
        out = [frozenset(H)]
        while True:
            D = self.derived(out[-1])
            if D == out[-1]:
                return out
            out.append(D)

    def solvable(self, H=None):
        return len(self.series(H)[-1]) == 1

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(x, y), k + 1
        return k

    def is_normal(self, N, H=None):
        H = self.G if H is None else H
        return all(self.mul(self.mul(g, n), self.inv(g)) in N for g in H for n in N)

    def centre(self):
        return frozenset(z for z in self.G if all(self.mul(z, g) == self.mul(g, z) for g in self.G))

    def classes(self):
        left, out = set(self.G), []
        while left:
            x = next(iter(left))
            c = {self.mul(self.mul(g, x), self.inv(g)) for g in self.G}
            out.append(frozenset(c))
            left -= c
        return out

    def subgroups(self):
        """All subgroups: start from the cyclic ones and join with cyclic ones until stable."""
        cyclic = {}
        for g in self.G:
            C = self.gen([g])
            cyclic.setdefault(C, g)
        subs = {C: [g] for C, g in cyclic.items()}
        subs[frozenset([self.e])] = []
        queue = list(subs)
        while queue:
            H = queue.pop()
            for C, g in cyclic.items():
                if g in H:
                    continue
                J = self.gen(subs[H] + [g])
                if J not in subs:
                    subs[J] = subs[H] + [g]
                    queue.append(J)
        return list(subs)

    def sylow_count(self, p, subs=None):
        n = len(self.G)
        pk = 1
        while n % (pk * p) == 0:
            pk *= p
        subs = self.subgroups() if subs is None else subs
        return sum(1 for H in subs if len(H) == pk)


def pmul(p, q):          # p after q
    return tuple(p[q[i]] for i in range(len(q)))


def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def cyc(n, *cycles):
    """The permutation of {1..n} with the given cycles (1-based), as a 0-based tuple."""
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        if length % 2 == 0:
            s = -s
    return s


def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            length += 1
        out.append(length)
    return tuple(sorted(out, reverse=True))


def sym(n):
    els = list(_perms(range(n)))
    return Grp(els, pmul, pinv, tuple(range(n)))


def alt(n):
    els = [p for p in _perms(range(n)) if sign(p) == 1]
    return Grp(els, pmul, pinv, tuple(range(n)))


def is_prime_power(m):
    return m > 1 and len(factorint(m)) == 1


def sylow_options(order, p):
    """The values of n_p allowed by n_p = 1 mod p and n_p dividing the index."""
    pk = 1
    while order % (pk * p) == 0:
        pk *= p
    return [d for d in divisors(order // pk) if d % p == 1]


S3, S4, S5 = sym(3), sym(4), sym(5)
A4, A5 = alt(4), alt(5)
E5 = tuple(range(5))
V4 = frozenset([tuple(range(4)), cyc(4, (1, 2), (3, 4)), cyc(4, (1, 3), (2, 4)), cyc(4, (1, 4), (2, 3))])


# affine groups x -> a x + b of F_p, as pairs (a, b); (a, b) after (c, d) is (ac, ad + b)
def affine(p):
    els = [(a, b) for a in range(1, p) for b in range(p)]
    mul = lambda f, g: ((f[0] * g[0]) % p, (f[0] * g[1] + f[1]) % p)
    inv = lambda f: (pow(f[0], -1, p), (-pow(f[0], -1, p) * f[1]) % p)
    return Grp(els, mul, inv, (1, 0))


# matrices over F_q as tuples of rows
def mat_mul(q):
    def mul(x, y):
        n = len(x)
        return tuple(tuple(sum(x[i][k] * y[k][j] for k in range(n)) % q for j in range(n)) for i in range(n))
    return mul


def det2(x, q):
    return (x[0][0] * x[1][1] - x[0][1] * x[1][0]) % q


def det3(x, q):
    a = x
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])) % q


def mat_group(n, q, keep):
    rows = list(product(range(q), repeat=n))
    els = [m for m in product(rows, repeat=n) if keep(m)]
    mul = mat_mul(q)
    e = tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))
    G = frozenset(els)
    inv_table = {}
    for x in els:
        for y in els:
            if mul(x, y) == e:
                inv_table[x] = y
                break
    return Grp(G, mul, lambda x: inv_table[x], e)


def direct(Gr, Hr):
    els = [(g, h) for g in Gr.G for h in Hr.G]
    mul = lambda x, y: (Gr.mul(x[0], y[0]), Hr.mul(x[1], y[1]))
    inv = lambda x: (Gr.inv(x[0]), Hr.inv(x[1]))
    return Grp(els, mul, inv, (Gr.e, Hr.e))


def cyclic(n):
    return Grp(range(n), lambda a, b: (a + b) % n, lambda a: (-a) % n, 0)


# ---------------------------------------------------------------- the pair

u = "grp.solvable.pair-groups-of-order-20-and-42"
assert sylow_options(20, 5) == [1] and sylow_options(42, 7) == [1]
for p, n in [(5, 20), (7, 42)]:
    F = affine(p)
    assert len(F.G) == n
    T = frozenset((1, b) for b in range(p))
    of_order_p = {x for x in F.G if F.order(x) == p}
    assert of_order_p == T - {F.e}            # the elements of order p are the translations
    assert F.is_normal(T)
    # the quotient by T is the multiplicative group of F_p: the map (a, b) -> a
    assert all(F.mul(x, y)[0] == (x[0] * y[0]) % p for x in F.G for y in F.G)
    # an element x -> a x + b with a != 1 has the fixed point b / (1 - a) and order |a|
    for (a, b) in F.G:
        if a != 1:
            x0 = (b * pow(1 - a, -1, p)) % p
            assert (a * x0 + b) % p == x0
            k = 1
            while pow(a, k, p) != 1:
                k += 1
            assert F.order((a, b)) == k
    assert F.solvable() and [len(H) for H in F.series()] == [n, p, 1]
# F_5^x is cyclic of order 4 (generated by 2), F_7^x cyclic of order 6 (generated by 3)
assert sorted(pow(2, k, 5) for k in range(4)) == [1, 2, 3, 4]
assert sorted(pow(3, k, 7) for k in range(6)) == [1, 2, 3, 4, 5, 6]
assert sylow_options(60, 5) == [1, 6]
done(u)

# ---------------------------------------------------------------- statements and proofs

u = "grp.solvable.an-perfect"
# (a b c) = [(a b d), (a c e)] for every choice of five distinct points of {1,...,5} ...
for a, b, c, d, e in _perms(range(1, 6)):
    assert S5.comm(cyc(5, (a, b, d)), cyc(5, (a, c, e))) == cyc(5, (a, b, c))
# ... and of {1,...,7}, which is enough since the identity only involves its five points
for pts in _perms(range(1, 8), 5):
    a, b, c, d, e = pts
    x, y = cyc(7, (a, b, d)), cyc(7, (a, c, e))
    assert pmul(pmul(x, y), pmul(pinv(x), pinv(y))) == cyc(7, (a, b, c))
# the instance used in the proof
assert S5.comm(cyc(5, (1, 2, 4)), cyc(5, (1, 3, 5))) == cyc(5, (1, 2, 3))
assert A5.derived(A5.G) == A5.G and len(A5.G) == 60
A5set = frozenset(p for p in S5.G if sign(p) == 1)
assert S5.derived(S5.G) == A5set
# the 3-cycles are one class of S_5 and one class of A_5, twenty of them
three = frozenset(p for p in S5.G if cycle_type(p) == (3, 1, 1))
assert len(three) == 20 and three in S5.classes() and three in A5.classes()
for n in (6, 7):
    Sn = SymmetricGroup(n)
    D = Sn.derived_subgroup()
    assert D.order() == Sn.order() // 2 and D.derived_subgroup().order() == D.order()
done(u)

u = "grp.solvable.sn-not-solvable"
expected = {1: [1], 2: [2, 1], 3: [6, 3, 1], 4: [24, 12, 4, 1], 5: [120, 60]}
for n, orders in expected.items():
    assert [len(H) for H in sym(n).series()] == orders
assert sym(4).series()[2] == V4
# A_n is not abelian for n >= 4: two products of 3-cycles in S_4
assert pmul(cyc(4, (1, 2, 3)), cyc(4, (1, 2, 4))) == cyc(4, (1, 3), (2, 4))
assert pmul(cyc(4, (1, 2, 4)), cyc(4, (1, 2, 3))) == cyc(4, (1, 4), (2, 3))
assert len(sym(1).G) == 1 and len(sym(1).series()) == 1
for n in (6, 7):
    ser = SymmetricGroup(n).derived_series()
    assert [H.order() for H in ser] == [SymmetricGroup(n).order(), SymmetricGroup(n).order() // 2]
# |A_n| = n!/2 is not prime for n >= 4
from math import factorial
assert all(not (len(factorint(factorial(n) // 2)) == 1 and list(factorint(factorial(n) // 2).values()) == [1])
           for n in range(4, 12))
done(u)

u = "grp.solvable.smallest-nonsolvable-group"
assert len(A5.G) == 60 and not A5.solvable()
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.18"
# a central element of a Sylow q-subgroup has class size a power of p: instances in S_4 (24 = 2^3 3)
z3 = cyc(4, (1, 2, 3))          # central in its Sylow 3-subgroup (which is cyclic)
z2 = cyc(4, (1, 3), (2, 4))     # central in the Sylow 2-subgroup <(1 2 3 4), (1 3)>
cl = {frozenset(c) for c in S4.classes()}
size = lambda G, x: next(len(c) for c in G.classes() if x in c)
assert size(S4, z3) == 8 and size(S4, z2) == 3
D4 = S4.gen([cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))])
assert len(D4) == 8 and all(S4.mul(z2, g) == S4.mul(g, z2) for g in D4)
# the class sizes of S_4 (24 = 2^3 3) and of A_4 (12 = 2^2 3): each has a prime power above 1
assert sorted(len(c) for c in S4.classes()) == [1, 3, 6, 6, 8]
assert sorted(len(c) for c in A4.classes()) == [1, 3, 4, 4]
# A_5: no class size is a prime power above 1 (asserted again under the false statement)
assert not any(is_prime_power(len(c)) for c in A5.classes())
done(u)

# ---------------------------------------------------------------- examples

u = "grp.solvable.eg-derived-series-of-s5"
ser = S5.series()
assert [len(H) for H in ser] == [120, 60] and ser[1] == A5set
assert S5.derived(A5set) == A5set
done(u)

u = "grp.solvable.eg-orders-below-60-by-shape"


def shape(m):
    f = factorint(m)
    exps = sorted(f.values(), reverse=True)
    if m == 1:
        return "1"
    if len(f) == 1:
        return "p^n"
    if exps == [1, 1]:
        return "pq"
    if exps == [2, 1]:
        return "p^2q"
    if exps == [1, 1, 1]:
        return "pqr"
    return "other"


table = {}
for m in range(1, 60):
    table.setdefault(shape(m), []).append(m)
assert table["p^n"] == [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43,
                        47, 49, 53, 59]
assert table["pq"] == [6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58]
assert table["p^2q"] == [12, 18, 20, 28, 44, 45, 50, 52]
assert table["pqr"] == [30, 42]
assert table["other"] == [24, 36, 40, 48, 54, 56]
assert len(table["p^n"]) == 25 and len(table["pq"]) == 17 and len(table["p^2q"]) == 8
assert sum(len(v) for v in table.values()) == 59
# each of the six has exactly two prime divisors, so Burnside's theorem covers it
assert all(len(factorint(m)) == 2 for m in table["other"])
assert [factorint(m) for m in table["other"]] == [{2: 3, 3: 1}, {2: 2, 3: 2}, {2: 3, 5: 1},
                                                   {2: 4, 3: 1}, {2: 1, 3: 3}, {2: 3, 7: 1}]
# the orders below 60 with three distinct prime divisors are 30 and 42; 60 is the next one
assert [m for m in range(1, 61) if len(factorint(m)) >= 3] == [30, 42, 60]
assert shape(60) == "other"
done(u)

# ---------------------------------------------------------------- false statements

u = "grp.solvable.false-three-primes-always-solvable"
assert factorint(60) == {2: 2, 3: 1, 5: 1}
sizes = sorted(len(c) for c in A5.classes())
assert sizes == [1, 12, 12, 15, 20]
assert not any(is_prime_power(s) for s in sizes)
assert A5.centre() == frozenset([E5])
assert len(factorint(60)) == 3 and sum(factorint(60).values()) == 4
# counted with multiplicity, at most three prime factors means 1, p, p^2, p^3, pq, p^2q or pqr
for m in range(1, 2000):
    f = factorint(m)
    if sum(f.values()) <= 3:
        assert sorted(f.values()) in ([], [1], [2], [3], [1, 1], [1, 2], [1, 1, 1])
done(u)

u = "grp.solvable.false-three-cycle-argument-with-four-points"
threeA4 = [p for p in A4.G if cycle_type(p) == (3, 1)]
assert len(threeA4) == 8
values = {A4.comm(x, y) for x in threeA4 for y in threeA4}
assert values == V4                        # every value lies in V_4, and every element of V_4 occurs
assert A4.derived(A4.G) == V4
assert A4.comm(cyc(4, (1, 2, 4)), cyc(4, (1, 3, 4))) == cyc(4, (1, 4), (2, 3))
assert A4.comm(cyc(4, (1, 2, 3)), cyc(4, (1, 2, 4))) == cyc(4, (1, 2), (3, 4))
done(u)

subsA5 = A5.subgroups()
u = "grp.solvable.false-solvable-proper-subgroups-imply-solvable"
assert len(subsA5) == 59
assert sorted({len(H) for H in subsA5}) == [1, 2, 3, 4, 5, 6, 10, 12, 60]
assert all(A5.solvable(H) for H in subsA5 if len(H) < 60)
assert not A5.solvable()
done(u)

u = "grp.solvable.false-nonsolvable-contains-a5"
GL32 = mat_group(3, 2, lambda m: det3(m, 2) == 1)
assert len(GL32.G) == 168 and factorint(168) == {2: 3, 3: 1, 7: 1}
assert GL32.derived(GL32.G) == GL32.G       # perfect, so not solvable
assert 168 % 5 != 0 and 168 % 60 != 0
# simple: the normal closure of every element other than e is the whole group
for c in GL32.classes():
    x = next(iter(c))
    if x != GL32.e:
        assert GL32.gen(c) == GL32.G
assert sorted(len(c) for c in GL32.classes()) == [1, 21, 24, 24, 42, 56]
done(u)

u = "grp.solvable.false-reduction-without-divisor-closure"
assert 780 == 60 * 13 and sylow_options(780, 13) == [1]
assert [d for d in divisors(60) if d % 13 == 1] == [1]
done(u)

u = "grp.solvable.false-every-simple-group-has-even-order"
C3 = cyclic(3)
assert all(C3.gen([g]) == C3.G for g in C3.G if g != 0)   # no subgroup but 1 and C_3
done(u)

# ---------------------------------------------------------------- exercises

u = "x.grp.solvable.orders-and-symmetric-groups.01"
assert [len(H) for H in sym(1).series()] == [1]
assert [len(H) for H in sym(2).series()] == [2, 1]
assert [len(H) for H in sym(3).series()] == [6, 3, 1]
assert [len(H) for H in sym(4).series()] == [24, 12, 4, 1]
assert [len(H) for H in S5.series()] == [120, 60]
assert [H.order() for H in SymmetricGroup(6).derived_series()] == [720, 360]
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.03"
assert factorint(100) == {2: 2, 5: 2} and sylow_options(100, 5) == [1]
assert factorint(1000) == {2: 3, 5: 3} and sylow_options(1000, 5) == [1]
assert len(S5.G) == 120 and not S5.solvable()
A5C3 = direct(A5, cyclic(3))
assert len(A5C3.G) == 180 and not A5C3.solvable()
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.04"
assert S5.comm(cyc(5, (1, 2, 3)), cyc(5, (1, 2, 4))) == cyc(5, (1, 2), (3, 4))
assert S5.comm(cyc(5, (1, 2, 3)), cyc(5, (1, 5), (2, 4))) == cyc(5, (1, 2, 3, 4, 5))
assert all(sign(p) == 1 for p in [cyc(5, (1, 2, 3)), cyc(5, (1, 2, 4)), cyc(5, (1, 5), (2, 4))])
# every element of A_5 is a commutator of two elements of A_5
comms = {A5.comm(x, y) for x in A5.G for y in A5.G}
assert comms == A5.G
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.05"
subsS4 = S4.subgroups()
assert len(subsS4) == 30
assert S4.sylow_count(2, subsS4) == 3 and S4.sylow_count(3, subsS4) == 4
assert sylow_options(24, 2) == [1, 3] and sylow_options(24, 3) == [1, 4]
assert divisors(8) == [1, 2, 4, 8] and [d for d in divisors(8) if d % 3 == 1] == [1, 4]
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.06"
assert sylow_options(40, 5) == [1]
assert sylow_options(54, 3) == [1]
assert sylow_options(56, 7) == [1, 8] and 8 * 6 == 48 and 56 - 48 == 8
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.07"
assert sylow_options(24, 2) == [1, 3] and sylow_options(36, 3) == [1, 4] and sylow_options(48, 2) == [1, 3]
assert 24 // 3 == 8 and 36 // 4 == 9 and 48 // 3 == 16
assert sym(3).solvable() and S4.solvable()
# an instance of n_2 = 3: in S_4 the kernel of the action on the three Sylow 2-subgroups is V_4
sylow2 = [H for H in subsS4 if len(H) == 8]
kernel = frozenset(g for g in S4.G
                   if all(frozenset(S4.mul(S4.mul(g, h), S4.inv(g)) for h in P) == P for P in sylow2))
assert kernel == V4
# an instance of n_3 = 4: C_3 x A_4 has four Sylow 3-subgroups and the kernel has order 3
C3A4 = direct(cyclic(3), A4)
subs36 = C3A4.subgroups()
syl3 = [H for H in subs36 if len(H) == 9]
assert len(syl3) == 4
ker36 = frozenset(g for g in C3A4.G
                  if all(frozenset(C3A4.mul(C3A4.mul(g, h), C3A4.inv(g)) for h in P) == P for P in syl3))
assert len(ker36) == 3 and all(x[1] == A4.e for x in ker36)
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.08"
from sympy import primerange
pairs = [(p, q) for p in primerange(2, 60) for q in primerange(p + 1, 200)]
assert [(p, q) for p, q in pairs if sylow_options(p * p * q * q, q) != [1]] == [(2, 3)]
assert sylow_options(36, 3) == [1, 4]
# the distractor line is false: n_p need not be 1 (q = 1 mod p for p = 2)
assert sylow_options(100, 2) == [1, 5, 25]
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.10"
A5C2 = direct(A5, cyclic(2))
assert len(A5C2.G) == 120 and not A5C2.solvable()
assert len(A5C2.centre()) == 2 and S5.centre() == frozenset([E5])
assert sum(1 for x in A5C2.G if A5C2.order(x) == 2) == 31
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.11"
assert 210 == 2 * 105 and factorint(105) == {3: 1, 5: 1, 7: 1}
# left multiplication by an element of order 2 in a group of order 2m, m odd, is an odd permutation:
# check in the dihedral groups of orders 10, 30 and the affine group of order 42
for m in (5, 15):
    els = [(k, s) for s in (0, 1) for k in range(m)]          # r^k s^s
    def dmul(x, y, m=m):
        k1, s1 = x
        k2, s2 = y
        return ((k1 + (k2 if s1 == 0 else -k2)) % m, (s1 + s2) % 2)
    idx = {x: i for i, x in enumerate(els)}
    t = (0, 1)
    perm = tuple(idx[dmul(t, x)] for x in els)
    assert sign(perm) == -1
F42 = affine(7)
els = sorted(F42.G)
idx = {x: i for i, x in enumerate(els)}
t = next(x for x in els if F42.order(x) == 2)
assert sign(tuple(idx[F42.mul(t, x)] for x in els)) == -1
done(u)

subsS5 = S5.subgroups()
u = "x.grp.solvable.orders-and-symmetric-groups.12"
assert len(subsS5) == 156
assert all(A5.solvable(H) for H in subsA5 if len(H) < 60)
assert any(len(H) == 60 for H in subsS5)
assert all(A5set <= H for H in subsS5 if len(H) > 24)
assert max(len(H) for H in subsS5 if S5.solvable(H)) == 24
assert {len(H) for H in subsS5 if len(H) > 24} == {60, 120}
S6 = sym(6)
S4xS2 = S6.gen([cyc(6, (1, 2, 3, 4)), cyc(6, (1, 2)), cyc(6, (5, 6))])
assert len(S4xS2) == 48 and S6.solvable(S4xS2)
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.13"
SL25 = mat_group(2, 5, lambda m: det2(m, 5) == 1)
assert len(SL25.G) == 120
Z = SL25.centre()
assert Z == frozenset([((1, 0), (0, 1)), ((4, 0), (0, 4))])
assert SL25.derived(SL25.G) == SL25.G
subsSL = SL25.subgroups()
assert all(SL25.solvable(H) for H in subsSL if len(H) < 120)
normals = [H for H in subsSL if SL25.is_normal(H)]
assert sorted(len(H) for H in normals) == [1, 2, 120]
assert sum(1 for x in SL25.G if SL25.order(x) == 2) == 1          # only -I
done(u)

# Proof C for S_n, "Comparing the three proofs": SL_n(F) is perfect apart from SL_2(F_2) and SL_2(F_3)
u = "grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients"
for q, dorder in [(2, 3), (3, 8), (5, 120), (7, 336)]:
    SL = mat_group(2, q, lambda m, q=q: det2(m, q) == 1)
    assert len(SL.G) == q * (q * q - 1)
    D = SL.derived(SL.G)
    assert len(D) == dorder
    assert (((1, 1), (0, 1)) in D) == (q >= 5)                  # the transvection is a product of commutators only for q >= 5
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.15"
bad = [n for n in range(1, 200) if n % 60 == 0 or n % 168 == 0]
assert bad == [60, 120, 168, 180]
assert not direct(A5, cyclic(2)).solvable() and not A5C3.solvable()
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.16"
assert sylow_options(120, 5) == [1, 6]
assert factorial(6) // 2 == 360 and 360 // 120 == 3 and factorial(3) == 6
done(u)

u = "x.grp.solvable.orders-and-symmetric-groups.17"
assert factorint(63) == {3: 2, 7: 1} and factorint(66) == {2: 1, 3: 1, 11: 1}
assert factorint(88) == {2: 3, 11: 1} and sylow_options(88, 11) == [1]
assert factorint(96) == {2: 5, 3: 1} and sylow_options(96, 2) == [1, 3] and 96 // 3 == 32
assert factorint(150) == {2: 1, 3: 1, 5: 2} and factorint(75) == {3: 1, 5: 2}
assert factorint(156) == {2: 2, 3: 1, 13: 1} and sylow_options(156, 13) == [1]
assert factorint(165) == {3: 1, 5: 1, 11: 1}
assert factorint(168) == {2: 3, 3: 1, 7: 1} and sylow_options(168, 7) == [1, 8]
done(u)
