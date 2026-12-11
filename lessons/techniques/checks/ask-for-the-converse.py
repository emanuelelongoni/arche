"""Checks of the concrete claims in lessons/techniques/ask-for-the-converse.md.

Run from the repository root:
    python3 lessons/techniques/checks/ask-for-the-converse.py
Plain Python; no library is needed.

Conventions. A permutation of 1..n is a tuple p on 0..n-1 with p[i] the image of i, and
pmul(p, q) is "p after q", the lesson's product pq composed right to left. A finite group
is built from a list of elements and a multiplication; it stores a Cayley table on the
indices 0..|G|-1. Subgroups are found by closing under products, and the list of all
subgroups by joining cyclic subgroups until nothing new appears (every subgroup of a
finite group is a join of finitely many cyclic subgroups, so the list is complete).

The claims about "every group of order at most 15" run over the 28 groups of the list in
grp.classification.order-up-to-15. That the list is complete is taken from that lesson; the
script does not prove it.
"""
from itertools import permutations, product
from math import gcd


def done(unit):
    print("ok", unit)


# --- permutations ---------------------------------------------------------------------
def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            p[x - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def sign(p):
    seen, s = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            k += 1
        if k % 2 == 0:
            s = -s
    return s


def cycle_type(p):
    seen, parts = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            k += 1
        parts.append(k)
    return tuple(sorted(parts, reverse=True))


def pclosure(gens):
    e = tuple(range(len(gens[0])))
    seen, todo = {e}, [e]
    while todo:
        g = todo.pop()
        for x in gens:
            h = pmul(g, x)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


# --- finite groups ----------------------------------------------------------------------
class G:
    def __init__(self, name, elems, mul):
        self.name = name
        self.el = list(elems)
        self.ix = {x: i for i, x in enumerate(self.el)}
        n = len(self.el)
        self.n = n
        self.t = [[self.ix[mul(a, b)] for b in self.el] for a in self.el]
        self.e = next(i for i in range(n) if all(self.t[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.t[i][j] == self.e) for i in range(n)]
        self.ord = [self.order(i) for i in range(n)]
        self._subs = None

    def order(self, i):
        k, x = 1, i
        while x != self.e:
            x = self.t[x][i]
            k += 1
        return k

    def pw(self, i, k):
        x = self.e
        for _ in range(k % self.ord[i] if self.ord[i] else k):
            x = self.t[x][i]
        return x

    def gen(self, gens):
        seen, todo = {self.e}, [self.e]
        while todo:
            g = todo.pop()
            for x in gens:
                h = self.t[g][x]
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        return frozenset(seen)

    def abelian(self):
        return all(self.t[a][b] == self.t[b][a] for a in range(self.n) for b in range(a))

    def subgroups(self):
        if self._subs is None:
            subs = {}
            for i in range(self.n):
                subs.setdefault(self.gen([i]), [i])
            changed = True
            while changed:
                changed = False
                items = list(subs.items())
                for a, ga in items:
                    for b, gb in items:
                        if a <= b or b <= a:
                            continue
                        j = self.gen(ga + gb)
                        if j not in subs:
                            subs[j] = ga + gb
                            changed = True
            self._subs = set(subs)
        return self._subs

    def conj(self, g, x):
        return self.t[self.t[g][x]][self.inv[g]]

    def normal(self, H):
        return all(self.conj(g, h) in H for g in range(self.n) for h in H)

    def normaliser(self, H):
        return frozenset(g for g in range(self.n) if all(self.conj(g, h) in H for h in H))

    def orders_of_subgroups(self):
        return sorted({len(H) for H in self.subgroups()})

    def clt(self):
        return set(self.orders_of_subgroups()) == {d for d in range(1, self.n + 1) if self.n % d == 0}

    def cyclic(self):
        return self.n in self.ord

    def stats(self):
        s = {}
        for o in self.ord:
            s[o] = s.get(o, 0) + 1
        return s

    def solutions(self, d):
        return sum(1 for i in range(self.n) if self.pw(i, d) == self.e)

    def product_set(self, H, K):
        return frozenset(self.t[h][k] for h in H for k in K)

    def classes(self):
        seen, out = set(), []
        for x in range(self.n):
            if x in seen:
                continue
            c = {self.conj(g, x) for g in range(self.n)}
            seen |= c
            out.append(c)
        return out

    def small_gens(self):
        gens, H = [], frozenset([self.e])
        while len(H) < self.n:
            best = max(range(self.n), key=lambda i: len(self.gen(gens + [i])))
            gens.append(best)
            H = self.gen(gens)
        return gens

    def automorphisms(self):
        gens = self.small_gens()
        out = []
        cands = [[j for j in range(self.n) if self.ord[j] == self.ord[g]] for g in gens]
        for imgs in product(*cands):
            f = {self.e: self.e}
            todo, ok = [self.e], True
            while todo and ok:
                x = todo.pop()
                for g, y in zip(gens, imgs):
                    xg, v = self.t[x][g], self.t[f[x]][y]
                    if xg in f:
                        if f[xg] != v:
                            ok = False
                            break
                    else:
                        f[xg] = v
                        todo.append(xg)
            if not ok or len(set(f.values())) != self.n:
                continue
            if all(f[self.t[a][b]] == self.t[f[a]][f[b]] for a in range(self.n) for b in range(self.n)):
                out.append(tuple(f[i] for i in range(self.n)))
        return out

    def solvable(self):
        H = frozenset(range(self.n))
        while True:
            comms = {self.t[self.t[a][b]][self.inv[self.t[b][a]]] for a in H for b in H}
            D = self.gen(list(comms))
            if D == H:
                return len(H) == 1
            H = D


def cyclic(n):
    return G(f"C{n}", range(n), lambda a, b: (a + b) % n)


def abelian_prod(*ns):
    return G("x".join(f"C{n}" for n in ns), product(*[range(n) for n in ns]),
             lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns)))


def dihedral(n):  # order 2n; (k, f) = r^k s^f
    return G(f"D{n}", product(range(n), range(2)),
             lambda a, b: ((a[0] + (-1) ** a[1] * b[0]) % n, (a[1] + b[1]) % 2))


def dicyclic(n):  # order 4n; (k, f) = x^k y^f, x^(2n) = e, y^2 = x^n, y x y^-1 = x^-1
    m = 2 * n
    return G("Q8" if n == 2 else f"Dic{n}", product(range(m), range(2)),
             lambda a, b: ((a[0] + (-1) ** a[1] * b[0] + n * (a[1] * b[1])) % m, (a[1] + b[1]) % 2))


def permgroup(name, gens):
    return G(name, sorted(pclosure(gens)), pmul)


def direct(A, B, name):
    return G(name, product(range(A.n), range(B.n)), lambda a, b: (A.t[a[0]][b[0]], B.t[a[1]][b[1]]))


S3 = dihedral(3)
D4 = dihedral(4)
Q8 = dicyclic(2)
A4 = permgroup("A4", [perm(4, (1, 2, 3)), perm(4, (1, 2), (3, 4))])
S4 = permgroup("S4", [perm(4, (1, 2)), perm(4, (1, 2, 3, 4))])
A5 = permgroup("A5", [perm(5, (1, 2, 3)), perm(5, (1, 2, 3, 4, 5))])
S5 = permgroup("S5", [perm(5, (1, 2)), perm(5, (1, 2, 3, 4, 5))])

LIST = [cyclic(n) for n in range(1, 16)] + [
    abelian_prod(2, 2), S3, abelian_prod(2, 4), abelian_prod(2, 2, 2), D4, Q8,
    abelian_prod(3, 3), dihedral(5), abelian_prod(2, 6), A4, dihedral(6), dicyclic(3), dihedral(7)]
assert len(LIST) == 28 and sorted(g.n for g in LIST) == sorted(
    [1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 12, 12, 12, 13, 14, 14, 15])


def by_name(name):
    return next(g for g in LIST if g.name == name)


def all_normal(g):
    return all(g.normal(H) for H in g.subgroups())


# =========================================================================================
# Problem 1: a group all of whose subgroups are normal need not be abelian; Q8 is the
# smallest witness.
for g in LIST:
    if g.n < 8 and all_normal(g):
        assert g.abelian(), g.name
assert not all_normal(S3) and not all_normal(D4)
assert all_normal(Q8) and not Q8.abelian()
H = S3.gen([S3.ix[(0, 1)]])
assert len(H) == 2 and not S3.normal(H)
H = D4.gen([D4.ix[(0, 1)]])
assert not D4.normal(H)
assert len(Q8.subgroups()) == 6  # 1, {+-1}, <i>, <j>, <k>, Q8
assert sorted(g.name for g in LIST if all_normal(g) and not g.abelian()) == ["Q8"]
assert Q8.stats() == {1: 1, 2: 1, 4: 6}  # -1 is the only element of order 2
p13 = perm(3, (1, 3))
assert pmul(pmul(p13, perm(3, (1, 2))), pinv(p13)) == perm(3, (2, 3))  # (1 3) carries (1 2) to (2 3)
done("problem-1")

# Problem 2: x^d = e has at most d solutions for all d  iff  cyclic, for every group in the list.
for g in LIST:
    bound = all(g.solutions(d) <= d for d in range(1, g.n + 1))
    assert bound == g.cyclic(), g.name
    if g.cyclic():
        assert all(g.solutions(d) == gcd(d, g.n) for d in range(1, g.n + 1))
V4 = by_name("C2xC2")
assert V4.solutions(2) == 4 and S3.solutions(2) == 4
assert Q8.solutions(2) == 2 and Q8.solutions(4) == 8
for n in range(1, 61):  # the totient identity
    phi = lambda m: sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)
    assert sum(phi(d) for d in range(1, n + 1) if n % d == 0) == n
done("problem-2")


# Problem 3: conjugacy in A_n.
def an_split_types(n):
    """Cycle types of A_n whose S_n-class splits, by comparing centralisers."""
    Sn = list(permutations(range(n)))
    out, reps = {}, {}
    for x in Sn:
        if sign(x) == 1:
            reps.setdefault(cycle_type(x), x)
    for ct, x in reps.items():
        cent = [g for g in Sn if pmul(g, x) == pmul(x, g)]
        split = all(sign(g) == 1 for g in cent)
        out[ct] = split
    return out


A3 = permgroup("A3", [perm(3, (1, 2, 3))])
c, c2 = A3.ix[perm(3, (1, 2, 3))], A3.ix[perm(3, (1, 3, 2))]
assert A3.abelian() and A3.conj(0, c) == c and all(A3.conj(g, c) != c2 for g in range(3))
x, y = A4.ix[perm(4, (1, 2, 3))], A4.ix[perm(4, (1, 3, 2))]
assert all(A4.conj(g, x) != y for g in range(12))
assert sorted(len(k) for k in A4.classes()) == [1, 3, 4, 4]
c123 = perm(4, (1, 2, 3))
assert sorted(g for g in S4.el if pmul(g, c123) == pmul(c123, g)) == sorted(pclosure([c123]))
assert sum(1 for g in S4.el if cycle_type(g) == (3, 1)) == 8
# For n = 1, A_1 = S_1 and no class splits; the criterion "centraliser inside A_n" is only
# meaningful when A_n != S_n, which is why the lesson says n >= 2.
assert len(list(permutations(range(1)))) == 1
for n in range(2, 8):
    split = an_split_types(n)
    for ct, s in split.items():
        distinct_odd = len(set(ct)) == len(ct) and all(k % 2 == 1 for k in ct)
        assert s == distinct_odd, (n, ct)
        # the sufficient condition of the solution: an even part, or a repeated part
        if any(k % 2 == 0 for k in ct) or len(set(ct)) < len(ct):
            assert not s
# the odd permutations named in the solution commute with the given ones
s = perm(4, (1, 2), (3, 4))
assert sign(perm(4, (1, 2))) == -1 and pmul(perm(4, (1, 2)), s) == pmul(s, perm(4, (1, 2)))
t = perm(5, (1, 2, 3))
assert pmul(perm(5, (4, 5)), t) == pmul(t, perm(5, (4, 5)))
done("problem-3")

# =========================================================================================
# eg-converse-of-lagrange
for g in LIST:
    if g.n < 12:
        assert g.clt(), g.name
assert A4.orders_of_subgroups() == [1, 2, 3, 4, 12]
assert sorted(g.name for g in LIST if not g.clt()) == ["A4"]
assert S4.clt()
assert S4.orders_of_subgroups() == [1, 2, 3, 4, 6, 8, 12, 24]
three_cycles = [x for x in A4.el if cycle_type(x) == (3, 1)]
assert len(three_cycles) == 8
assert all(pmul(pmul(x, x), pmul(x, x)) == x for x in three_cycles)  # x = (x^2)^2
squares = {A4.t[g][g] for g in range(A4.n)}
assert len(squares) == 9  # e and the eight 3-cycles: more than 6
# orders below 12: 1, a prime power, or twice an odd prime
def prime_power(n):
    ps = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
    return len(ps) == 1
assert [n for n in range(2, 12) if prime_power(n)] == [2, 3, 4, 5, 7, 8, 9, 11]
assert [n for n in range(2, 12) if not prime_power(n)] == [6, 10]
assert len(LIST) == 28
done("tech.ask-for-the-converse.eg-converse-of-lagrange")

# eg-coprime-product-cyclic
for m in range(1, 13):
    for n in range(1, 13):
        g = abelian_prod(m, n)
        L = m * n // gcd(m, n)
        assert max(g.ord) == L
        assert g.cyclic() == (gcd(m, n) == 1)
done("tech.ask-for-the-converse.eg-coprime-product-cyclic")

# eg-two-converses: commuting elements of coprime orders
for g in [S5] + LIST:
    for a in range(g.n):
        for b in range(g.n):
            if g.t[a][b] == g.t[b][a]:
                ab = g.t[a][b]
                L = g.ord[a] * g.ord[b] // gcd(g.ord[a], g.ord[b])
                assert L % g.ord[ab] == 0
                if g.ord[ab] == g.ord[a] * g.ord[b]:
                    assert gcd(g.ord[a], g.ord[b]) == 1
# the second converse: no witness in S5 (so none in any subgroup of S5), one in S6
for a in range(S5.n):
    for b in range(S5.n):
        oa, ob = S5.ord[a], S5.ord[b]
        if oa > 1 and ob > 1 and gcd(oa, ob) == 1 and S5.ord[S5.t[a][b]] == oa * ob:
            assert S5.t[a][b] == S5.t[b][a]
a, b = perm(6, (5, 6)), perm(6, (1, 2, 3), (4, 5, 6))
ab, ba = pmul(a, b), pmul(b, a)
assert ab == perm(6, (1, 2, 3), (4, 6)) and ba == perm(6, (1, 2, 3), (4, 5)) and ab != ba
W = permgroup("W", [a, b])
assert W.n == 18 and W.ord[W.ix[a]] == 2 and W.ord[W.ix[b]] == 3 and W.ord[W.ix[ab]] == 6
assert W.gen([W.ix[perm(6, (1, 2, 3))], W.ix[perm(6, (4, 5, 6))], W.ix[a]]) == frozenset(range(18))
# every group of order at most 15 in the list: no witness either
for g in LIST:
    for a in range(g.n):
        for b in range(g.n):
            oa, ob = g.ord[a], g.ord[b]
            if oa > 1 and ob > 1 and gcd(oa, ob) == 1 and g.ord[g.t[a][b]] == oa * ob:
                assert g.t[a][b] == g.t[b][a], g.name
done("tech.ask-for-the-converse.eg-two-converses")


# eg-converse-of-fermat
def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))


def mult_order(a, n):
    k, x = 1, a % n
    while x != 1:
        x = x * a % n
        k += 1
    return k


pseudo2 = [n for n in range(3, 2000, 2) if not is_prime(n) and pow(2, n - 1, n) == 1]
assert pseudo2[0] == 341 and 341 == 11 * 31
carm = [n for n in range(2, 600) if not is_prime(n)
        and all(pow(a, n - 1, n) == 1 for a in range(1, n) if gcd(a, n) == 1)]
assert carm == [561] and 561 == 3 * 11 * 17
phi = lambda m: sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)
assert phi(561) == 320
assert max(mult_order(a, 561) for a in range(1, 561) if gcd(a, 561) == 1) == 80
for n in range(2, 1500):
    has_full = any(mult_order(a, n) == n - 1 for a in range(1, n) if gcd(a, n) == 1)
    assert has_full == is_prime(n), n
    assert (phi(n) == n - 1) == is_prime(n)
# Lucas's test as stated: a^(n-1) = 1 and a^((n-1)/q) != 1 for each prime q dividing n - 1
for n in range(3, 1500):
    qs = [q for q in range(2, n) if (n - 1) % q == 0 and is_prime(q)]
    passes = any(gcd(a, n) == 1 and pow(a, n - 1, n) == 1 and all(pow(a, (n - 1) // q, n) != 1 for q in qs)
                 for a in range(2, n))
    assert passes == is_prime(n), n
assert mult_order(3, 7) == 6 and pow(3, 2, 7) == 2 and pow(3, 3, 7) == 6
assert pow(3, 3, 4) == 3 and pow(5, 5, 6) == 5 and pow(2, 8, 9) == 4 and pow(2, 14, 15) == 4
assert all(80 % mult_order(a, 561) == 0 for a in range(1, 561) if gcd(a, 561) == 1) and 560 % 80 == 0
done("tech.ask-for-the-converse.eg-converse-of-fermat")

# eg-hall-converse
assert A5.orders_of_subgroups() == [1, 2, 3, 4, 5, 6, 10, 12, 60]
assert len(A5.subgroups()) == 59
assert not A5.solvable() and S4.solvable() and A4.solvable()
assert 8 in S4.orders_of_subgroups() and 3 in S4.orders_of_subgroups()
assert 15 not in A5.orders_of_subgroups() and 20 not in A5.orders_of_subgroups()
assert sum(1 for H in A5.subgroups() if len(H) == 12) == 5
# the five subgroups of order 12 are the point stabilisers, each the even permutations of the
# other four points, a copy of A4
stabs = {frozenset(i for i in range(60) if A5.el[i][pt] == pt) for pt in range(5)}
assert {H for H in A5.subgroups() if len(H) == 12} == stabs
for H in stabs:
    sub = G("stab", [A5.el[i] for i in H], pmul)
    assert sorted(sub.ord) == sorted(A4.ord) and not sub.abelian()
    assert sorted(len(k) for k in sub.classes()) == [1, 3, 4, 4]
# in S4: <(1 2 3)> has order 3, and <(1 2 3 4), (1 3)> is the symmetry group of the square
assert len(pclosure([perm(4, (1, 2, 3))])) == 3
sq = pclosure([perm(4, (1, 2, 3, 4)), perm(4, (1, 3))])
edges = {frozenset(e) for e in ((0, 1), (1, 2), (2, 3), (3, 0))}
assert sq == {g for g in S4.el if {frozenset(g[v] for v in e) for e in edges} == edges} and len(sq) == 8
done("tech.ask-for-the-converse.eg-hall-converse")

# =========================================================================================
# false-aut-abelian-means-cyclic
for g in LIST:
    auts = g.automorphisms()
    comp = lambda f, h: tuple(f[h[i]] for i in range(g.n))
    ab = all(comp(f, h) == comp(h, f) for f in auts for h in auts)
    assert ab == g.cyclic(), g.name
    if g.cyclic():
        assert len(auts) == phi(g.n) if g.n > 1 else len(auts) == 1
sizes = {g.name: len(g.automorphisms()) for g in LIST if not g.cyclic()}
assert sizes["C2xC2"] == 6 and sizes["D3"] == 6 and sizes["C2xC4"] == 8 and sizes["D4"] == 8
assert sizes["Q8"] == 24 and sizes["C2xC2xC2"] == 168 and sizes["C3xC3"] == 48
done("tech.ask-for-the-converse.false-aut-abelian-means-cyclic")

# false-one-hall-subgroup-is-enough
assert all(not A5.normal(H) for H in A5.subgroups() if 1 < len(H) < 60)  # A5 is simple
assert not A5.abelian() and not A5.solvable()
assert all(60 // len(H) == 5 for H in A5.subgroups() if len(H) == 12)  # Hall {2, 3}-subgroups
assert 20 not in A5.orders_of_subgroups() and 15 not in A5.orders_of_subgroups()  # {2,5}, {3,5} fail
done("tech.ask-for-the-converse.false-one-hall-subgroup-is-enough")

# false-solvable-groups-are-clt
assert A4.solvable() and not A4.clt()
V = frozenset(A4.ix[x] for x in [perm(4), perm(4, (1, 2), (3, 4)), perm(4, (1, 3), (2, 4)), perm(4, (1, 4), (2, 3))])
assert A4.gen([A4.t[A4.t[x][y]][A4.inv[A4.t[y][x]]] for x in range(12) for y in range(12)]) == V and len(V) == 4
assert not any(A4.normal(H) for H in A4.subgroups() if len(H) in (2, 3))
assert sorted(len(H) for H in A4.subgroups() if A4.normal(H)) == [1, 4, 12]
assert all(g.solvable() for g in LIST)
# S3 is supersolvable but has no normal subgroup of order 2: the abelian proof stops for d = 2
A3s = S3.gen([S3.ix[(1, 0)]])
assert len(A3s) == 3 and S3.normal(A3s)
twos = [H for H in S3.subgroups() if len(H) == 2]
assert len(twos) == 3 and not any(S3.normal(H) for H in twos)
H0 = twos[0]
assert all(any(frozenset(S3.conj(g, h) for h in H0) == H for g in range(6)) for H in twos)
done("tech.ask-for-the-converse.false-solvable-groups-are-clt")

# Near techniques: drop a hypothesis / converse for "finite abelian => CLT"; dualise for cyclic.
assert S3.clt() and not S3.abelian()
for g in LIST:
    if g.cyclic():
        for H in g.subgroups():
            assert any(len(H) == g.ord[h] for h in H)  # subgroups of cyclic groups are cyclic
for g in (V4, S3):
    assert not g.cyclic()
    for N in g.subgroups():
        if len(N) > 1 and g.normal(N):
            assert g.n // len(N) in (1, 2)  # the quotient has order 1 or 2, so is cyclic
    for H in g.subgroups():
        if len(H) < g.n:
            assert any(len(H) == g.ord[h] for h in H)
assert sorted(len(H) for H in S3.subgroups() if S3.normal(H) and len(H) > 1) == [3, 6]
# the converse worth asking for the search paragraph: at most n subgroups
assert [len(cyclic(n).subgroups()) for n in range(1, 5)] == [1, 2, 2, 3]
for n in range(1, 16):  # C_n has one subgroup per divisor of n, so at most n (round 2, objection 1)
    tau = sum(1 for d in range(1, n + 1) if n % d == 0)
    assert len(cyclic(n).subgroups()) == tau <= n
assert len(V4.subgroups()) == 5 and sum(1 for H in V4.subgroups() if len(H) == 2) == 3
done("near-techniques")

# =========================================================================================
# Exercise 1: only subgroups e and G  iff  order 1 or prime.
for g in LIST:
    assert (len(g.subgroups()) <= 2) == (g.n == 1 or is_prime(g.n)), g.name
done("x.tech.ask-for-the-converse.01")


# Exercise 2: every left coset equal to some right coset implies normal.
def left_cosets_are_right(g, H):
    lefts = {frozenset(g.t[x][h] for h in H) for x in range(g.n)}
    rights = {frozenset(g.t[h][x] for h in H) for x in range(g.n)}
    return lefts <= rights


for g in LIST + [S4]:
    for H in g.subgroups():
        assert left_cosets_are_right(g, H) == g.normal(H), g.name
done("x.tech.ask-for-the-converse.02")

# Exercise 3: element orders divide the group order.
for g in LIST + [S4, A5]:
    assert all(g.n % o == 0 for o in g.ord)
done("x.tech.ask-for-the-converse.03")

# Exercise 4: MN is normal for normal M, N.
for g in LIST + [S4]:
    nor = [H for H in g.subgroups() if g.normal(H)]
    for M in nor:
        for N in nor:
            MN = g.product_set(M, N)
            assert MN in g.subgroups() and g.normal(MN)
            assert MN == g.gen(list(M | N))  # MN is the join
            assert g.normal(M & N)
done("x.tech.ask-for-the-converse.04")

# Exercise 5: a subgroup of prime index need not be normal; S3 is the smallest witness.
H = S3.gen([S3.ix[(0, 1)]])
assert S3.n // len(H) == 3 and not S3.normal(H)
for g in LIST:
    if g.n < 6:
        assert g.abelian()
assert pmul(pmul(p13, perm(3, (1, 2))), pinv(p13)) == perm(3, (2, 3))
C6 = by_name("C6")
H6 = C6.gen([3])
assert len(H6) == 2 and C6.n // len(H6) == 3 and C6.normal(H6)  # normal, index 3, not the smallest prime
done("x.tech.ask-for-the-converse.05")


# Exercise 6: power maps.
def power_identity(g, n):
    return all(g.pw(g.t[x][y], n) == g.t[g.pw(x, n)][g.pw(y, n)] for x in range(g.n) for y in range(g.n))


Heis = G("H27", product(range(3), repeat=3),
         lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3, (u[2] + v[2] + u[0] * v[1]) % 3))
assert Heis.n == 27 and not Heis.abelian() and set(Heis.ord) == {1, 3}
assert power_identity(Heis, 3) and power_identity(Heis, 4)
assert not power_identity(Heis, 2) and not power_identity(Heis, 5)
assert [n for n in range(1, 13) if power_identity(Heis, n)] == [1, 3, 4, 6, 7, 9, 10, 12]
for g in LIST + [S4]:
    if not g.abelian():
        assert not power_identity(g, 3), g.name
        assert not power_identity(g, 2), g.name
        assert not any(power_identity(g, n) and power_identity(g, n + 1) and power_identity(g, n + 2)
                       for n in range(1, 30)), g.name
assert not any(power_identity(Heis, n) and power_identity(Heis, n + 1) and power_identity(Heis, n + 2)
               for n in range(1, 30))
done("x.tech.ask-for-the-converse.06")

# Exercise 7: classes of A5.
sizes = sorted(len(k) for k in A5.classes())
assert sizes == [1, 12, 12, 15, 20]
fc = A5.ix[perm(5, (1, 2, 3, 4, 5))]
assert len([g for g in range(60) if A5.t[g][fc] == A5.t[fc][g]]) == 5
S5_cent = [g for g in S5.el if pmul(g, perm(5, (1, 2, 3, 4, 5))) == pmul(perm(5, (1, 2, 3, 4, 5)), g)]
assert len(S5_cent) == 5 and all(sign(g) == 1 for g in S5_cent)
assert sum(1 for g in S5.el if cycle_type(g) == (5,)) == 24
assert sum(1 for g in S5.el if cycle_type(g) == (3, 1, 1)) == 20
assert sum(1 for g in S5.el if cycle_type(g) == (2, 2, 1)) == 15
fcinv = A5.ix[pinv(perm(5, (1, 2, 3, 4, 5)))]
sq = A5.ix[perm(5, (1, 3, 5, 2, 4))]
cls = next(k for k in A5.classes() if fc in k)
x5 = perm(5, (1, 2, 3, 4, 5))
g1, g2 = perm(5, (2, 5), (3, 4)), perm(5, (2, 3, 5, 4))
assert pmul(pmul(g1, x5), pinv(g1)) == pinv(x5) and sign(g1) == 1
assert pmul(pmul(g2, x5), pinv(g2)) == pmul(x5, x5) == perm(5, (1, 3, 5, 2, 4)) and sign(g2) == -1
assert pmul(perm(5, (1, 2)), perm(5, (1, 2), (3, 4))) == pmul(perm(5, (1, 2), (3, 4)), perm(5, (1, 2)))
assert fcinv in cls and sq not in cls
done("x.tech.ask-for-the-converse.07")

# Exercise 8: order statistics.
C4C4 = abelian_prod(4, 4)
C2Q8 = direct(cyclic(2), Q8, "C2xQ8")
assert C4C4.stats() == C2Q8.stats() == {1: 1, 2: 3, 4: 12}
assert C4C4.abelian() and not C2Q8.abelian()


def partitions(k, top=None):
    if k == 0:
        yield ()
        return
    for a in range(min(k, top or k), 0, -1):
        for rest in partitions(k - a, a):
            yield (a,) + rest


for p, kmax in ((2, 6), (3, 4), (5, 3)):
    for k in range(1, kmax + 1):
        seen = {}
        for lam in partitions(k):
            # number of solutions of x^(p^j) = e in the product of C_(p^a), a in lam
            counts = tuple(p ** sum(min(a, j) for a in lam) for j in range(k + 1))
            assert counts not in seen, (p, lam, seen.get(counts))
            seen[counts] = lam
        if p == 2 and k <= 4:
            for lam in partitions(k):
                g = abelian_prod(*[p ** a for a in lam])
                assert all(g.solutions(p ** j) == p ** sum(min(a, j) for a in lam) for j in range(k + 1))
done("x.tech.ask-for-the-converse.08")

# Exercise 9: a unique subgroup of each prime order.
def unique_prime_subgroups(g):
    ps = [p for p in range(2, g.n + 1) if g.n % p == 0 and is_prime(p)]
    return all(sum(1 for H in g.subgroups() if len(H) == p) == 1 for p in ps)


assert unique_prime_subgroups(Q8) and not Q8.cyclic()
for g in LIST:
    if g.n < 8 or g.abelian():
        assert unique_prime_subgroups(g) == g.cyclic(), g.name
assert sorted(g.name for g in LIST if unique_prime_subgroups(g) and not g.cyclic()) == ["Dic3", "Q8"]
assert sorted(g.name for g in LIST if g.n < 8 and not g.cyclic()) == ["C2xC2", "D3"]
for g in (V4, S3):
    assert sum(1 for H in g.subgroups() if len(H) == 2) == 3
assert [by_name(nm).stats().get(2, 0) for nm in ("C2xC4", "C2xC2xC2", "D4", "Q8")] == [3, 7, 5, 1]
assert sorted(g.name for g in LIST if g.n == 8 and not g.cyclic()) == ["C2xC2xC2", "C2xC4", "D4", "Q8"]
done("x.tech.ask-for-the-converse.09")

# Exercise 10: at most one subgroup of each order  iff  cyclic.
for g in LIST + [S4]:
    sizes = [len(H) for H in g.subgroups()]
    one_each = len(sizes) == len(set(sizes))
    assert one_each == g.cyclic(), g.name
    if one_each:
        assert all(g.solutions(d) <= d for d in range(1, g.n + 1))
done("x.tech.ask-for-the-converse.10")

# Exercise 11: groups of order pq.
for q in range(3, 60):
    if not is_prime(q):
        continue
    for p in range(2, q):
        if not is_prime(p):
            continue
        ts = [t for t in range(2, q) if mult_order(t, q) == p]
        assert bool(ts) == ((q - 1) % p == 0), (p, q)
        assert len(ts) == (p - 1 if (q - 1) % p == 0 else 0)
for p, q in ((2, 3), (2, 5), (3, 7), (5, 11), (3, 13)):
    t = next(t for t in range(2, q) if mult_order(t, q) == p)
    sd = G(f"C{q}:C{p}", product(range(q), range(p)),
           lambda u, v, t=t, q=q, p=p: ((u[0] + pow(t, u[1], q) * v[0]) % q, (u[1] + v[1]) % p))
    assert sd.n == p * q and not sd.abelian()
assert mult_order(2, 7) == 3 and mult_order(3, 11) == 5 and pow(3, 5, 11) == 1
for p, q in ((3, 5), (3, 11), (5, 7)):
    assert (q - 1) % p != 0
done("x.tech.ask-for-the-converse.11")

# Exercise 12: the flawed proof.
i, j = Q8.ix[(1, 0)], Q8.ix[(0, 1)]
mi = Q8.ix[(2, 0)]
inter = Q8.gen([i]) & Q8.gen([j])
assert inter == frozenset([Q8.e, mi])
comm = Q8.t[Q8.t[Q8.t[i][j]][Q8.inv[i]]][Q8.inv[j]]
assert comm == mi
for g in LIST:
    if all_normal(g) and all(o == 1 or is_prime(o) for o in g.ord):
        assert g.abelian(), g.name
# where the trivial intersection holds, the argument is sound: x, y commute
for x in range(8):
    for y in range(8):
        if Q8.gen([x]) & Q8.gen([y]) == frozenset([Q8.e]):
            assert Q8.t[x][y] == Q8.t[y][x]
done("x.tech.ask-for-the-converse.12")

# Exercise 13: a normal Sylow subgroup is the only one.
for g in LIST + [S4]:
    for p in range(2, g.n + 1):
        if g.n % p or not is_prime(p):
            continue
        pk = 1
        while g.n % (pk * p) == 0:
            pk *= p
        syl = [H for H in g.subgroups() if len(H) == pk]
        assert any(g.normal(H) for H in syl) == (len(syl) == 1)
assert sum(1 for H in S4.subgroups() if len(H) == 8) == 3
done("x.tech.ask-for-the-converse.13")


# Exercise 14: the normaliser condition.
def normaliser_condition(g):
    return all(len(g.normaliser(H)) > len(H) for H in g.subgroups() if len(H) < g.n)


def sylows_normal(g):
    for p in range(2, g.n + 1):
        if g.n % p or not is_prime(p):
            continue
        pk = 1
        while g.n % (pk * p) == 0:
            pk *= p
        if sum(1 for H in g.subgroups() if len(H) == pk) != 1:
            return False
    return True


for g in LIST + [S4, A5]:
    assert normaliser_condition(g) == sylows_normal(g), g.name
H = S3.gen([S3.ix[(0, 1)]])
assert S3.normaliser(H) == H
H = A4.gen([A4.ix[perm(4, (1, 2, 3))]])
assert A4.normaliser(H) == H
assert normaliser_condition(D4) and normaliser_condition(Q8)
# N_G(P) is self-normalising for a Sylow P (instances)
for g in (S3, A4, S4, A5, dihedral(5), dihedral(6)):
    for p in (2, 3, 5):
        if g.n % p:
            continue
        pk = 1
        while g.n % (pk * p) == 0:
            pk *= p
        for P in [H for H in g.subgroups() if len(H) == pk]:
            N = g.normaliser(P)
            assert g.normaliser(N) == N
done("x.tech.ask-for-the-converse.14")

# Exercise 15: all subgroups permute but not all are normal; M16.
def all_permute(g):
    subs = g.subgroups()
    return all(g.product_set(H, K) in subs for H in subs for K in subs)


M16 = G("M16", product(range(8), range(2)),
        lambda u, v: ((u[0] + pow(5, u[1], 8) * v[0]) % 8, (u[1] + v[1]) % 2))
assert M16.n == 16 and not M16.abelian()
assert all_permute(M16)
b = M16.ix[(0, 1)]
Hb = M16.gen([b])
assert len(Hb) == 2 and not M16.normal(Hb)
a = M16.ix[(1, 0)]
assert M16.conj(a, b) == M16.ix[(4, 1)]  # a b a^-1 = a^4 b
assert len(M16.subgroups()) == 11
assert sorted(len(H) for H in M16.subgroups() if not M16.normal(H)) == [2, 2]
a4b = M16.ix[(4, 1)]
assert {H for H in M16.subgroups() if not M16.normal(H)} == {Hb, M16.gen([a4b])}
assert M16.product_set(Hb, M16.gen([a4b])) == frozenset(M16.ix[x] for x in [(0, 0), (0, 1), (4, 1), (4, 0)])
for g in LIST:
    if all_permute(g):
        assert all_normal(g), g.name
assert all_permute(Q8) and not all_permute(D4) and not all_permute(S3)
assert sorted(g.name for g in LIST if not g.abelian()) == sorted(
    ["D3", "D4", "Q8", "D5", "A4", "D6", "Dic3", "D7"])
for n in range(3, 8):  # in D_n, {e, s}{e, rs} = {e, s, rs, r^-1}, not a subgroup
    Dn = dihedral(n)
    P = Dn.product_set(Dn.gen([Dn.ix[(0, 1)]]), Dn.gen([Dn.ix[(1, 1)]]))
    assert P == frozenset(Dn.ix[x] for x in [(0, 0), (0, 1), (1, 1), (n - 1, 0)])
    assert Dn.ix[(n - 2, 0)] not in P and P not in Dn.subgroups()
P = A4.product_set(A4.gen([A4.ix[perm(4, (1, 2, 3))]]), A4.gen([A4.ix[perm(4, (1, 2, 4))]]))
assert len(P) == 9
Dic3 = by_name("Dic3")
c4 = [H for H in Dic3.subgroups() if len(H) == 4]
assert len(c4) == 3 and all(any(Dic3.ord[h] == 4 for h in H) for H in c4)
two = [H for H in Dic3.subgroups() if len(H) == 2]
assert len(two) == 1
for H in c4:
    for K in c4:
        if H != K:
            assert H & K == two[0] and len(Dic3.product_set(H, K)) == 8
a4m = M16.ix[(4, 0)]
assert all(M16.t[a4m][g] == M16.t[g][a4m] for g in range(16))  # a^4 is central
for i in range(8):  # (a^i b)^2 = a^(6i)
    x = M16.ix[(i, 1)]
    assert M16.t[x][x] == M16.ix[(6 * i % 8, 0)]
    assert (M16.t[x][x] == M16.e) == (i in (0, 4))
comms = {M16.t[M16.t[g][h]][M16.inv[M16.t[h][g]]] for g in range(16) for h in range(16)}
assert comms <= {M16.e, a4m}
assert all(M16.normal(H) for H in M16.subgroups() if a4m in H)
assert {H for H in M16.subgroups() if a4m not in H} == {frozenset([M16.e]), Hb, M16.gen([M16.ix[(4, 1)]])}


def join(g, H, K):
    return g.gen(list(H | K))


def modular(g):
    subs = g.subgroups()
    return all(join(g, H, K & L) == join(g, H, K) & L for H in subs for L in subs if H <= L for K in subs)


assert modular(S3) and modular(M16) and modular(Q8)
# S3: its four proper non-trivial subgroups meet pairwise in e and join pairwise to S3
mid = [H for H in S3.subgroups() if 1 < len(H) < 6]
assert len(mid) == 4
for H in mid:
    for K in mid:
        if H != K:
            assert H & K == frozenset([S3.e]) and join(S3, H, K) == frozenset(range(6))
assert S3.product_set(twos[0], twos[1]) not in S3.subgroups()
done("x.tech.ask-for-the-converse.15")
