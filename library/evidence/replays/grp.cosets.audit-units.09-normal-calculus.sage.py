from sage.all import *
from sage.libs.gap.libgap import libgap
from itertools import product
from math import gcd


class Table:
    def __init__(self, group):
        self.group = group
        elements = tuple(group.AsList())
        self.pos = pos = {x: i for i, x in enumerate(elements)}
        self.G = G = frozenset(range(len(elements)))
        self.e = pos[group.One()]
        self.one = frozenset([self.e])
        self.mul = [[pos[x*y] for y in elements] for x in elements]
        self.order = [int(x.Order()) for x in elements]
        self.inv = [pos[x.Inverse()] for x in elements]
        # Index conjugation rows by element, independently of set iteration order.
        self.conj = [[self.mul[self.mul[g][x]][self.inv[g]] for x in range(len(G))]
                     for g in range(len(G))]
        self.sub = {frozenset(pos[x] for x in h.AsList()) for h in group.AllSubgroups()}
        assert self.one in self.sub and G in self.sub
        self.normal = {h for h in self.sub if self.normal_in(h, G)}
        self.abelian = self.commute(G, G)
        self.dedekind = self.normal == self.sub

    def times(self, H, K):
        return frozenset(self.mul[x][y] for x in H for y in K)

    def commute(self, H, K):
        return all(self.mul[x][y] == self.mul[y][x] for x in H for y in K)

    def image(self, g, H):
        return frozenset(self.conj[g][x] for x in H)

    def normal_in(self, K, N):
        return K <= N and all(self.image(g, K) == K for g in N)

    def gen(self, *xs):
        return min((H for H in self.sub if set(xs) <= H), key=len)

    def cyclic(self, H):
        return any(self.order[x] == len(H) for x in H)

    def failures(self):
        return [(K, N) for N in self.normal for K in self.sub
                if self.normal_in(K, N) and K not in self.normal]

    def sufficient(self):
        return all(self.cyclic(H) for H in self.normal if H != self.G)

    def minimal(self):
        return {N for N in self.normal if N != self.one
                and not any(self.one < M < N for M in self.normal)}


def ident(group):
    return tuple(map(int, group.IdGroup()))


def check_lists(t):
    # A product P of normals is a subgroup, hence |P| divides |G|.
    # gcd(|G|, product of factor orders) retains every relevant divisor.
    # Close these finite states under appending any normal, including repeats.
    seen = set()
    todo = [(t.one, 1)]
    while todo:
        P, d = todo.pop()
        if (P, d) in seen:
            continue
        seen.add((P, d))
        for N in t.normal:
            Q = t.times(P, N)
            new = gcd(len(t.G), d * len(N))
            assert Q in t.normal and new % len(Q) == 0
            todo.append((Q, new))


def sweep(t):
    G, mul = t.G, t.mul
    assert not t.abelian or t.dedekind
    if t.dedekind:
        assert not t.failures()
        for H, K in product(t.sub, repeat=2):
            assert t.times(H, K) == t.times(K, H)
    check_lists(t)
    for N, M in product(t.normal, repeat=2):
        NM = t.times(N, M)
        if gcd(len(N), len(M)) == 1:
            assert t.commute(N, M) and len(NM) == len(N)*len(M)
            if (len(G), len(N), len(M)) == (15, 3, 5):
                assert t.cyclic(G)
                for a, b in product(N - t.one, M - t.one):
                    assert (t.order[a], t.order[b], t.order[mul[a][b]]) == (3, 5, 15)
                    assert t.gen(mul[a][b]) == G
        if N & M == t.one and NM == G:
            pairs = list(product(N, M))
            assert len(pairs) == len({mul[a][b] for a, b in pairs}) == len(G)
            for (a, b), (c, d) in product(pairs, repeat=2):
                assert mul[mul[a][b]][mul[c][d]] == mul[mul[a][c]][mul[b][d]]
    for N in t.normal:
        inside = [K for K in t.sub if K <= N]
        for K in inside:
            if sum(1 for L in inside if len(L) == len(K)) == 1:
                assert K in t.normal
        for H in t.sub:
            HN = t.times(H, N)
            assert HN in t.sub and len(HN)//len(N) == len(H)//len(H & N)
            if gcd(len(H), len(G)//len(N)) == 1:
                assert H <= N
    for H in t.sub - {G}:
        for g in G:
            assert t.times(H, t.image(g, H)) != G
    failures = t.failures()
    assert not t.sufficient() or not failures
    minimal = t.minimal()
    for N in minimal:
        for M in t.normal:
            assert N <= M or N & M == t.one
        for M in minimal - {N}:
            assert t.commute(N, M)


C = libgap.CyclicGroup
D = libgap.DihedralGroup
S = libgap.SymmetricGroup
direct = libgap.DirectProduct
Q = libgap.QuaternionGroup(8)
small = {}
for size in range(1, 25):
    for number in range(1, int(libgap.NumberSmallGroups(size)) + 1):
        table = Table(libgap.SmallGroup(size, number))
        assert len(table.G) == size
        sweep(table)
        small[size, number] = table
assert len(small) == 74 and len([t for k, t in small.items() if k[0] == 15]) == 1
assert any(t.failures() for t in small.values())
assert {key for key, t in small.items() if key[0] < 8 and not t.abelian} == {ident(S(3))}
assert not small[ident(S(3))].dedekind

# All possible E,B with 8 |E| |B| <= 24, including trivial factors.
forms = {ident(direct(Q, E.group, B.group))
         for E in small.values() if len(E.G) <= 3 and E.abelian
         and all(o in (1, 2) for o in E.order)
         for B in small.values() if 8*len(E.G)*len(B.G) <= 24
         and B.abelian and all(o % 2 for o in B.order)}
assert forms == {key for key, t in small.items() if t.dedekind and not t.abelian}

# Exact d=0 case in the infinite cyclic group, written additively.
zero = ZZ.ideal(0)
assert zero.is_zero() and zero.gen() == ZZ.zero() and ZZ.zero().additive_order() == 1


def symmetric(n):
    t = Table(S(n))

    def perm(*cycles):
        images = list(range(1, n+1))
        for cycle in cycles:  # disjoint cycles
            for x, y in zip(cycle, cycle[1:] + cycle[:1]):
                images[x-1] = y
        # GAP acts on the right. Encode each lesson permutation by its
        # inverse so that table multiplication composes right to left.
        return t.pos[libgap.PermList(images).Inverse()]
    return t, perm


s3, p = symmetric(3)
a, b, c = [p(pair) for pair in [(1, 2), (1, 3), (2, 3)]]
u, v = p((1, 2, 3)), p((1, 3, 2))
T1, T2, T3 = [s3.gen(x) for x in (a, b, c)]
assert T1 not in s3.normal
assert {T1, T2, T3} == {H for H in s3.sub if len(H) == 2}
assert all(len(H) == 2 for H in (T1, T2, T3))
for X, Y, Z in product([T1, T2, T3], repeat=3):
    size = len(s3.times(s3.times(X, Y), Z))
    assert bool(8 % size) == (X != Y and Y != Z)
AB = s3.times(T1, T2)
assert s3.mul[a][b] == v and AB == {s3.e, a, b, v}
assert len(AB) == 4 and AB not in s3.sub
assert [s3.mul[x][c] for x in (s3.e, a, b, v)] == [c, u, v, b]
assert s3.times(AB, T3) == AB | s3.times(AB, [c]) == {s3.e, a, b, c, u, v} == s3.G
assert len(s3.G) == 6 and len(T1)*len(T2)*len(T3) == 8 and 8 % 6 != 0

s4, p = symmetric(4)
elts = tuple(s4.group.AsList())
A = frozenset(i for i, x in enumerate(elts) if int(x.SignPerm()) == 1)
double = {p((1, 2), (3, 4)), p((1, 3), (2, 4)), p((1, 4), (2, 3))}
V = s4.one | double
three = {i for i in s4.G if s4.order[i] == 3}
assert len(A) == 12 and len(double) == 3 and len(three) == 8 and A == V | three
assert all(s4.order[i] == 2 for i in double)
assert all(i not in A for i in s4.G if s4.order[i] == 4)
assert {H for H in s4.sub if H <= A and len(H) == 4} == {V}
K = s4.gen(p((1, 2), (3, 4)))
assert A in s4.normal and V in s4.normal and (K, V) in s4.failures()
assert len(K) == 2 and len([H for H in s4.sub if H <= V and len(H) == 2]) == 3


def stabilizer(point):
    return frozenset(i for i, x in enumerate(elts) if int(libgap.OnPoints(point, x)) == point)


H = stabilizer(4)
for g in s4.G:
    J = s4.image(g, H)
    if J != H:
        assert len(s4.times(H, J)) == 18
J = s4.image(p((1, 4)), H)
assert J == stabilizer(1) != H and len(H) == len(J) == 6
assert H & J == {s4.e, p((2, 3))}
assert len(s4.G)/2 < len(s4.times(H, J)) == 36//2 == 18 < len(s4.G) == 24


def quaternion(t, subgroup):
    i, j = next((i, j) for i, j in product(subgroup, repeat=2)
                if t.mul[i][j] != t.mul[j][i])
    k = t.mul[i][j]
    minus = t.mul[i][i]
    assert len(subgroup) == 8 and t.order[minus] == 2
    assert t.mul[j][i] == t.mul[minus][k] != k
    centre = frozenset([t.e, minus])
    assert subgroup == centre | {i, j, k} | {t.mul[minus][x] for x in (i, j, k)}
    assert {H for H in t.sub if H <= subgroup} == {
        t.one, centre, t.gen(i), t.gen(j), t.gen(k), subgroup}
    for q in subgroup:
        if q in centre:
            assert all(t.conj[h][q] == q for h in subgroup)
        else:
            neg = t.mul[minus][q]
            assert t.order[q] == 4 and neg == t.inv[q] == t.mul[t.mul[q][q]][q]
            assert t.gen(q) == centre | {q, neg} and t.normal_in(t.gen(q), subgroup)
            assert all(t.conj[h][q] in (q, neg) for h in subgroup)


qt = small[ident(Q)]
quaternion(qt, qt.G)
assert len(qt.normal) == 6 and not qt.abelian
for key, t in small.items():
    if t.abelian and all(o % 4 for o in t.order):
        group = direct(Q, t.group)
        w = Table(group)
        assert len(w.G) == 8*len(t.G) and w.dedekind and not w.abelian
        embedded = group.Embedding(1)
        quaternion(w, frozenset(w.pos[embedded.Image(q)] for q in Q.AsList()))
four_group_product = Table(direct(Q, C(2), C(2)))
assert len(four_group_product.G) == 32 and four_group_product.dedekind and not four_group_product.abelian
for n in range(1, 9):
    w = Table(direct(Q, C(n)))
    assert not w.abelian and w.dedekind == (n % 4 != 0)
    if n % 4:
        for d in divisors(n):
            m = d if d % 2 else d//2
            k = 3 + 4*next(i for i in range(m) if (3 + 4*i - 1) % m == 0)
            assert k % 4 == 3 and (k-1) % (2*m) == (k-1) % d == 0


def power(t, x, n):
    y = t.e
    for _ in range(n):
        y = t.mul[y][x]
    return y


def dihedral(n):
    t = small[ident(D(2*n))] if n <= 12 else Table(D(2*n))
    r, s = next((r, s) for r, s in product(t.G, repeat=2)
                if t.order[r] == n and t.order[s] == 2 and s not in t.gen(r)
                and t.conj[s][r] == t.inv[r])
    assert len(t.G) == 2*n and t.gen(r, s) == t.G
    assert bool(t.failures()) == (n % 4 == 0)
    R = t.gen(r)
    normals = {H for H in t.sub if H <= R} | {t.G}
    if n in (3, 5):
        assert normals == {t.one, R, t.G}
    if n % 2 == 0:
        r2, r4 = power(t, r, 2), power(t, r, 4)
        P, J = t.gen(r2, s), t.gen(r2, t.mul[r][s])
        assert P != J and len(P) == len(J) == n
        normals.update([P, J])
        if n % 4 == 0:
            K = t.gen(r4, s)
            assert len(K) == n//2 and len(K & R) == n//4
            assert K == t.gen(r4) | t.times(t.gen(r4), [s])
            assert (K, P) in t.failures()
            assert t.conj[r2][r4] == r4 and t.conj[s][r4] == t.inv[r4]
            assert t.conj[r2][s] == t.mul[r4][s] and t.conj[s][s] == s
            assert t.conj[r][s] == t.mul[r2][s] not in K
            assert all((4*i % n) % 4 == 0 and 4*i % n != 2 for i in range(n))
            if n == 4:
                assert K == t.gen(s)
        else:
            assert t.order[r2] == n//2 and n//2 >= 3
            for N in (P, J):
                assert {K for K in t.sub if t.normal_in(K, N)} == (
                    {K for K in t.sub if K <= t.gen(r2)} | {N})
        if n == 6:
            A, B = t.gen(power(t, r, 3)), t.gen(r2)
            assert normals == {t.one, A, B, R, P, J, t.G}
            assert t.minimal() == {A, B} and A & B == t.one and t.commute(A, B)
            assert {N for N in normals - {t.G} if not t.cyclic(N)} == {P, J}
            for N in (P, J):
                assert len(N) == 6 and not t.commute(N, N)
                assert {K for K in t.sub if t.normal_in(K, N)} == {t.one, B, N}
    assert normals == t.normal


for n in range(3, 17):
    dihedral(n)


def dicyclic():
    for key, t in small.items():
        if key[0] != 12:
            continue
        for x, y in product(t.G, repeat=2):
            if (t.order[x] == 3 and t.order[y] == 4 and t.conj[y][x] == t.inv[x]
                    and t.gen(x, y) == t.G):
                y2 = t.mul[y][y]
                assert t.commute([y2], t.G) and t.conj[y2][x] == x
                xy2 = t.mul[x][y2]
                assert t.order[xy2] == 6
                assert t.normal == {t.one, t.gen(y2), t.gen(x), t.gen(xy2), t.G}
                fours = {t.gen(t.mul[power(t, x, i)][y]) for i in range(3)}
                assert t.sub - t.normal == fours and len(fours) == 3
                for H in fours:
                    assert len(H) == 4 and {t.image(g, H) for g in t.G} == fours
                return key
    raise AssertionError("Missing dicyclic presentation")


a4 = ident(libgap.AlternatingGroup(4))
nonabelian = {ident(S(3)), ident(D(8)), ident(Q), ident(D(10)), a4, ident(D(12)), dicyclic()}
assert len(nonabelian) == 7
assert nonabelian == {k for k, t in small.items() if k[0] <= 12 and not t.abelian}
assert ident(D(6)) == ident(S(3)) and ident(D(12)) == ident(direct(S(3), C(2)))
exceptions = {ident(D(8)), a4}
abelian_misses = {ident(direct(C(2), C(4))), ident(direct(C(2), C(2), C(2))),
                  ident(direct(C(2), C(6)))}
misses = abelian_misses | {ident(D(12))}
squares = {ident(direct(C(p), C(p))) for p in (2, 3)}
for key, t in small.items():
    if key[0] > 12:
        continue
    bad = t.failures()
    assert bool(bad) == (key in exceptions)
    assert t.sufficient() == (key not in exceptions | misses)
    if bad:
        assert any(len(K) == 2 and len(N) == 4 and all(t.order[x] <= 2 for x in N)
                   for K, N in bad)
    if key in abelian_misses:
        assert any(len(N) == 4 and N < t.G and all(t.order[x] <= 2 for x in N)
                   for N in t.normal)
    if key in squares:
        assert all(len(H) in (1, 2, 3) and t.cyclic(H) for H in t.sub if H < t.G)
    if not bad:
        has_non_dedekind = any(K < N < t.G and not t.normal_in(K, N)
                               for N in t.normal for K in t.sub)
        assert has_non_dedekind == (key == ident(D(12)))

for n in range(1, 13):
    factor = C(n)
    group = direct(s3.group, factor)
    t = Table(group)
    assert bool(t.failures()) == (n % 3 == 0)
    if n % 3 == 0:
        left, right = group.Embedding(1), group.Embedding(2)
        c = t.pos[right.Image(next(x for x in factor.AsList() if int(x.Order()) == n))]
        assert t.order[c] == n
        cp = power(t, c, n//3)
        assert t.order[cp] == 3
        cycle, reverse, swap = [t.pos[left.Image(x.Inverse())] for x in
                                map(libgap.PermList, ([2, 3, 1], [3, 1, 2], [2, 1, 3]))]
        N = t.gen(cycle, c)
        z = t.mul[cycle][cp]
        assert len(N) == 3*n and t.commute(N, N)
        assert (t.gen(z), N) in t.failures()
        assert t.conj[swap][z] == t.mul[reverse][cp] not in t.gen(z)
        assert [i for i in range(3) if power(t, cycle, i) == reverse] == [2]
        assert [i for i in range(3) if power(t, cp, i) == cp] == [1]


# Report only after every shared computation has passed.
def report(atom, cases):
    print(f"{atom}: {cases}")


report("grp.cosets.dedekind-group",
       "all 74 Small Groups Library types of orders 1–24, abelian and Hamiltonian classifications by subgroup normality and direct-product IDs, all Dedekind subgroup pairs and normal chains, types below 8, S3 transposition subgroup, Q8 signed units, ij and ji and all six subgroups")
report("grp.cosets.subgroup-of-normal-cyclic.proof-unique-subgroup-of-its-order",
       "in the additive infinite cyclic group Z, the d=0 generator gives the zero ideal and has order 1")
report("x.grp.cosets.normal-calculus.06",
       "all 74 Small Groups Library types of orders 1–24, divisibility for all finite normal-factor lists by closure of product and gcd states, plus all 27 ordered triples of order-2 subgroups of S3 for divisibility")
report("x.grp.cosets.normal-calculus.06.solution",
       "S3, the three transposition subgroups, T1 T2 list, size 4 and nonclosure, (12)(13) and all four right products by (23), full six-element triple product and failure of 6 to divide 8")
report("x.grp.cosets.normal-calculus.07",
       "all 74 Small Groups Library types of orders 1–24, all ordered coprime normal pairs, every cross-element commutation and product size, cyclicity for orders 3 and 5 in order 15")
report("x.grp.cosets.normal-calculus.07.solution",
       "the sole order-15 type, all normal pairs of orders 3 and 5 and all nonidentity choices a,b, orders 3,5,15 and generation by ab")
report("x.grp.cosets.normal-calculus.08",
       "all 74 Small Groups Library types of orders 1–24, all ordered normal pairs with trivial intersection and full product, every factorization and every pair of factorizations for the product rule")
report("x.grp.cosets.normal-calculus.09",
       "all 74 Small Groups Library types of orders 1–24, all H and normal N for both indices and all coprime order-index cases for containment")
report("x.grp.cosets.normal-calculus.11",
       "all 74 Small Groups Library types of orders 1–24, all normal N and unique-order K in N, all normal chains for counterexamples to replacing uniqueness by normality, unique order-4 subgroup in A4 and V4 normal in S4")
report("x.grp.cosets.normal-calculus.11.solution",
       "A4 cycle counts and orders, odd S4 four-cycles, unique V4 and A4 and V4 normal in S4, <(12)(34)> normal in V4 but moved by S4, three order-2 subgroups in V4")
report("x.grp.cosets.normal-calculus.15",
       "all 74 Small Groups Library types of orders 1–24, every proper H and every g for the product with its conjugate, S4 stabilizer of 4 and all distinct conjugates giving size 18")
report("x.grp.cosets.normal-calculus.15.solution",
       "S4, (14) conjugates the stabilizer of 4 to that of 1, both orders 6, intersection {e,(23)}, product size 36/2 = 18 strictly between 12 and 24")
report("x.grp.cosets.normal-calculus.16",
       "all eligible abelian A among all 74 Small Groups Library types of orders 1–24, all subgroups normal and noncommutativity in every Q8 x A (product orders through 192)")
report("x.grp.cosets.normal-calculus.16.solution",
       "Q8 signed units, all conjugations, inverses and cubes of order-4 units, embedded ij and ji for all eligible A through order 24, all subgroups and noncommutativity for Q8 x C_n (1 <= n <= 8, Hamiltonian except n=4,8) and Q8 x C2 x C2, CRT residues for element orders in eligible C_n through n=8")
report("x.grp.cosets.normal-calculus.18",
       "all types through order 12 for the seven nonabelian IDs, dicyclic presentation, T classification (only D4 and A4 fail) and criterion misses among T-groups (D6, C2 x C4, C2^3, C2 x C6), all 74 Small Groups Library types of orders 1–24 for every normal chain and the cyclic proper normal subgroup criterion")
report("x.grp.cosets.normal-calculus.18.solution",
       "all types through order 12 for T failures, criterion coverage and misses, four-group witnesses, all Q8 and order-12 dicyclic subgroups, dicyclic conjugacy and central square, S3, D5 and D6 normal lists including normals inside both D6 copies of S3, D6 isomorphism and first non-Dedekind proper normal in a T-group, S3 x C_n for 1 <= n <= 12 with diagonal witnesses for 3 | n")
report("x.grp.cosets.normal-calculus.19",
       "all 74 Small Groups Library types of orders 1–24, every minimal normal against every normal for containment or trivial intersection, every cross-element pair in distinct minimal normals for commutation")
report("x.grp.cosets.normal-calculus.19.solution",
       "D6 of order 12, exact minimal normals <r^3> and <r^2>, trivial intersection and all cross-element commutations")
report("x.grp.cosets.normal-calculus.20",
       "all dihedral types of orders 6–24 (D_n, 3 <= n <= 12), every normal chain for transitivity iff 4 does not divide n")
report("x.grp.cosets.normal-calculus.20.solution",
       "D_n for 3 <= n <= 16, all normal chains and normal lists, even n subgroups P and P', all 4 | n witnesses with sizes, generator conjugations and residues including K=<s> for n=4, odd half-order cases for the two dihedral subgroups")
