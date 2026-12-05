"""Checks of the concrete claims in 03-order-8.md.

Run from anywhere: python3 lessons/groups/classification/checks/order_8.py
Plain Python; sympy is used once, to find the order of a finitely presented group
(the false statement on b^2 = a).
Every group is built as a finite set with a multiplication, associativity is checked in full,
and every invariant is computed from the multiplication alone. Permutations act on points
numbered from 1, as in the lesson, and compose right to left: (st)(x) = s(t(x)).
"""
from itertools import combinations, product
from math import gcd


# ----------------------------------------------------------------------------- groups
class Group:
    """A finite group given by a list of elements and a multiplication on them."""

    def __init__(self, name, elements, mul):
        self.name = name
        self.els = list(elements)
        self.index = {x: i for i, x in enumerate(self.els)}
        assert len(self.index) == len(self.els), name
        n = self.n = len(self.els)
        self.t = [[self.index[mul(a, b)] for b in self.els] for a in self.els]
        self._finish()

    @classmethod
    def from_table(cls, name, table):
        g = cls.__new__(cls)
        g.name, g.els = name, list(range(len(table)))
        g.index = {x: x for x in g.els}
        g.n, g.t = len(table), [list(r) for r in table]
        g._finish()
        return g

    def _finish(self):
        n, name = self.n, self.name
        ids = [i for i in range(n) if all(self.t[i][j] == j and self.t[j][i] == j for j in range(n))]
        assert len(ids) == 1, name
        self.e = ids[0]
        for i in range(n):
            assert sorted(self.t[i]) == list(range(n)), name
            assert sorted(self.t[j][i] for j in range(n)) == list(range(n)), name
        for a in range(n):
            ta = self.t[a]
            for b in range(n):
                tab = ta[b]
                for c in range(n):
                    assert self.t[tab][c] == ta[self.t[b][c]], name
        self.inv = [next(j for j in range(n) if self.t[i][j] == self.e) for i in range(n)]

    # elements are handled by index from here on
    def i(self, x):
        return self.index[x]

    def mul(self, *xs):
        out = self.e
        for x in xs:
            out = self.t[out][x]
        return out

    def power(self, a, k):
        k %= self.order(a)
        x = self.e
        for _ in range(k):
            x = self.t[x][a]
        return x

    def order(self, a):
        k, x = 1, a
        while x != self.e:
            x = self.t[x][a]
            k += 1
        return k

    def conj(self, g, x):
        return self.mul(g, x, self.inv[g])

    def order_stats(self):
        stats = {}
        for a in range(self.n):
            stats[self.order(a)] = stats.get(self.order(a), 0) + 1
        return dict(sorted(stats.items()))

    def abelian(self):
        return all(self.t[a][b] == self.t[b][a] for a in range(self.n) for b in range(self.n))

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.t[z][g] == self.t[g][z] for g in range(self.n)))

    def exponent(self):
        out = 1
        for a in range(self.n):
            d = self.order(a)
            out = out * d // gcd(out, d)
        return out

    def cyclic(self, a):
        return frozenset(self.power(a, k) for k in range(self.order(a)))

    def closure(self, gens):
        s = {self.e} | set(gens)
        frontier = list(s)
        while frontier:
            x = frontier.pop()
            for g in list(s):
                for y in (self.t[x][g], self.t[g][x]):
                    if y not in s:
                        s.add(y)
                        frontier.append(y)
        return frozenset(s)

    def subgroups(self):
        if not hasattr(self, "_subs"):
            subs = {frozenset([self.e])}
            layer = {frozenset([self.e])}
            while layer:            # grow by one generator at a time until nothing new appears
                new = set()
                for h in layer:
                    for g in range(self.n):
                        if g not in h:
                            k = self.closure(set(h) | {g})
                            if k not in subs:
                                new.add(k)
                subs |= new
                layer = new
            self._subs = subs
        return self._subs

    def normal(self, h):
        return all(self.conj(g, x) in h for g in range(self.n) for x in h)

    def classes(self):
        seen, out = set(), []
        for x in range(self.n):
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in range(self.n))
                seen |= c
                out.append(c)
        return out

    def involutions(self):
        return [x for x in range(self.n) if self.order(x) == 2]

    def generators(self):
        gens, h = [], frozenset([self.e])
        for g in sorted(range(self.n), key=lambda x: -self.order(x)):
            if g not in h:
                gens.append(g)
                h = self.closure(gens)
        return gens


def hom_from_images(G, H, gens, imgs):
    """Extend gens -> imgs along words; return the map if it is a well defined homomorphism."""
    f = {G.e: H.e}
    frontier = [G.e]
    while frontier:
        x = frontier.pop()
        for g, h in zip(gens, imgs):
            y, v = G.t[x][g], H.t[f[x]][h]
            if y in f:
                if f[y] != v:
                    return None
            else:
                f[y] = v
                frontier.append(y)
    if len(f) != G.n:
        return None
    if all(f[G.t[a][b]] == H.t[f[a]][f[b]] for a in range(G.n) for b in range(G.n)):
        return f
    return None


def find_iso(G, H):
    if G.n != H.n or G.order_stats() != H.order_stats():
        return None
    gens = G.generators()
    cands = [[y for y in range(H.n) if H.order(y) == G.order(g)] for g in gens]
    for imgs in product(*cands):
        f = hom_from_images(G, H, gens, imgs)
        if f is not None and len(set(f.values())) == H.n:
            return f
    return None


def automorphisms(G):
    gens = G.generators()
    cands = [[y for y in range(G.n) if G.order(y) == G.order(g)] for g in gens]
    out = []
    for imgs in product(*cands):
        f = hom_from_images(G, G, gens, imgs)
        if f is not None and len(set(f.values())) == G.n:
            out.append(f)
    return out


def done(unit):
    print("ok", unit)


# ----------------------------------------------------------------------------- the five models
C8 = Group("C8", range(8), lambda a, b: (a + b) % 8)
C4C2 = Group("C4xC2", product(range(4), range(2)), lambda a, b: ((a[0] + b[0]) % 4, (a[1] + b[1]) % 2))
C2_3 = Group("C2^3", product(range(2), repeat=3), lambda a, b: tuple((x + y) % 2 for x, y in zip(a, b)))


def pmul(p, q):
    """Permutations as tuples of images of 1, 2, ..., n; (pq)(x) = p(q(x))."""
    return tuple(p[q[x - 1] - 1] for x in range(1, len(p) + 1))


def cyc(n, *cycles):
    img = list(range(1, n + 1))
    for c in cycles:
        for k, x in enumerate(c):
            img[x - 1] = c[(k + 1) % len(c)]
    return tuple(img)


def perm_group(name, n, gens):
    els = {tuple(range(1, n + 1))}
    frontier = list(els)
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = pmul(g, x)
            if y not in els:
                els.add(y)
                frontier.append(y)
    return Group(name, sorted(els), pmul)


r, s = cyc(4, (1, 2, 3, 4)), cyc(4, (2, 4))
D4 = perm_group("D4", 4, [r, s])
R, S = D4.i(r), D4.i(s)


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


one, i_, j_, k_ = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
neg = lambda q: tuple(-x for x in q)
Q8 = Group("Q8", [one, i_, neg(one), neg(i_), j_, k_, neg(j_), neg(k_)], qmul)
ONE, MONE, I, J, K = Q8.i(one), Q8.i(neg(one)), Q8.i(i_), Q8.i(j_), Q8.i(k_)
MI, MJ, MK = Q8.i(neg(i_)), Q8.i(neg(j_)), Q8.i(neg(k_))
MODELS = [C8, C4C2, C2_3, D4, Q8]
NAMES = ["C8", "C4xC2", "C2^3", "D4", "Q8"]


def identify(G):
    hits = [name for name, H in zip(NAMES, MODELS) if find_iso(G, H) is not None]
    assert len(hits) == 1, (G.name, hits)
    return hits[0]


# quaternion rules stated at the top of the lesson
assert qmul(i_, i_) == qmul(j_, j_) == qmul(k_, k_) == neg(one)
assert qmul(i_, j_) == k_ and qmul(j_, k_) == i_ and qmul(k_, i_) == j_
assert qmul(j_, i_) == neg(k_) and qmul(k_, j_) == neg(i_) and qmul(i_, k_) == neg(j_)
assert D4.n == 8 and len({D4.mul(D4.power(R, a), D4.power(S, b)) for a in range(4) for b in range(2)}) == 8
# existence of D_4: s is not e, fixes corner 1, and r, r^2, r^3 do not
assert s != tuple(range(1, 5)) and s[0] == 1 and all(D4.els[D4.power(R, k)][0] != 1 for k in (1, 2, 3))

# ----------------------------------------------------------------------------- pair
assert D4.conj(S, R) == D4.power(R, 3) == D4.i(cyc(4, (1, 4, 3, 2)))
assert D4.mul(S, S) == D4.e
outside_r = [x for x in range(8) if x not in D4.cyclic(R)]
assert sorted(outside_r) == sorted(D4.mul(D4.power(R, a), S) for a in range(4))
assert all(D4.mul(x, x) == D4.e for x in outside_r)
assert D4.mul(D4.mul(R, S), D4.mul(R, S)) == D4.e
assert Q8.inv[J] == MJ and Q8.mul(J, I) == MK and Q8.mul(MK, MJ) == MI == Q8.power(I, 3) == Q8.conj(J, I)
assert Q8.mul(J, J) == MONE == Q8.mul(I, I)
assert Q8.cyclic(I) == {ONE, I, MONE, MI}
assert {x for x in range(8) if x not in Q8.cyclic(I)} == {J, MJ, K, MK}
assert all(Q8.mul(x, x) == MONE for x in (J, MJ, K, MK))
assert len(D4.involutions()) == 5 and Q8.involutions() == [MONE]
done("grp.classification.pair-d4-and-q8")

# ----------------------------------------------------------------------------- completeness by search
def tables(m):
    """Associative Latin squares on 0..7 with identity 0 in which 0..m-1 are the powers of 1 in order."""
    n = 8
    T = [[None] * n for _ in range(n)]
    for x in range(n):
        T[0][x] = x
        T[x][0] = x
    for x in range(m):
        for y in range(m):
            T[x][y] = (x + y) % m
    rowused = [set(v for v in T[x] if v is not None) for x in range(n)]
    colused = [set(T[x][y] for x in range(n) if T[x][y] is not None) for y in range(n)]
    cells = [(x, y) for x in range(1, n) for y in range(1, n) if T[x][y] is None]
    where = [[] for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if T[x][y] is not None:
                where[T[x][y]].append((x, y))
    sols = []

    def ok(i, j, v):
        for c in range(n):
            left, jc = T[v][c], T[j][c]
            if left is not None and jc is not None:
                right = T[i][jc]
                if right is not None and right != left:
                    return False
            right, ci = T[c][v], T[c][i]
            if right is not None and ci is not None:
                left = T[ci][j]
                if left is not None and left != right:
                    return False
        for (x, y) in where[i]:
            yj = T[y][j]
            if yj is not None:
                right = T[x][yj]
                if right is not None and right != v:
                    return False
        for (x, y) in where[j]:
            ix = T[i][x]
            if ix is not None:
                left = T[ix][y]
                if left is not None and left != v:
                    return False
        return True

    def rec(k):
        if k == len(cells):
            sols.append([row[:] for row in T])
            return
        x, y = cells[k]
        for v in range(n):
            if v in rowused[x] or v in colused[y]:
                continue
            T[x][y] = v
            rowused[x].add(v)
            colused[y].add(v)
            where[v].append((x, y))
            if ok(x, y, v):
                rec(k + 1)
            T[x][y] = None
            rowused[x].discard(v)
            colused[y].discard(v)
            where[v].pop()

    rec(0)
    return sols


ALL = []           # every group of order 8 found, as (largest order, group, name)
counts = {}
for m in (8, 4, 2):
    found = []
    for T in tables(m):
        G = Group.from_table(f"table m={m}", T)    # checks associativity and the Latin property again
        if max(G.order(x) for x in range(8)) == m:
            found.append(G)
    counts[m] = len(found)
    for G in found:
        ALL.append((m, G, identify(G)))
assert counts == {8: 1, 4: 24, 2: 30}
assert {name for _, _, name in ALL} == set(NAMES)
assert {(m, name) for m, _, name in ALL} == {(8, "C8"), (2, "C2^3"), (4, "C4xC2"), (4, "D4"), (4, "Q8")}
# the five models are pairwise non-isomorphic: their order statistics differ
stats = {name: H.order_stats() for name, H in zip(NAMES, MODELS)}
assert stats == {"C8": {1: 1, 2: 1, 4: 2, 8: 4}, "C4xC2": {1: 1, 2: 3, 4: 4}, "C2^3": {1: 1, 2: 7},
                 "D4": {1: 1, 2: 5, 4: 2}, "Q8": {1: 1, 2: 1, 4: 6}}
assert len({tuple(v.items()) for v in stats.values()}) == 5
assert [H.abelian() for H in MODELS] == [True, True, True, False, False]
assert D4.mul(S, R) == D4.mul(D4.power(R, 3), S) != D4.mul(R, S)

# the matrix model of Q_8: complex 2 x 2 matrices with Gaussian-integer entries
def mmul(A, B):
    return tuple(tuple(sum(A[x][k] * B[k][y] for k in range(2)) for y in range(2)) for x in range(2))


Id = ((1, 0), (0, 1))
mneg = lambda A: tuple(tuple(-v for v in row) for row in A)
Im = ((1j, 0), (0, -1j))
Jm = ((0, 1), (-1, 0))
Km = mmul(Im, Jm)
assert Km == ((0, 1j), (1j, 0))
assert mmul(Im, Im) == mmul(Jm, Jm) == mmul(Km, Km) == mneg(Id)
assert mmul(Jm, Im) == mneg(Km)
assert mmul(Jm, Km) == Im == mneg(mmul(Km, Jm))
assert mmul(Km, Im) == Jm == mneg(mmul(Im, Km))
mats = [Id, Im, Jm, Km] + [mneg(A) for A in (Id, Im, Jm, Km)]
assert len(set(mats)) == 8 and all(mmul(A, B) in mats for A in mats for B in mats)
QM = Group("matrix Q8", mats, mmul)
assert find_iso(QM, Q8) is not None
done("grp.classification.order-8")

# --- Proof A, on every group of order 8 found, for every choice of a of order 4 and b outside <a>
for m, G, name in ALL:
    if m != 4:
        continue
    for a in range(8):
        if G.order(a) != 4:
            continue
        A = G.cyclic(a)
        a2, a3 = G.power(a, 2), G.power(a, 3)
        assert G.normal(A)
        outside = [b for b in range(8) if b not in A]
        twists = set()
        for b in outside:
            # the eight elements a^i b^j are distinct
            assert len({G.mul(G.power(a, x), G.power(b, y)) for x in range(4) for y in range(2)}) == 8
            c = G.conj(b, a)
            assert c in (a, a3)
            twists.add(1 if c == a else 3)
            assert G.mul(b, b) in (G.e, a2)                       # step 2
        assert len(twists) == 1                                   # the twist does not depend on b
        t = twists.pop()
        assert (t == 1) == G.abelian() == (name == "C4xC2")
        if t == 1:
            sq = [G.mul(g, g) for g in range(8)]
            assert set(sq) == {G.e, a2}
            ker = [g for g in range(8) if sq[g] == G.e]
            assert len(ker) == 4 and len([g for g in ker if g not in A]) == 2
            for c in ker:
                if c not in A:
                    assert G.order(c) == 2 and len(G.closure(list(A) + [c])) == 8
        else:
            squares = {G.mul(b, b) for b in outside}
            assert len(squares) == 1                              # all outside elements share one square
            w = squares.pop()
            eps = 0 if w == G.e else 1
            assert (eps == 0) == (name == "D4") and (eps == 1) == (name == "Q8")
            for b in outside:
                for x, y, k, l in product(range(4), range(2), range(4), range(2)):
                    lhs = G.mul(G.power(a, x), G.power(b, y), G.power(a, k), G.power(b, l))
                    rhs = G.mul(G.power(a, (x + (-1) ** y * k + 2 * eps * y * l) % 4), G.power(b, (y + l) % 2))
                    assert lhs == rhs
# the models obey the relations used in the naming step
assert D4.power(R, 4) == D4.e and D4.conj(S, R) == D4.inv[R] and D4.mul(S, S) == D4.e
assert Q8.power(I, 4) == ONE and Q8.conj(J, I) == Q8.inv[I] and Q8.mul(J, J) == Q8.mul(I, I)
assert [Q8.mul(Q8.power(I, p), Q8.power(J, q)) for q in range(2) for p in range(4)] == [ONE, I, MONE, MI, J, K, MJ, MK]
# the branch m = 2: phi(i, j, k) = x^i y^j z^k is an isomorphism for any admissible x, y, z
for m, G, name in ALL:
    if m == 2:
        x = 1
        y = next(v for v in range(8) if v not in (G.e, x))
        z = next(v for v in range(8) if v not in (G.e, x, y, G.mul(x, y)))
        img = {G.mul(G.power(x, p), G.power(y, q), G.power(z, u)) for p, q, u in product(range(2), repeat=3)}
        assert len(img) == 8 and all(G.mul(v, v) == G.e for v in range(8)) and G.abelian()
# the order statistics rows, as the distinctness part explains them
assert all(C8.order(k) == 8 // gcd(k, 8) for k in range(8))
assert [C4C2.els[x] for x in range(8) if C4C2.order(x) == 4] == [(1, 0), (1, 1), (3, 0), (3, 1)]
done("grp.classification.order-8.proof-largest-element-order")

# --- the theorem on non-abelian groups, on every non-abelian group found
for m, G, name in ALL:
    if G.abelian():
        continue
    fours = [a for a in range(8) if G.order(a) == 4]
    assert fours
    for a in fours:
        A = G.cyclic(a)
        assert G.normal(A) and len(A) == 4
        outside = [b for b in range(8) if b not in A]
        assert all(G.conj(b, a) == G.power(a, 3) == G.inv[a] for b in outside)
        squares = {G.mul(b, b) for b in outside}
        assert len(squares) == 1
        w = squares.pop()
        assert w in (G.e, G.power(a, 2))
        if w == G.e:
            assert all(G.order(b) == 2 for b in outside) and name == "D4"
        else:
            assert all(G.order(b) == 4 for b in outside) and name == "Q8"
done("grp.classification.nonabelian-order-8")

# --- Proof B (through the centre), on every non-abelian group found
for m, G, name in ALL:
    if G.abelian():
        continue
    Z = G.centre()
    assert len(Z) == 2
    z = next(x for x in Z if x != G.e)
    assert all(G.mul(g, g) in Z for g in range(8))
    cosets = {frozenset(G.mul(g, y) for y in Z) for g in range(8)}
    assert len(cosets) == 4
    for g, h in product(range(8), repeat=2):
        comm = G.mul(g, h, G.inv[g], G.inv[h])
        assert comm in Z and ((comm == z) == (G.t[g][h] != G.t[h][g]))
    for u, v in product(range(8), repeat=2):
        if G.t[u][v] != G.t[v][u]:
            assert G.mul(u, v, u, v) == G.mul(z, u, u, v, v)
    for u, v in product(range(8), repeat=2):        # elements in distinct non-trivial cosets do not commute
        cu = next(c for c in cosets if u in c)
        cv = next(c for c in cosets if v in c)
        if cu != Z and cv != Z and cu != cv:
            assert G.t[u][v] != G.t[v][u]
    for c in cosets:
        assert len({G.mul(x, x) for x in c}) == 1
    to_z = [c for c in cosets if c != Z and G.mul(min(c), min(c)) == z]
    assert len(to_z) == {"D4": 1, "Q8": 3}[name]
    for a in range(8):
        if G.order(a) == 4:
            assert G.mul(a, a) == z and G.cyclic(a) == Z | next(c for c in cosets if a in c)
            for b in range(8):
                if b not in G.cyclic(a):
                    assert G.mul(a, b, a, b) == G.mul(b, b)
assert next(c for c in {frozenset(D4.mul(g, y) for y in D4.centre()) for g in range(8)}
            if R in c) == {R, D4.power(R, 3)}
done("grp.classification.nonabelian-order-8.proof-through-the-centre")

# --- Proof B of the main theorem: the abelian groups by partitions of 3
def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        return [[]]
    return [[k] + p for k in range(min(n, largest), 0, -1) for p in partitions(n - k, k)]


assert partitions(3) == [[3], [2, 1], [1, 1, 1]]
abelian_found = {name for _, G, name in ALL if G.abelian()}
assert abelian_found == {"C8", "C4xC2", "C2^3"}
assert D4.order_stats()[4] == 2 and Q8.order_stats()[4] == 6
done("grp.classification.order-8.proof-abelian-then-centre")

# ----------------------------------------------------------------------------- examples
# case tree: every choice of a of the largest order and b outside <a> lands on the leaf of the table
for name, G in zip(NAMES, MODELS):
    m = max(G.order(x) for x in range(8))
    for a in range(8):
        if G.order(a) != m:
            continue
        A = G.cyclic(a)
        if m == 8:
            leaf = "C8"
        elif m == 2:
            leaf = "C2^3"
            assert all(G.mul(x, x) == G.e for x in range(8))
        else:
            outside = [b for b in range(8) if b not in A]
            t = {1 if G.conj(b, a) == a else 3 for b in outside}
            assert len(t) == 1
            t = t.pop()
            squares = {G.mul(b, b) for b in outside}
            if t == 1:
                assert squares == {G.e, G.power(a, 2)}       # not common
                assert any(G.order(b) == 2 for b in outside)
                leaf = "C4xC2"
            else:
                assert len(squares) == 1
                leaf = "D4" if squares == {G.e} else "Q8"
            assert not squares & {a, G.power(a, 3)}
        assert leaf == name
assert {x for x in range(8) if D4.order(x) == 4} == {R, D4.power(R, 3)}
a = C4C2.i((1, 0))
sq = lambda v: C4C2.els[C4C2.mul(C4C2.i(v), C4C2.i(v))]
assert sq((0, 1)) == sq((2, 1)) == (0, 0) and sq((1, 1)) == sq((3, 1)) == (2, 0)
assert all((t * t) % 8 == 1 for t in (1, 3, 5, 7))
# third feature: in C_3 x C_2 an involution commuting with an element of order 3 gives an element of order 6;
# in C_4 x C_2 an involution outside <a> commuting with a of order 4 gives only elements of order 4
C3C2 = Group("C3xC2", product(range(3), range(2)), lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 2))
assert C3C2.order(C3C2.i((1, 1))) == 6
a = C4C2.i((1, 0))
for b in C4C2.involutions():
    if b not in C4C2.cyclic(a):
        assert C4C2.order(C4C2.mul(a, b)) == 4
done("grp.classification.eg-order-8-case-tree")

# invariant table
def row(G):
    subs = G.subgroups()
    fours = [h for h in subs if len(h) == 4]
    cyc4 = [h for h in fours if any(G.order(x) == 4 for x in h)]
    return {
        "abelian": G.abelian(), "exponent": G.exponent(),
        "o2": G.order_stats().get(2, 0), "o4": G.order_stats().get(4, 0), "o8": G.order_stats().get(8, 0),
        "centre": len(G.centre()), "classes": len(G.classes()),
        "class eq": sorted(len(c) for c in G.classes()),
        "subs2": len([h for h in subs if len(h) == 2]), "subs4": (len(cyc4), len(fours) - len(cyc4)),
        "subs": len(subs), "normal": len([h for h in subs if G.normal(h)]),
    }


ROWS = {name: row(G) for name, G in zip(NAMES, MODELS)}
expected = {
    "C8": dict(abelian=True, exponent=8, o2=1, o4=2, o8=4, centre=8, classes=8, subs2=1, subs4=(1, 0), subs=4, normal=4),
    "C4xC2": dict(abelian=True, exponent=4, o2=3, o4=4, o8=0, centre=8, classes=8, subs2=3, subs4=(2, 1), subs=8, normal=8),
    "C2^3": dict(abelian=True, exponent=2, o2=7, o4=0, o8=0, centre=8, classes=8, subs2=7, subs4=(0, 7), subs=16, normal=16),
    "D4": dict(abelian=False, exponent=4, o2=5, o4=2, o8=0, centre=2, classes=5, subs2=5, subs4=(1, 2), subs=10, normal=6),
    "Q8": dict(abelian=False, exponent=4, o2=1, o4=6, o8=0, centre=2, classes=5, subs2=1, subs4=(3, 0), subs=6, normal=6),
}
for name in NAMES:
    for key, v in expected[name].items():
        assert ROWS[name][key] == v, (name, key, ROWS[name][key])
    assert ROWS[name]["class eq"] == ([1] * 8 if expected[name]["abelian"] else [1, 1, 2, 2, 2])
# the V_4 subgroups named; the conjugacy classes named; the non-normal subgroups of D_4
V4s_D4 = {h for h in D4.subgroups() if len(h) == 4 and all(D4.order(x) <= 2 for x in h)}
r2 = D4.power(R, 2)
assert V4s_D4 == {frozenset({D4.e, r2, S, D4.mul(r2, S)}), frozenset({D4.e, r2, D4.mul(R, S), D4.mul(D4.power(R, 3), S)})}
assert {h for h in C4C2.subgroups() if len(h) == 4 and all(C4C2.order(x) <= 2 for x in h)} == \
    {frozenset(C4C2.i(v) for v in [(0, 0), (2, 0), (0, 1), (2, 1)])}
assert set(D4.classes()) == {frozenset({D4.e}), frozenset({r2}), frozenset({R, D4.power(R, 3)}),
                              frozenset({S, D4.mul(r2, S)}), frozenset({D4.mul(R, S), D4.mul(D4.power(R, 3), S)})}
assert set(Q8.classes()) == {frozenset({ONE}), frozenset({MONE}), frozenset({I, MI}), frozenset({J, MJ}), frozenset({K, MK})}
assert {h for h in D4.subgroups() if not D4.normal(h)} == {frozenset({D4.e, x}) for x in D4.involutions() if x != r2}
assert D4.conj(R, S) == D4.mul(r2, S)
assert 7 * 6 // 6 == 7
# first row separating each pair, reading down the table
order_of_rows = ["abelian", "exponent", "o2", "o4", "o8", "centre", "classes", "class eq", "subs2", "subs4", "subs", "normal"]
first = {}
for x, y in combinations(NAMES, 2):
    first[(x, y)] = next(k for k in order_of_rows if ROWS[x][k] != ROWS[y][k])
assert sum(1 for v in first.values() if v == "abelian") == 6
assert first[("C8", "C4xC2")] == first[("C8", "C2^3")] == first[("C4xC2", "C2^3")] == "exponent"
assert first[("D4", "Q8")] == "o2"
assert len({(ROWS[n]["abelian"], ROWS[n]["o2"]) for n in NAMES}) == 5
agree = [k for k in order_of_rows if ROWS["D4"][k] == ROWS["Q8"][k]]
assert agree == ["abelian", "exponent", "o8", "centre", "classes", "class eq", "normal"]
assert ROWS["D4"]["subs4"][0] + ROWS["D4"]["subs4"][1] == ROWS["Q8"]["subs4"][0] + ROWS["Q8"]["subs4"][1] == 3
done("grp.classification.eg-order-8-invariant-table")

# where the five turn up
U16 = Group("units mod 16", [u for u in range(16) if gcd(u, 16) == 1], lambda a, b: a * b % 16)
assert U16.els == [1, 3, 5, 7, 9, 11, 13, 15]
assert [pow(3, k, 16) for k in range(1, 5)] == [3, 9, 11, 1] and U16.order(U16.i(15)) == 2
assert 15 not in {pow(3, k, 16) for k in range(4)} and identify(U16) == "C4xC2"
box = Group("box", product((1, -1), repeat=3), lambda a, b: tuple(x * y for x, y in zip(a, b)))
assert identify(box) == "C2^3" and all(box.mul(x, x) == box.e for x in range(8))
# the box with edge lengths 1, 2, 3: the signed permutation matrices that carry it to itself are the eight sign changes
corners = set(product((1, -1), (2, -2), (3, -3)))
from itertools import permutations as perms
keep = [(p, sg) for p in perms(range(3)) for sg in product((1, -1), repeat=3)
        if {tuple(sg[k] * c[p[k]] for k in range(3)) for c in corners} == corners]
assert len(keep) == 8 and all(p == (0, 1, 2) for p, _ in keep)
octagon = perm_group("octagon", 8, [cyc(8, (1, 2, 3, 4, 5, 6, 7, 8))])
assert identify(octagon) == "C8"
assert identify(Group("roots", range(8), lambda a, b: (a + b) % 8)) == "C8"   # zeta^a zeta^b = zeta^(a+b)
# SL_2(F_3)
def m3(A, B):
    return tuple(tuple(sum(A[x][k] * B[k][y] for k in range(2)) % 3 for y in range(2)) for x in range(2))


SL = [((a, b), (c, d)) for a, b, c, d in product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]
assert len(SL) == 24
SLG = Group("SL2(F3)", SL, m3)
two = [x for x in range(24) if SLG.order(x) in (1, 2, 4, 8)]
assert len(two) == 8 and SLG.closure(two) == frozenset(two)
X, Y = ((0, 1), (2, 0)), ((1, 1), (1, 2))
XY = m3(X, Y)
assert XY == ((1, 2), (2, 2))
mI = ((2, 0), (0, 2))
assert m3(X, X) == m3(Y, Y) == mI
neg3 = lambda A: tuple(tuple((-v) % 3 for v in row_) for row_ in A)
assert {SLG.els[x] for x in two} == {((1, 0), (0, 1)), mI, X, neg3(X), Y, neg3(Y), XY, neg3(XY)}
Sub = Group("Sylow 2 of SL2(F3)", [SLG.els[x] for x in two], m3)
assert identify(Sub) == "Q8" and Sub.involutions() == [Sub.i(mI)]
xX, xY = SLG.i(X), SLG.i(Y)
assert SLG.conj(xY, xX) == SLG.inv[xX]
assert {SLG.els[x] for x in SLG.cyclic(xX)} == {((1, 0), (0, 1)), mI, X, neg3(X)} and xY not in SLG.cyclic(xX)
assert len({SLG.mul(SLG.power(xX, p_), SLG.power(xY, q_)) for p_ in range(4) for q_ in range(2)}) == 8
done("grp.classification.eg-order-8-in-nature")

# ----------------------------------------------------------------------------- false statements
subsQ8 = Q8.subgroups()
assert subsQ8 == {frozenset({ONE}), frozenset({ONE, MONE}), Q8.cyclic(I), Q8.cyclic(J), Q8.cyclic(K), frozenset(range(8))}
assert all(Q8.normal(h) for h in subsQ8) and not Q8.abelian()
assert Q8.centre() == {ONE, MONE}
S3 = perm_group("S3", 3, [cyc(3, (1, 2, 3)), cyc(3, (1, 2))])
assert not S3.normal(frozenset({S3.e, S3.i(cyc(3, (1, 2)))}))
assert not D4.normal(frozenset({D4.e, S}))
assert Q8.conj(J, I) == Q8.inv[I] != I
done("grp.classification.false-normal-subgroups-force-abelian")

assert [len(H.involutions()) for H in MODELS] == [1, 3, 7, 5, 1]
assert len(Q8.involutions()) == 1 and not Q8.abelian()
# an abelian product of c cyclic 2-groups has 2^c - 1 involutions
for c, H in ((1, C8), (2, C4C2), (3, C2_3)):
    assert len(H.involutions()) == 2 ** c - 1
done("grp.classification.false-unique-involution-cyclic")

order2 = [h for h in subsQ8 if len(h) == 2]
order4 = [h for h in subsQ8 if len(h) == 4]
assert order2 == [frozenset({ONE, MONE})] and all(MONE in h for h in order4)
assert not any(len(h & k) == 1 for h in order2 for k in order4)
assert all(Q8.power(x, 2) == MONE for x in (I, J, K))
done("grp.classification.false-order-8-split")


def rule(eps):
    """The tempting rule for the eight symbols a^i b^j with b^2 = a^eps (exponent of a mod 4)."""
    return lambda p, q: ((p[0] + (-1) ** p[1] * q[0] + eps * p[1] * q[1]) % 4, (p[1] + q[1]) % 2)


syms = list(product(range(4), range(2)))
for eps in (1, 3):
    mul = rule(eps)
    bad = [(x, y, z) for x in syms for y in syms for z in syms if mul(mul(x, y), z) != mul(x, mul(y, z))]
    assert bad
b_, a_ = (0, 1), (1, 0)
mul1 = rule(1)
assert mul1(mul1(b_, b_), b_) == (1, 1) and mul1(b_, mul1(b_, b_)) == (3, 1)      # (bb)b = ab, b(bb) = a^3 b
mul3 = rule(3)
assert mul3(mul3(b_, b_), b_) == (3, 1) and mul3(b_, mul3(b_, b_)) == (1, 1)
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
F, fa, fb = free_group("a b")
assert FpGroup(F, [fa ** 4, fb * fa * fb ** -1 * fa ** -3, fb ** 2 * fa ** -1]).order() == 4
assert FpGroup(F, [fa ** 4, fb * fa * fb ** -1 * fa ** -3, fb ** 2 * fa ** -3]).order() == 4
done("grp.classification.false-b-squared-is-a")

a = C4C2.i((1, 0))
assert C4C2.order(a) == 4 and C4C2.inv[a] == C4C2.i((3, 0)) != a
assert all(C4C2.conj(g, a) == a for g in range(8))
assert C8.order(2) == 4 and all(C8.conj(g, 2) == 2 != C8.inv[2] for g in range(8))
assert C2_3.order_stats().get(4, 0) == 0
done("grp.classification.false-every-order-4-element-inverted")

# ----------------------------------------------------------------------------- exercises
def units(n):
    return Group(f"units mod {n}", [u for u in range(1, n) if gcd(u, n) == 1], lambda a, b: a * b % n)


U15, U20, U24, U30 = units(15), units(20), units(24), units(30)
assert U15.els == [1, 2, 4, 7, 8, 11, 13, 14] and [u * u % 15 for u in U15.els] == [1, 4, 1, 4, 4, 1, 4, 1]
assert [U15.els[x] for x in U15.involutions()] == [4, 11, 14]
assert U20.els == [1, 3, 7, 9, 11, 13, 17, 19] and [u * u % 20 for u in U20.els] == [1, 9, 9, 1, 1, 9, 9, 1]
assert [U20.els[x] for x in U20.involutions()] == [9, 11, 19]
assert U24.els == [1, 5, 7, 11, 13, 17, 19, 23] and all(u * u % 24 == 1 for u in U24.els)
assert [identify(U) for U in (U15, U20, U24, U30)] == ["C4xC2", "C4xC2", "C2^3", "C4xC2"]
S4sub = perm_group("<(1234),(13)>", 4, [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 3))])
rho, sig = S4sub.i(cyc(4, (1, 2, 3, 4))), S4sub.i(cyc(4, (1, 3)))
assert S4sub.conj(sig, rho) == S4sub.i(cyc(4, (1, 4, 3, 2))) == S4sub.inv[rho]
assert sig != S4sub.e and S4sub.els[sig][1] == 2 and all(S4sub.els[S4sub.power(rho, k)][1] != 2 for k in (1, 2, 3))
assert identify(S4sub) == "D4" and S4sub.n == 8 and 24 % 8 == 0 and (24 // 8) % 2 == 1


def M(p, q, c):
    return ((1, p, q), (0, 1, c), (0, 0, 1))


def mm2(A, B):
    return tuple(tuple(sum(A[x][k] * B[k][y] for k in range(3)) % 2 for y in range(3)) for x in range(3))


UT = Group("UT3(F2)", [M(p, q, c) for p, q, c in product(range(2), repeat=3)], mm2)
for (p, q, c), (p2, q2, c2) in product(product(range(2), repeat=3), repeat=2):
    assert mm2(M(p, q, c), M(p2, q2, c2)) == M((p + p2) % 2, (q + q2 + p * c2) % 2, (c + c2) % 2)
assert all(mm2(M(p, q, c), M(p, q, c)) == M(0, p * c, 0) for p, q, c in product(range(2), repeat=3))
assert sorted(UT.els[x] for x in range(8) if UT.order(x) == 4) == sorted([M(1, 0, 1), M(1, 1, 1)])
assert len(UT.involutions()) == 5 and not UT.abelian()
assert mm2(M(1, 0, 0), M(0, 0, 1)) == M(1, 1, 1) and mm2(M(0, 0, 1), M(1, 0, 0)) == M(1, 0, 1)
assert identify(UT) == "D4"


def f9(u, v):      # p + q x with x^2 = -1, coefficients mod 3
    return ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)


F9 = Group("F9*", [(p, q) for p, q in product(range(3), repeat=2) if (p, q) != (0, 0)], f9)
assert f9((1, 1), (1, 1)) == (0, 2) and f9((0, 2), (0, 2)) == (2, 0) and F9.order(F9.i((1, 1))) == 8
assert identify(F9) == "C8"


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


assert [n for n in range(1, 1000) if phi(n) == 8] == [15, 16, 20, 24, 30]
# for every n: if phi(n) = 8, each prime power p^k exactly dividing n has phi(p^k) dividing 8, so p - 1 divides 8
# (p in {2, 3, 5}) and p^k divides 16, 3 or 5; so n divides 240, and the list above is complete
pp = [q ** k for q in range(2, 10) if all(q % d for d in range(2, q)) for k in range(1, 6) if 8 % phi(q ** k) == 0]
assert all(240 % x == 0 for x in pp)
assert [n for n in range(1, 241) if 240 % n == 0 and phi(n) == 8] == [15, 16, 20, 24, 30]
done("x.grp.classification.order-8.01")

assert ROWS["C4xC2"]["o4"] == 4 and ROWS["D4"]["o4"] == 2
assert ROWS["D4"]["o2"] == 5 and ROWS["C2^3"]["o2"] == 7
# (c): which of the five are H x K with both factors non-trivial (factors of orders 2 and 4)
C2 = Group("C2", range(2), lambda a, b: (a + b) % 2)
C4 = Group("C4", range(4), lambda a, b: (a + b) % 4)
V4 = Group("V4", product(range(2), repeat=2), lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2))
prods = set()
for H in (C4, V4):
    P = Group("prod", product(range(H.n), range(2)), lambda x, y, H=H: (H.t[x[0]][y[0]], (x[1] + y[1]) % 2))
    prods.add(identify(P))
assert prods == {"C4xC2", "C2^3"}
assert all(len(H.involutions()) >= 3 for H in (C4C2, C2_3))
assert all(any(len(h) == 4 for h in H.subgroups()) for H in MODELS)
assert all(H.normal(h) for H in MODELS for h in H.subgroups() if len(h) == 4)
assert not any(any(H.order(x) == 4 for x in h) for H in [C2_3] for h in H.subgroups())
done("x.grp.classification.order-8.02")

assert [n for n, H in zip(NAMES, MODELS) if len(H.involutions()) == 1] == ["C8", "Q8"]
assert [n for n, H in zip(NAMES, MODELS) if len(H.involutions()) >= 5] == ["C2^3", "D4"]
assert [n for n, H in zip(NAMES, MODELS) if len(H.involutions()) == 5] == ["D4"]
assert [n for n, H in zip(NAMES, MODELS) if len(H.involutions()) > 5] == ["C2^3"] and C2_3.abelian()
assert [n for n, H in zip(NAMES, MODELS) if len(H.involutions()) == 3] == ["C4xC2"]
done("x.grp.classification.order-8.03")

a, b = C4C2.i((1, 0)), C4C2.i((1, 1))
assert C4C2.mul(b, b) == C4C2.mul(a, a)
c = C4C2.mul(a, b)
assert C4C2.els[c] == (2, 1) and C4C2.order(c) == 2 and c not in C4C2.cyclic(a)
assert C4C2.order(C4C2.mul(C4C2.power(a, 3), b)) == 2
for m, G, name in ALL:          # on every abelian group of order 8 with largest order 4
    if m == 4 and G.abelian():
        for a in range(8):
            if G.order(a) == 4:
                for b in range(8):
                    if b not in G.cyclic(a) and G.mul(b, b) == G.power(a, 2):
                        c = G.mul(a, b)
                        assert G.order(c) == 2 and c not in G.cyclic(a) and len(G.closure(list(G.cyclic(a)) + [c])) == 8
done("x.grp.classification.order-8.04")

assert J not in Q8.cyclic(I) and Q8.cyclic(J) & Q8.cyclic(I) == {ONE, MONE}
assert Q8.conj(J, I) == Q8.power(I, 3) and Q8.mul(J, J) == Q8.power(I, 2)
done("x.grp.classification.order-8.05")

assert len(V4s_D4) == 2
assert not [h for h in Q8.subgroups() if len(h) == 4 and all(Q8.order(x) <= 2 for x in h)]
assert D4.conj(R, S) == D4.mul(r2, S) != S
for x, y in combinations([S, D4.mul(R, S), D4.mul(r2, S), D4.mul(D4.power(R, 3), S)], 2):
    p = D4.mul(x, y)
    assert p in D4.cyclic(R) and p != D4.e
for G in (D4, Q8):
    assert {G.mul(x, x) for x in range(8)} == G.centre()
    assert len([h for h in G.subgroups() if len(h) == 4]) == 3
# (a) generated by involutions: D_4 yes (by s and rs, with (rs)s = r), Q_8 no (they generate {1, -1})
assert D4.involutions() and D4.closure(D4.involutions()) == frozenset(range(8))
assert D4.mul(D4.mul(R, S), S) == R and D4.closure([S, D4.mul(R, S)]) == frozenset(range(8))
assert Q8.closure(Q8.involutions()) == {ONE, MONE}
assert all(Q8.mul(x, x) == MONE for x in (I, MI, J, MJ, K, MK))
# (b) G/Z(G) is V_4 in both: build the quotient on the cosets of the centre
def quotient_by_centre(G):
    Z = G.centre()
    cos = sorted({frozenset(G.mul(g, z) for z in Z) for g in range(G.n)}, key=min)
    rep = {c: min(c) for c in cos}
    return Group(G.name + "/Z", cos, lambda c, d: next(x for x in cos if G.mul(rep[c], rep[d]) in x))
for G in (D4, Q8):
    QZ = quotient_by_centre(G)
    assert QZ.n == 4 and QZ.order_stats() == {1: 1, 2: 3} and find_iso(QZ, V4) is not None
assert D4.centre() == {D4.e, r2} and Q8.centre() == {ONE, MONE}
assert all(D4.mul(x, x) == D4.e for x in D4.involutions() if x != r2)
done("x.grp.classification.order-8.06")

rho, tau, sgm = cyc(8, (1, 2, 3, 4), (5, 6, 7, 8)), cyc(8, (1, 5, 3, 7), (2, 8, 4, 6)), cyc(8, (1, 5), (2, 8), (3, 7), (4, 6))
pinv = lambda p: tuple(sorted(range(1, len(p) + 1), key=lambda x: p[x - 1]))
assert pmul(rho, rho) == pmul(tau, tau) == cyc(8, (1, 3), (2, 4), (5, 7), (6, 8))
assert tuple(tau[x - 1] for x in range(1, 9)) == (5, 8, 7, 6, 3, 2, 1, 4)
assert pmul(pmul(tau, rho), pinv(tau)) == pinv(rho) == cyc(8, (5, 8, 7, 6), (3, 2, 1, 4))
assert pmul(pmul(sgm, rho), pinv(sgm)) == pinv(rho) and pmul(sgm, sgm) == tuple(range(1, 9))
Ga = perm_group("7a", 8, [rho, tau])
Gb = perm_group("7b", 8, [rho, sgm])
al, be = cyc(8, (1, 2, 3, 4), (5, 6)), cyc(8, (5, 6), (7, 8))
Gc = perm_group("7c", 8, [al, be])
Gd = perm_group("7d", 8, [cyc(8, (1, 2), (3, 4)), cyc(8, (1, 3), (2, 4)), cyc(8, (5, 6))])
assert [G.n for G in (Ga, Gb, Gc, Gd)] == [8, 8, 8, 8]
assert [identify(G) for G in (Ga, Gb, Gc, Gd)] == ["Q8", "D4", "C4xC2", "C2^3"]
assert pmul(al, be) == pmul(be, al)
assert {Gc.els[x] for x in Gc.involutions()} == {cyc(8, (1, 3), (2, 4)), cyc(8, (5, 6), (7, 8)), cyc(8, (1, 3), (2, 4), (5, 6), (7, 8))}
assert pmul(cyc(8, (1, 2), (3, 4)), cyc(8, (1, 3), (2, 4))) == pmul(cyc(8, (1, 3), (2, 4)), cyc(8, (1, 2), (3, 4))) == cyc(8, (1, 4), (2, 3))
# (a) is Q_8 acting on itself by left multiplication, elements numbered 1, i, -1, -i, j, k, -j, -k
labels = [one, i_, neg(one), neg(i_), j_, k_, neg(j_), neg(k_)]
left = lambda q: tuple(labels.index(qmul(q, x)) + 1 for x in labels)
assert left(i_) == rho and left(j_) == tau
done("x.grp.classification.order-8.07")

N1, H1 = D4.cyclic(R), frozenset({D4.e, S})
assert D4.mul(r2, S) in D4.involutions() and D4.mul(S, D4.mul(r2, S)) == r2 == D4.mul(D4.mul(r2, S), S)
assert D4.conj(S, r2) == D4.inv[r2] == r2
N2, H2 = frozenset({D4.e, r2, S, D4.mul(r2, S)}), frozenset({D4.e, D4.mul(R, S)})
for N, H in ((N1, H1), (N2, H2)):
    assert D4.normal(N) and N in D4.subgroups() and H in D4.subgroups() and N & H == {D4.e}
    assert len({D4.mul(x, y) for x in N for y in H}) == 8
assert all(MONE in h for h in Q8.subgroups() if len(h) > 1)
done("x.grp.classification.order-8.08")

autQ, autD = automorphisms(Q8), automorphisms(D4)
assert len(autQ) == 24 and len(autD) == 8
for G, n_aut in ((Q8, 24), (D4, 8)):
    inner = {tuple(G.conj(g, x) for x in range(8)) for g in range(8)}
    assert len(inner) == 4 and n_aut - len(inner) == {24: 20, 8: 4}[n_aut]
# every pair (x, y) of order-4 elements with y outside <x> satisfies the relations of (i, j)
for x, y in product(range(8), repeat=2):
    if Q8.order(x) == 4 and Q8.order(y) == 4 and y not in Q8.cyclic(x):
        assert Q8.conj(y, x) == Q8.inv[x] and Q8.mul(x, x) == Q8.mul(y, y) == MONE
for x in (R, D4.power(R, 3)):
    for y in D4.involutions():
        if y not in D4.cyclic(R):
            assert D4.conj(y, x) == D4.inv[x]
            assert y not in D4.cyclic(x)                                 # round 2: so the eight x^p y^q are distinct
            assert len({D4.mul(D4.power(x, p), D4.power(y, q)) for p in range(4) for q in range(2)}) == 8
assert not Q8.abelian() and Q8.mul(I, J) == K and Q8.mul(J, I) == MK != K   # round 2: Q_8 is not abelian
done("x.grp.classification.order-8.09")

# line A; the stabilisers in the remark on line F; line G; no faithful action on fewer than 8 points
assert all(MONE in h for h in Q8.subgroups() if h != {ONE})
assert all(x == MONE or Q8.mul(x, x) == MONE for x in range(8) if x != ONE)
left_cosets = lambda h: {frozenset(Q8.mul(g, y) for y in h) for g in range(8)}
for h in (Q8.cyclic(I), Q8.cyclic(J)):
    for cset in left_cosets(h):
        assert frozenset(g for g in range(8) if frozenset(Q8.mul(g, y) for y in cset) == cset) == h
# round 2, the refutation of line F: Q_8 acting on Q_8 (8 points) and the two left cosets of <i> (2 points), ten in all
pts = [("el", x) for x in range(8)] + [("coset", c) for c in sorted(left_cosets(Q8.cyclic(I)), key=min)]
assert len(pts) == 10
act = lambda g, pt: ("el", Q8.mul(g, pt[1])) if pt[0] == "el" else ("coset", frozenset(Q8.mul(g, y) for y in pt[1]))
assert all(act(g, pt) in pts for g in range(8) for pt in pts)
stab = lambda pt: frozenset(g for g in range(8) if act(g, pt) == pt)
assert all(stab(pt) == {ONE} for pt in pts[:8])                       # only 1 fixes a point of the first orbit
assert [g for g in range(8) if all(act(g, pt) == pt for pt in pts)] == [ONE]   # the action is faithful
assert all(stab(pt) == Q8.cyclic(I) for pt in pts[8:])               # yet stabilisers <i> on the second orbit
assert all(Q8.mul(MONE, x) != x for x in range(8))
# a faithful action is a union of transitive ones on cosets of subgroups whose cores meet in {1};
# every core is the subgroup itself (all are normal), and every non-trivial one contains -1
nontrivial = [h for h in Q8.subgroups() if h != {ONE}]
for k in range(1, 4):
    for hs in product(nontrivial, repeat=k):
        assert MONE in frozenset.intersection(*hs)
assert identify(D4) == "D4" and len(D4.els[0]) == 4      # D_4 acts faithfully on 4 points
done("x.grp.classification.order-8.10")


def homs_to_c2(G):
    return [f for f in product(range(2), repeat=8)
            if all(f[G.t[x][y]] == (f[x] + f[y]) % 2 for x in range(8) for y in range(8))]


for name, G in zip(NAMES, MODELS):
    subs = G.subgroups()
    n2 = len([h for h in subs if len(h) == 2])
    n4 = len([h for h in subs if len(h) == 4])
    c4 = len([h for h in subs if len(h) == 4 and any(G.order(x) == 4 for x in h)])
    assert (n2, n4, c4) == {"C8": (1, 1, 1), "C4xC2": (3, 3, 2), "C2^3": (7, 7, 0), "D4": (5, 3, 1), "Q8": (1, 3, 3)}[name]
    hs = homs_to_c2(G)
    d = {"C8": 1, "C4xC2": 2, "C2^3": 3, "D4": 2, "Q8": 2}[name]
    assert len(hs) == 2 ** d and n4 == 2 ** d - 1
    assert {frozenset(x for x in range(8) if f[x] == 0) for f in hs if any(f)} == {h for h in subs if len(h) == 4}
    assert n2 % 2 == 1 and n4 % 2 == 1


# (a): subgroups of order 2 of S_3 and S_4, one for each involution
S4 = perm_group("S4", 4, [cyc(4, (1, 2, 3, 4)), cyc(4, (1, 2))])
assert S3.n == 6 and S4.n == 24
assert len(S3.involutions()) == len([h for h in S3.subgroups() if len(h) == 2]) == 3
assert len(S4.involutions()) == len([h for h in S4.subgroups() if len(h) == 2]) == 9
transp = [x for x in S4.involutions() if sum(1 for k in range(4) if S4.els[x][k] != k + 1) == 2]
assert len(transp) == 6
# the remark for p = 3: a group of order 27 with |Hom(G, C_3)| = 3^d has (3^d - 1)/2 subgroups of index 3
def M3(p_, q_, c_):
    return ((1, p_, q_), (0, 1, c_), (0, 0, 1))


def mm3(A, B):
    return tuple(tuple(sum(A[x][k] * B[k][y] for k in range(3)) % 3 for y in range(3)) for x in range(3))


C3 = Group("C3", range(3), lambda x, y: (x + y) % 3)
HEIS = Group("UT3(F3)", [M3(*v) for v in product(range(3), repeat=3)], mm3)
C9C3 = Group("C9xC3", product(range(9), range(3)), lambda x, y: ((x[0] + y[0]) % 9, (x[1] + y[1]) % 3))
for G in (HEIS, C9C3):
    gens = G.generators()
    homs = [f for imgs in product(range(3), repeat=len(gens))
            if (f := hom_from_images(G, C3, gens, imgs)) is not None]
    index3 = [h for h in G.subgroups() if len(h) == 9]
    assert len(homs) == 9 and len(index3) == (9 - 1) // 2
done("x.grp.classification.order-8.11")

Q8C2 = Group("Q8xC2", product(range(8), range(2)), lambda x, y: (Q8.t[x[0]][y[0]], (x[1] + y[1]) % 2))
assert Q8C2.n == 16 and not Q8C2.abelian()
subs16 = Q8C2.subgroups()
assert all(Q8C2.normal(h) for h in subs16)
for g, h in product(range(16), repeat=2):
    assert Q8C2.conj(g, h) in (h, Q8C2.inv[h])
Q8C4 = Group("Q8xC4", product(range(8), range(4)), lambda x, y: (Q8.t[x[0]][y[0]], (x[1] + y[1]) % 4))
assert Q8C4.n == 32 and not Q8C4.abelian()
hgen = Q8C4.i((I, 1))
cyc_h = Q8C4.cyclic(hgen)
assert Q8C4.order(hgen) == 4 and Q8C4.els[Q8C4.conj(Q8C4.i((J, 0)), hgen)] == (MI, 1) and (MI, 1) == (Q8.power(I, 3), 1)
assert Q8C4.conj(Q8C4.i((J, 0)), hgen) not in cyc_h and not Q8C4.normal(cyc_h)
assert not [k for k in range(4) if k % 4 == 3 and k % 4 == 1]
done("x.grp.classification.order-8.12")

for name, G in zip(NAMES, MODELS):
    assert len(G.centre()) == (8 if G.abelian() else 2)
assert sorted(len(G.centre()) for G in MODELS) == [2, 2, 8, 8, 8]
# among the groups with largest order 4, t = 1 exactly when the centre has order 8
for m, G, name in ALL:
    if m == 4:
        a = next(x for x in range(8) if G.order(x) == 4)
        b = next(x for x in range(8) if x not in G.cyclic(a))
        assert (G.conj(b, a) == a) == (len(G.centre()) == 8)
# the remark on odd p: UT3(F3) has order 27, exponent 3, centre of order 3 and G/Z of exponent 3
assert HEIS.n == 27 and HEIS.exponent() == 3 and not HEIS.abelian() and len(HEIS.centre()) == 3
def mm5(A, B):
    return tuple(tuple(sum(A[x][k] * B[k][y] for k in range(3)) % 5 for y in range(3)) for x in range(3))


HEIS5 = Group("UT3(F5)", [M3(*v) for v in product(range(5), repeat=3)], mm5)
assert HEIS5.n == 125 and HEIS5.exponent() == 5 and not HEIS5.abelian()
# at p = 2: every non-abelian group of order 8 has an element of order 4
assert all(any(G.order(x) == 4 for x in range(8)) for _, G, _ in ALL if not G.abelian())
done("x.grp.classification.order-8.13")
