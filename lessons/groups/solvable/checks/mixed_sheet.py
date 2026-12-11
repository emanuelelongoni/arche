"""Checks of the concrete claims in 10-mixed-sheet.md.

Run from the repository root or the cluster directory:
    python3 lessons/groups/solvable/checks/mixed_sheet.py

Plain Python, brute force. A finite group is given by a list of elements and a multiplication
`mul(x, y)` meaning "x after y" (the lesson's convention: permutations compose right to left),
and is then replaced by its multiplication table. Permutations are tuples p with p[i] the image
of i; points are numbered from 0 here and from 1 in the lesson. Matrices are tuples of rows.
The commutator is [a, b] = a b a^-1 b^-1, as fixed for the cluster.

All subgroups of a group are found by closing under "add one more element", starting from the
trivial subgroup. Supersolvability is tested from the definition only: the script searches for a
chain 1 = N_k < ... < N_0 = G of subgroups, each normal in G, with every N_i / N_(i+1) cyclic.
Homomorphisms are counted by trying every image of a generating set and checking that the map
it defines on the Cayley graph is well defined; nothing about abelianisations is assumed.
"""
from itertools import product


def done(unit, note=""):
    print("ok", unit + (" " + note if note else ""))


# ---------------------------------------------------------------- arithmetic

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def sylow_candidates(order, p):
    """The divisors of the p'-part of the order that are 1 modulo p."""
    m = order
    while m % p == 0:
        m //= p
    return [d for d in range(1, m + 1) if m % d == 0 and d % p == 1]


# ---------------------------------------------------------------- finite groups by table

class FG:
    def __init__(self, elems, mul, gens=None):
        self.el = list(elems)
        self.ix = {x: i for i, x in enumerate(self.el)}
        n = self.n = len(self.el)
        self.T = [[self.ix[mul(a, b)] for b in self.el] for a in self.el]
        self.e = next(i for i in range(n) if all(self.T[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.T[i][j] == self.e) for i in range(n)]
        self.G = frozenset(range(n))
        self.gens = [self.ix[g] for g in gens] if gens is not None else None
        self._subs = None

    def i(self, x):
        return self.ix[x]

    def m(self, *xs):
        r = self.e
        for x in xs:
            r = self.T[r][x]
        return r

    def comm(self, a, b):
        return self.m(a, b, self.inv[a], self.inv[b])

    def power(self, x, k):
        if k < 0:
            x, k = self.inv[x], -k
        r = self.e
        for _ in range(k):
            r = self.T[r][x]
        return r

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.T[y][x], k + 1
        return k

    def gen(self, gens):
        S, frontier, gens = {self.e}, [self.e], list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.T[g][x]
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return frozenset(S)

    def derived(self, H):
        H = list(H)
        return self.gen({self.comm(a, b) for a in H for b in H})

    def derived_series(self, H=None):
        out = [self.G if H is None else frozenset(H)]
        while len(out[-1]) > 1:
            D = self.derived(out[-1])
            if D == out[-1]:
                break
            out.append(D)
        return out

    def is_solvable(self, H=None):
        return len(self.derived_series(H)[-1]) == 1

    def conj(self, g, H):
        return frozenset(self.m(g, h, self.inv[g]) for h in H)

    def is_normal(self, H, K=None):
        K = self.G if K is None else K
        return all(self.conj(g, H) == H for g in K)

    def subgroups(self):
        if self._subs is None:
            subs = {frozenset([self.e])}
            frontier = list(subs)
            while frontier:
                new = []
                for H in frontier:
                    for g in range(self.n):
                        if g not in H:
                            K = self.gen(set(H) | {g})
                            if K not in subs:
                                subs.add(K)
                                new.append(K)
                frontier = new
            self._subs = subs
        return self._subs

    def subgroups_of_order(self, k):
        return [H for H in self.subgroups() if len(H) == k]

    def normal_subgroups(self):
        return [H for H in self.subgroups() if self.is_normal(H)]

    def maximal_subgroups(self):
        P = [H for H in self.subgroups() if len(H) < self.n]
        return [M for M in P if not any(M < K for K in P)]

    def minimal_normal(self):
        N = [H for H in self.normal_subgroups() if len(H) > 1]
        return [M for M in N if not any(K < M for K in N)]

    def centre(self):
        return self.centraliser(self.G)

    def centraliser(self, A):
        return frozenset(g for g in range(self.n) if all(self.T[g][a] == self.T[a][g] for a in A))

    def core(self, H):
        out = set(H)
        for g in range(self.n):
            out &= self.conj(g, H)
        return frozenset(out)

    def is_abelian(self, H=None):
        H = self.G if H is None else H
        return all(self.T[a][b] == self.T[b][a] for a in H for b in H)

    def is_cyclic(self, H):
        return any(self.gen([x]) == frozenset(H) for x in H)

    def cyclic_quotient(self, M, N):
        return any(self.gen(set(N) | {x}) == M for x in M)

    def is_normal_series_with_cyclic_factors(self, chain):
        """chain = [G = N_0, N_1, ..., N_k = 1], each normal in G, each factor cyclic."""
        if chain[0] != self.G or len(chain[-1]) != 1:
            return False
        for A, B in zip(chain, chain[1:]):
            if not (B <= A and self.is_normal(A) and self.is_normal(B) and self.cyclic_quotient(A, B)):
                return False
        return True

    def supersolvable(self):
        norm = self.normal_subgroups()
        seen, stack = set(), [frozenset([self.e])]
        while stack:
            N = stack.pop()
            if N == self.G:
                return True
            if N in seen:
                continue
            seen.add(N)
            stack.extend(M for M in norm if N < M and self.cyclic_quotient(M, N))
        return False

    def complements(self, N):
        k = self.n // len(N)
        return [H for H in self.subgroups_of_order(k) if len(H & N) == 1]

    def classes_of(self, fam):
        left, classes = set(fam), []
        while left:
            H = left.pop()
            cl = {self.conj(g, H) for g in range(self.n)}
            left -= cl
            classes.append(cl)
        return classes

    def element_orders(self, H=None):
        H = self.G if H is None else H
        out = {}
        for x in H:
            k = self.order(x)
            out[k] = out.get(k, 0) + 1
        return out

    def generators(self):
        if self.gens is not None:
            return self.gens
        gs, H = [], frozenset([self.e])
        for x in range(self.n):
            if x not in H:
                gs.append(x)
                H = self.gen(gs)
        return gs

    def sub(self, H):
        """The subgroup H as a group of its own (elements are indices of self)."""
        return FG(sorted(H), lambda a, b: self.T[a][b])

    def quotient(self, N):
        N = frozenset(N)
        cosets = sorted({frozenset(self.T[g][x] for x in N) for g in range(self.n)}, key=min)
        rep = {}
        for c in cosets:
            for x in c:
                rep[x] = c
        return FG(cosets, lambda A, B: rep[self.T[min(A)][min(B)]])

    def max_abelian_normal(self):
        ab = [N for N in self.normal_subgroups() if self.is_abelian(N)]
        return [A for A in ab if not any(A < B for B in ab)]


def homs(G, T):
    """Every homomorphism G -> T, as a dict on the elements of G, by brute force."""
    gs = G.generators()
    out = []
    for imgs in product(range(T.n), repeat=len(gs)):
        f = {G.e: T.e}
        frontier, ok = [G.e], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, t in zip(gs, imgs):
                    y, v = G.T[x][g], T.T[f[x]][t]
                    if y in f:
                        if f[y] != v:
                            ok = False
                            break
                    else:
                        f[y] = v
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok:
            out.append(f)
    return out


def kernel(G, T, f):
    return frozenset(x for x in range(G.n) if f[x] == T.e)


# ---------------------------------------------------------------- concrete groups

def closure(gens, mul):
    gens = list(gens)
    S, frontier = set(gens), list(gens)
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return S


def pmul(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def perm_group(gens):
    return FG(sorted(closure(gens, pmul)), pmul, gens)


def mat_mul(p):
    def mul(A, B):
        n = len(A)
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))
    return mul


def mat_group(p, gens):
    mul = mat_mul(p)
    return FG(sorted(closure(gens, mul)), mul, gens)


def det2(A, p):
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p


def cyclic(n):
    return FG(list(range(n)), lambda a, b: (a + b) % n, [1])


def direct(G, H):
    return FG([(a, b) for a in range(G.n) for b in range(H.n)],
              lambda x, y: (G.T[x[0]][y[0]], H.T[x[1]][y[1]]))


def borel(n, p):
    """Invertible upper triangular n x n matrices over F_p."""
    ups = [(i, j) for i in range(n) for j in range(i + 1, n)]
    mats = []
    for diag in product(range(1, p), repeat=n):
        for vals in product(range(p), repeat=len(ups)):
            A = [[0] * n for _ in range(n)]
            for i in range(n):
                A[i][i] = diag[i]
            for (i, j), v in zip(ups, vals):
                A[i][j] = v
            mats.append(tuple(tuple(r) for r in A))
    return FG(mats, mat_mul(p))


def unitri(B, n):
    return frozenset(k for k, A in enumerate(B.el) if all(A[i][i] == 1 for i in range(n)))


def band(B, n, m):
    """U(m): unitriangular matrices whose entries (i, j) with 0 < j - i < m vanish."""
    return frozenset(k for k, A in enumerate(B.el)
                     if all(A[i][i] == 1 for i in range(n))
                     and all(A[i][j] == 0 for i in range(n) for j in range(i + 1, n) if j - i < m))


def xij(n, i, j, z):
    A = [[1 if a == b else 0 for b in range(n)] for a in range(n)]
    A[i][j] = z
    return tuple(tuple(r) for r in A)


# the field with four elements: 0, 1, w, w + 1 coded as 0, 1, 2, 3 (bits of a + b w), w^2 = w + 1
def f4mul(a, b):
    r = 0
    for k in range(2):
        if (b >> k) & 1:
            r ^= a << k
    if r & 4:
        r ^= 0b111
    return r


def m4(A, B):
    n = len(A)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            s = 0
            for k in range(n):
                s ^= f4mul(A[i][k], B[k][j])
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


S3 = perm_group([(1, 0, 2), (1, 2, 0)])
S4 = perm_group([(1, 0, 2, 3), (1, 2, 3, 0)])
A4 = perm_group([(1, 2, 0, 3), (0, 2, 3, 1)])
S5 = perm_group([(1, 0, 2, 3, 4), (1, 2, 3, 4, 0)])
A5 = perm_group([(1, 2, 0, 3, 4), (0, 1, 3, 4, 2), (1, 0, 3, 2, 4)])
D4 = perm_group([(1, 2, 3, 0), (0, 3, 2, 1)])
D5 = perm_group([(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)])
D6 = perm_group([(1, 2, 3, 4, 5, 0), (0, 5, 4, 3, 2, 1)])
I3, U3 = ((0, 2), (1, 0)), ((1, 1), (0, 1))            # i and u of SL_2(F_3)
J3 = ((1, 1), (1, 2))                                   # j
SL = mat_group(3, [I3, J3, U3])
GL = mat_group(3, [((2, 0), (0, 1)), I3, J3, U3])
Q8 = mat_group(3, [I3, J3])
C2, C3, C4, C6 = cyclic(2), cyclic(3), cyclic(4), cyclic(6)


def dic3_mul(x, y):
    a, b = x
    c, d = y
    return ((a + (c if b % 2 == 0 else -c)) % 3, (b + d) % 4)


DIC3 = FG([(a, b) for a in range(3) for b in range(4)], dic3_mul)   # (a, b) = x^a y^b, y x y^-1 = x^-1


def normal_orders(G):
    return sorted(len(N) for N in G.normal_subgroups())


# ---------------------------------------------------------------- statements and proofs (sanity)

def check_abelian_normal_inside_normal():
    u = "grp.solvable.abelian-normal-subgroup-inside-normal"
    groups = [S4, SL, GL, DIC3, direct(C2, A4), direct(S3, S3), borel(3, 2), borel(2, 5)]
    for G in groups:
        assert G.is_solvable()
        ds = G.derived_series()
        for N in G.normal_subgroups():
            if len(N) == 1:
                continue
            # Proof A: the last non-trivial term of the derived series of N
            dN = G.derived_series(N)
            A = dN[-1] if len(dN[-1]) > 1 else dN[-2]
            assert len(dN[-1]) == 1 and len(A) > 1 and G.is_abelian(A) and G.is_normal(A) and A <= N
            # Proof B: N meets the terms of the derived series of G; take the last non-trivial meet
            meets = [N & D for D in ds]
            k = max(i for i, X in enumerate(meets) if len(X) > 1)
            A2 = meets[k]
            assert G.is_abelian(A2) and G.is_normal(A2) and len(A2) > 1
    # the comparison: in S_3 x C_3 with N = A_3 x C_3, Proof A returns N and Proof B returns A_3 x 1
    G = direct(S3, C3)
    a3 = [k for k in range(6) if S3.order(k) in (1, 3)]
    N = frozenset(G.i((s, c)) for s in a3 for c in range(3))
    assert G.is_normal(N) and G.is_abelian(N) and len(G.derived_series(N)) == 2
    assert [len(x) for x in G.derived_series()] == [18, 3, 1]
    assert G.derived(G.G) == frozenset(G.i((s, 0)) for s in a3) and N & G.derived(G.G) == G.derived(G.G)
    done(u, "(sanity: both constructions, every non-trivial normal subgroup of eight solvable groups)")


def check_triangular_solvable():
    u = "grp.solvable.triangular-matrices-solvable"
    import math
    for n, p in [(2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (4, 2)]:
        B = borel(n, p)
        dl = len(B.derived_series()) - 1
        assert B.is_solvable()
        assert dl <= 1 + math.ceil(math.log2(n)) and dl <= n
        # the logarithmic bound is attained when p > 2 (here n <= 3, where it equals the bound n of Proof B)
        if p > 2:
            assert dl == 1 + math.ceil(math.log2(n)) == n
        # Proof A: B' <= U(1), U(m)' <= U(2m)
        assert B.derived(B.G) <= band(B, n, 1)
        for m in range(1, n):
            assert B.derived(band(B, n, m)) <= band(B, n, 2 * m)
            assert B.is_normal(band(B, n, m))
    # Proof B on B_3(F_3): g -> (top left block, last diagonal entry) is a homomorphism with abelian kernel
    B, n, p = borel(3, 3), 3, 3
    B2 = borel(2, 3)
    phi = lambda A: (tuple(r[:2] for r in A[:2]), A[2][2])
    for a in range(B.n):
        for b in range(0, B.n, 7):
            X, Y = B.el[a], B.el[b]
            XY = B.el[B.T[a][b]]
            top = B2.el[B2.T[B2.i(phi(X)[0])][B2.i(phi(Y)[0])]]
            assert phi(XY) == (top, phi(X)[1] * phi(Y)[1] % p)
    K = frozenset(k for k, A in enumerate(B.el) if phi(A) == (((1, 0), (0, 1)), 1))
    assert len(K) == 9 and B.is_abelian(K) and B.is_normal(K)
    # comparison after Proof B: over F_2 the derived lengths of B_1..B_4 are 0, 1, 2, 2, against bounds 1, 2, 3, 3
    up = "grp.solvable.triangular-matrices-solvable.proof-induct-on-the-size-through-the-last-column"
    dls = [len(borel(n, 2).derived_series()) - 1 for n in (1, 2, 3, 4)]
    assert dls == [0, 1, 2, 2]
    assert [1 + math.ceil(math.log2(n)) for n in (1, 2, 3, 4)] == [1, 2, 3, 3]
    assert [1 + math.ceil(math.log2(n)) for n in (1, 2, 3)] == [1, 2, 3]
    done(u, "(sanity: six groups B_n(F_p); the maps of both proofs on B_3(F_3))")
    done(up, "(sanity: the derived lengths of B_1..B_4 over F_2 in the comparison)")


# ---------------------------------------------------------------- example and false statements

def check_eg_order_24():
    u = "grp.solvable.eg-solvable-not-supersolvable-of-order-24"
    assert S4.n == 24 and SL.n == 24
    assert [len(x) for x in S4.derived_series()] == [24, 12, 4, 1]
    assert [len(x) for x in SL.derived_series()] == [24, 8, 2, 1]
    assert normal_orders(S4) == [1, 4, 12, 24] and normal_orders(SL) == [1, 2, 8, 24]
    assert not S4.supersolvable() and not SL.supersolvable()
    # Sylow 2-subgroups: three copies of D_4 in S_4, one copy of Q_8 in SL_2(F_3)
    P_S4, P_SL = S4.subgroups_of_order(8), SL.subgroups_of_order(8)
    assert len(P_S4) == 3 and len(P_SL) == 1
    assert all(S4.element_orders(P).get(2) == 5 for P in P_S4)
    assert SL.element_orders(P_SL[0]) == {1: 1, 2: 1, 4: 6}
    assert SL.element_orders() == {1: 1, 2: 1, 4: 6, 3: 8, 6: 8}
    # trace-0 description of Q and the relations of i, j
    Q = P_SL[0]
    assert {SL.el[x] for x in Q} == {A for A in SL.el if (A[0][0] + A[1][1]) % 3 == 0} | {((1, 0), (0, 1)), ((2, 0), (0, 2))}
    i, j, uu = SL.i(I3), SL.i(J3), SL.i(U3)
    mI = SL.i(((2, 0), (0, 2)))
    assert SL.power(i, 2) == mI == SL.power(j, 2) and SL.m(j, i) == SL.m(mI, i, j)
    # u permutes <i>, <j>, <k> cyclically, so none of them is normal
    k = SL.m(i, j)
    cyc = [SL.gen([i]), SL.gen([j]), SL.gen([k])]
    imgs = [SL.conj(uu, C) for C in cyc]
    assert sorted(map(sorted, imgs)) == sorted(map(sorted, cyc)) and all(imgs[t] != cyc[t] for t in range(3))
    assert SL.order(uu) == 3
    # centres, subgroup orders, no subgroup of order 12 in SL_2(F_3)
    assert len(S4.centre()) == 1 and len(SL.centre()) == 2
    assert sorted({len(H) for H in S4.subgroups()}) == [1, 2, 3, 4, 6, 8, 12, 24]
    assert sorted({len(H) for H in SL.subgroups()}) == [1, 2, 3, 4, 6, 8, 24]
    # the counting argument: squares include the 8 elements of order 3 and -I = i^2;
    # g -> -g sends the elements of order 3 bijectively onto the 8 of order 6; 1 + 8 + 8 = 17 > 12
    order3 = [g for g in range(SL.n) if SL.order(g) == 3]
    squares = {SL.power(g, 2) for g in range(SL.n)}
    assert set(order3) <= squares and mI in squares and SL.power(i, 2) == mI
    minus = {SL.m(mI, g) for g in order3}
    assert len(minus) == 8 and minus == {g for g in range(SL.n) if SL.order(g) == 6}
    assert 1 + len(order3) + len(minus) == 17 > 12
    # every 2-subgroup of SL lies in Q
    assert all(H <= Q for H in SL.subgroups() if len(H) in (1, 2, 4, 8))
    done(u)


def check_false_without_solvability():
    u = "grp.solvable.false-abelian-normal-subgroup-without-solvability"
    assert A5.n == 60 and normal_orders(A5) == [1, 60] and not A5.is_abelian()
    assert [len(x) for x in A5.derived_series()] == [60]   # perfect
    assert [N for N in A5.normal_subgroups() if A5.is_abelian(N) and len(N) > 1] == []
    done(u)


def check_false_cyclic():
    u = "grp.solvable.false-cyclic-normal-subgroup-inside-normal"
    V = next(N for N in A4.normal_subgroups() if len(N) == 4)
    inside = [N for N in A4.normal_subgroups() if N <= V]
    assert sorted(map(len, inside)) == [1, 4] and not A4.is_cyclic(V)
    # in supersolvable groups the statement holds (sanity)
    for G in [direct(S3, S3), DIC3, D4, D6, direct(C3, S3), borel(2, 5)]:
        assert G.supersolvable()
        for N in G.normal_subgroups():
            if len(N) > 1:
                assert any(len(C) > 1 and C <= N and G.is_cyclic(C) for C in G.normal_subgroups())
    done(u, "(and the statement for six supersolvable groups)")


def check_false_unitriangular():
    u = "grp.solvable.false-upper-and-lower-unitriangular-generate-solvable"
    x, y = ((1, 1), (0, 1)), ((1, 0), (1, 1))
    L = mat_group(5, [x, y])
    sl25 = {((a, b), (c, d)) for a in range(5) for b in range(5) for c in range(5) for d in range(5)
            if (a * d - b * c) % 5 == 1}
    assert len(sl25) == 120 and set(L.el) == sl25
    assert len(L.derived(L.G)) == 120          # perfect, so not solvable
    assert len(L.gen([L.i(x)])) == 5 and len(L.gen([L.i(y)])) == 5
    assert len(L.centre()) == 2
    # over F_2, F_3: SL_2 (orders 6 and 24, solvable); over F_4: SL_2(F_4), of order 60 and perfect
    for p, order in ((2, 6), (3, 24)):
        M = mat_group(p, [((1, 1), (0, 1)), ((1, 0), (1, 1))])
        assert M.n == order and M.is_solvable()
    gens4 = [((1, z), (0, 1)) for z in range(1, 4)] + [((1, 0), (z, 1)) for z in range(1, 4)]
    M4 = FG(sorted(closure(gens4, m4)), m4)
    assert M4.n == 60 and len(M4.derived(M4.G)) == 60
    done(u)


# ---------------------------------------------------------------- exercises

def check_x01():
    u = "x.grp.solvable.mixed-sheet.01"
    assert [len(x) for x in S5.derived_series()] == [120, 60]
    stab = frozenset(k for k, s in enumerate(S5.el) if s[4] == 4)
    assert len(stab) == 24 and S5.is_solvable(stab)
    assert [len(x) for x in GL.derived_series()] == [48, 24, 8, 2, 1]
    assert all(A5.is_solvable(H) for H in A5.subgroups() if len(H) < 60)
    assert not A5.is_solvable()
    done(u)


def check_x02():
    u = "x.grp.solvable.mixed-sheet.02"
    H5 = FG([((1, a, z), (0, 1, b), (0, 0, 1)) for a in range(5) for b in range(5) for z in range(5)], mat_mul(5))
    x = H5.i(((1, 1, 0), (0, 1, 0), (0, 0, 1)))
    y = H5.i(((1, 0, 0), (0, 1, 1), (0, 0, 1)))
    c = H5.comm(x, y)
    assert H5.order(c) == 5 and H5.m(c, x) == H5.m(x, c) and H5.m(c, y) == H5.m(y, c)
    assert H5.comm(H5.power(x, 4), H5.power(y, 9)) == c
    assert H5.comm(H5.power(x, -1), H5.power(y, 2)) == H5.power(c, 3)
    assert H5.power(H5.m(x, y), 4) == H5.m(H5.power(x, 4), H5.power(y, 4), H5.power(c, 4))
    assert H5.power(H5.m(x, y), 5) == H5.e        # (xy)^5 = x^5 y^5 c^-10 = e
    # Q_8: c = [i, j] = -1 and (ij)^2 = i^2 j^2 [j, i]
    i, j = Q8.i(I3), Q8.i(J3)
    mI = Q8.i(((2, 0), (0, 2)))
    assert Q8.comm(i, j) == mI and Q8.power(Q8.m(i, j), 2) == Q8.m(Q8.power(i, 2), Q8.power(j, 2), Q8.comm(j, i))
    done(u)


def check_x03():
    u = "x.grp.solvable.mixed-sheet.03"
    for p in (3, 5, 7):
        els = [(a, b) for a in range(1, p) for b in range(p)]          # x -> a x + b
        A = FG(els, lambda f, g: (f[0] * g[0] % p, (f[0] * g[1] + f[1]) % p))
        T = frozenset(A.i((1, b)) for b in range(p))
        assert [len(x) for x in A.derived_series()] == [p * (p - 1), p, 1]
        assert A.derived(A.G) == T
        # (a, b) -> [[a, b], [0, 1]] is an injective homomorphism into B_2(F_p)
        emb = lambda f: ((f[0], f[1]), (0, 1))
        mul = mat_mul(p)
        assert all(emb(A.el[A.T[s][t]]) == mul(emb(A.el[s]), emb(A.el[t])) for s in range(A.n) for t in range(A.n))
    done(u, "(p = 3, 5, 7)")


def check_x04():
    u = "x.grp.solvable.mixed-sheet.04"
    assert sorted(map(len, SL.minimal_normal())) == [2] and SL.minimal_normal()[0] == SL.centre()
    G = direct(C3, S3)
    mins = G.minimal_normal()
    a3 = frozenset(k for k, s in enumerate(S3.el) if S3.order(k) in (1, 3))
    assert sorted(map(len, mins)) == [3, 3]
    assert set(mins) == {frozenset(G.i((c, S3.e)) for c in range(3)), frozenset(G.i((0, s)) for s in a3)}
    # the two "diagonal" subgroups of order 3 of C_3 x A_3 are not normal
    P = frozenset(G.i((c, s)) for c in range(3) for s in a3)
    others = [H for H in G.subgroups_of_order(3) if H <= P and H not in mins]
    assert len(others) == 2 and not any(G.is_normal(H) for H in others)
    assert normal_orders(G) == [1, 3, 3, 6, 9, 18]
    H = direct(C2, A4)
    mins = H.minimal_normal()
    v4 = next(N for N in A4.normal_subgroups() if len(N) == 4)
    assert set(mins) == {frozenset([H.i((0, A4.e)), H.i((1, A4.e))]), frozenset(H.i((0, v)) for v in v4)}
    assert len(H.centre()) == 2
    done(u)


def check_x05():
    u = "x.grp.solvable.mixed-sheet.05"
    assert 72 == 2 ** 3 * 3 ** 2
    assert sylow_candidates(72, 3) == [1, 4]
    assert 24 % 72 != 0 and 72 % 24 == 0
    for im in (4, 8, 12, 24):          # orders of a transitive image in S_4 dividing 72
        assert 72 % im == 0 and 72 // im < 60
    assert S4.is_solvable()
    done(u, "(arithmetic)")


def check_x06():
    u = "x.grp.solvable.mixed-sheet.06"
    x, y = S3.i((1, 2, 0)), S3.i((1, 0, 2))
    c = S3.comm(x, y)
    assert c == S3.power(x, 2)
    assert S3.m(c, x) == S3.m(x, c) and S3.m(c, y) != S3.m(y, c)
    assert S3.comm(S3.power(x, 2), y) == S3.power(c, 2)       # the true rule [x^n, y] = c^n
    # no smaller witness: groups of order at most 5 are abelian, so every commutator is e
    for n in range(1, 6):
        assert is_prime(n) or n in (1, 4)
    for G in (cyclic(4), direct(C2, C2)):
        assert G.is_abelian()
    done(u)


def check_x07():
    u = "x.grp.solvable.mixed-sheet.07"
    for G, ab, count in [(SL, 3, 3), (S4, 2, 2), (GL, 2, 2), (D6, 4, 4), (Q8, 4, 4)]:
        assert G.n // len(G.derived(G.G)) == ab
        assert len(homs(G, C6)) == count
    for G in (D6, Q8):
        Ab = G.quotient(G.derived(G.G))
        assert Ab.n == 4 and all(Ab.order(x) <= 2 for x in range(4))
    done(u)


def check_x09():
    u = "x.grp.solvable.mixed-sheet.09"
    G = direct(S3, D5)
    assert G.n == 60
    table = {1: 1, 4: 15, 3: 1, 5: 1, 12: 5, 20: 3, 15: 1, 60: 1}
    for order, number in table.items():
        hs = G.subgroups_of_order(order)
        assert len(hs) == number and len(G.classes_of(hs)) == 1
        assert (60 // order) % number == 0
    refl5 = [k for k in range(D5.n) if D5.order(k) == 2]
    trans3 = [k for k in range(S3.n) if S3.order(k) == 2]
    r5 = [k for k in range(D5.n) if D5.order(k) in (1, 5)]
    a3 = [k for k in range(S3.n) if S3.order(k) in (1, 3)]
    assert set(G.subgroups_of_order(12)) == {frozenset(G.i((s, t)) for s in range(6) for t in (D5.e, r)) for r in refl5}
    assert set(G.subgroups_of_order(20)) == {frozenset(G.i((t, d)) for t in (S3.e, r) for d in range(10)) for r in trans3}
    assert G.subgroups_of_order(15) == [frozenset(G.i((a, b)) for a in a3 for b in r5)]
    done(u)


def check_x10():
    u = "x.grp.solvable.mixed-sheet.10"
    assert 108 == 2 ** 2 * 3 ** 3
    assert sylow_candidates(108, 3) == [1, 4]
    assert 24 % 108 != 0
    import math
    g = math.gcd(108, 24)
    assert g == 12
    ims = [d for d in range(1, 25) if 24 % d == 0 and 108 % d == 0 and d % 4 == 0]
    assert ims == [4, 12] and [108 // d for d in ims] == [27, 9]
    assert sylow_candidates(108, 3) != [1, 4, 10]
    done(u, "(arithmetic)")


def check_x11():
    u = "x.grp.solvable.mixed-sheet.11"
    B = borel(3, 3)
    assert [len(x) for x in B.derived_series()] == [216, 27, 3, 1]
    assert B.derived(B.G) == unitri(B, 3) and B.derived(unitri(B, 3)) == band(B, 3, 2)
    U = unitri(B, 3)
    Usub = B.sub(U)
    assert {B.el[x] for x in Usub.el if all(B.T[x][y] == B.T[y][x] for y in U)} == {B.el[x] for x in band(B, 3, 2)}
    # [h, x_ij(z)] for h = diag(-1, 1, 1) and the commutator [x_12(z), x_23(1)] = x_13(z)
    h = B.i(((2, 0, 0), (0, 1, 0), (0, 0, 1)))
    for z in range(3):
        assert B.comm(h, B.i(xij(3, 0, 1, z))) == B.i(xij(3, 0, 1, (-2 * z) % 3))
        assert B.comm(B.i(xij(3, 0, 1, z)), B.i(xij(3, 1, 2, 1))) == B.i(xij(3, 0, 2, z))
    B2 = borel(3, 2)
    assert [len(x) for x in B2.derived_series()] == [8, 2, 1]
    assert not B2.is_abelian() and B2.element_orders().get(2) == 5      # so it is D_4, not Q_8
    done(u)


def check_x12():
    u = "x.grp.solvable.mixed-sheet.12"
    G = direct(S3, S3)
    a3 = frozenset(k for k in range(6) if S3.order(k) in (1, 3))
    chain = [G.G,
             frozenset(G.i((s, t)) for s in range(6) for t in a3),
             frozenset(G.i((s, t)) for s in a3 for t in a3),
             frozenset(G.i((s, S3.e)) for s in a3),
             frozenset([G.e])]
    assert G.is_normal_series_with_cyclic_factors(chain) and [len(c) for c in chain] == [36, 18, 9, 3, 1]
    D = DIC3
    chain = [D.G, frozenset(D.i((a, b)) for a in range(3) for b in (0, 2)), frozenset(D.i((a, 0)) for a in range(3)),
             frozenset([D.e])]
    assert D.is_normal_series_with_cyclic_factors(chain) and [len(c) for c in chain] == [12, 6, 3, 1]
    H = direct(C2, A4)
    assert not H.supersolvable() and not A4.supersolvable() and not SL.supersolvable()
    assert normal_orders(A4) == [1, 4, 12]
    Z = SL.centre()
    Q = SL.subgroups_of_order(8)[0]
    assert not SL.cyclic_quotient(Q, Z) and not SL.cyclic_quotient(SL.G, Z) and SL.is_cyclic(Z)
    assert not SL.is_cyclic(Q)
    done(u)


def check_x13():
    u = "x.grp.solvable.mixed-sheet.13"
    V = next(N for N in S4.normal_subgroups() if len(N) == 4)
    A = next(N for N in S4.normal_subgroups() if len(N) == 12)
    c = S4.complements(V)
    assert len(c) == 4 and len(S4.classes_of(c)) == 1
    assert set(c) == {frozenset(k for k, s in enumerate(S4.el) if s[pt] == pt) for pt in range(4)}
    c = S4.complements(A)
    assert len(c) == 6 and len(S4.classes_of(c)) == 1
    assert all(any(S4.el[k] != tuple(range(4)) and sum(S4.el[k][t] != t for t in range(4)) == 2 for k in H) for H in c)
    Q = SL.subgroups_of_order(8)[0]
    c = SL.complements(Q)
    assert len(c) == 4 and len(SL.classes_of(c)) == 1
    assert SL.complements(SL.centre()) == []
    G = direct(C2, C4)
    N1 = frozenset([G.i((0, 0)), G.i((1, 0))])
    N2 = frozenset([G.i((0, 0)), G.i((0, 2))])
    c = G.complements(N1)
    assert set(c) == {G.gen([G.i((0, 1))]), G.gen([G.i((1, 1))])} and len(c) == 2
    assert G.complements(N2) == []
    assert all(N2 <= H for H in G.subgroups_of_order(4))
    done(u)


def check_x14():
    u = "x.grp.solvable.mixed-sheet.14"
    assert 90 // 2 == 45 and 45 % 2 == 1
    # D_45 as pairs (k, e) = r^k s^e; left multiplication by s permutes the 90 elements
    def dmul(a, b):
        k, e = a
        l, f = b
        return ((k + (l if e == 0 else -l)) % 45, (e + f) % 2)
    D = FG([(k, e) for k in range(45) for e in range(2)], dmul)
    for G in (D, cyclic(90), direct(C3, D.sub(frozenset(D.i((3 * k % 45, e)) for k in range(15) for e in range(2))))):
        assert G.n == 90
        t = next(x for x in range(G.n) if G.order(x) == 2)
        perm = [G.T[t][g] for g in range(G.n)]
        assert all(perm[g] != g and perm[perm[g]] == g for g in range(G.n))      # 45 disjoint transpositions
        sign = lambda g: (-1) ** sum(1 for cyc in cycles([G.T[g][h] for h in range(G.n)]) for _ in range(len(cyc) - 1))
        assert sign(t) == -1
        even = frozenset(g for g in range(G.n) if sign(g) == 1)
        assert len(even) == 45 and G.gen(even) == even and G.is_normal(even) and G.is_solvable(even)
    done(u, "(an instance: D_45, C_90 and C_3 x D_15)")


def cycles(perm):
    seen, out = set(), []
    for s in range(len(perm)):
        if s not in seen:
            cyc, x = [], s
            while x not in seen:
                seen.add(x)
                cyc.append(x)
                x = perm[x]
            out.append(cyc)
    return out


def check_x16():
    u = "x.grp.solvable.mixed-sheet.16"
    M = SL.maximal_subgroups()
    assert sorted(map(len, M)) == [6, 6, 6, 6, 8]
    Q = SL.subgroups_of_order(8)[0]
    assert Q in M
    sixes = [H for H in M if len(H) == 6]
    assert all(SL.is_cyclic(H) for H in sixes) and len(SL.classes_of(sixes)) == 1
    assert SL.element_orders()[6] == 8 and SL.element_orders()[2] == 1
    for H in sixes:
        K = SL.core(H)
        assert K == SL.centre()
        Qt = SL.quotient(K)
        assert Qt.n == 12 and sorted(len(N) for N in Qt.minimal_normal()) == [4]
    assert SL.core(Q) == Q
    # every other subgroup lies in one of these
    assert all(any(H <= X for X in M) for H in SL.subgroups() if len(H) < 24)
    # why orders 8 and 6 are maximal: the proper multiples of 8 and of 6 dividing 24
    assert [d for d in range(9, 24) if 24 % d == 0 and d % 8 == 0] == []
    assert [d for d in range(7, 24) if 24 % d == 0 and d % 6 == 0] == [12]
    done(u)


def check_x17():
    u = "x.grp.solvable.mixed-sheet.17"
    assert sylow_candidates(105, 5) == [1, 21] and sylow_candidates(105, 7) == [1, 15]
    assert 21 * 4 + 15 * 6 == 174 > 105
    assert not A5.is_solvable() and A5.n == 60
    assert sylow_candidates(132, 11) == [1, 12] and sylow_candidates(132, 3) == [1, 4, 22]
    assert 12 * 10 == 120 and 120 + 4 * 2 + 4 == 132
    assert 132 // 11 < 60 and 132 // 3 < 60 and 132 // 4 < 60
    assert sylow_candidates(200, 5) == [1]
    assert 210 == 2 * 105 and 105 % 2 == 1
    done(u, "(arithmetic, and A_5)")


def check_x18():
    u = "x.grp.solvable.mixed-sheet.18"
    V = next(N for N in A4.normal_subgroups() if len(N) == 4)
    z = A4.i((1, 0, 3, 2))
    Z = A4.gen([z])
    assert Z <= V and A4.is_normal(Z, V) and not A4.is_normal(Z)
    g = A4.i((1, 2, 0, 3))
    assert A4.conj(g, Z) != Z
    Vg = A4.sub(V)
    assert Vg.supersolvable() and A4.quotient(V).n == 3 and not A4.supersolvable()
    done(u)


def check_x19():
    u = "x.grp.solvable.mixed-sheet.19"
    for G, total, by_kernel in [(S4, 10, {24: 1, 12: 3, 4: 6}), (SL, 3, {24: 1, 8: 2})]:
        hs = homs(G, S3)
        assert len(hs) == total
        tally = {}
        for f in hs:
            k = len(kernel(G, S3, f))
            tally[k] = tally.get(k, 0) + 1
        assert tally == by_kernel
    assert len(homs(S3, S3)) == 10 and sum(1 for f in homs(S3, S3) if len(set(f.values())) == 6) == 6
    done(u)


def check_x20():
    u = "x.grp.solvable.mixed-sheet.20"
    V = direct(C2, C2)
    mins = V.minimal_normal()
    assert len(mins) == 3
    swap = lambda x: (x[1], x[0])
    f = {k: V.i(swap(V.el[k])) for k in range(4)}
    assert all(f[V.T[a][b]] == V.T[f[a]][f[b]] for a in range(4) for b in range(4))
    a = frozenset([V.i((0, 0)), V.i((1, 0))])
    assert frozenset(f[x] for x in a) != a and a in mins
    done(u)


def check_x21():
    u = "x.grp.solvable.mixed-sheet.21"
    assert SL.max_abelian_normal() == [SL.centre()] and SL.centraliser(SL.centre()) == SL.G
    # where the proof of (b) fails in (a): G/A is A_4-like, not supersolvable, no non-trivial cyclic normal subgroup
    GA = SL.quotient(SL.centre())
    assert GA.n == 12 and not GA.supersolvable() and normal_orders(GA) == [1, 4, 12]
    assert not any(GA.is_cyclic(N) for N in GA.normal_subgroups() if len(N) > 1)
    assert GA.element_orders() == A4.element_orders()
    for G in [direct(S3, S3), DIC3, D4, D6, direct(C3, S3), borel(2, 5), borel(3, 2), Q8]:
        assert G.supersolvable()
        for A in G.max_abelian_normal():
            assert G.centraliser(A) == A
    done(u, "(and the statement in eight supersolvable groups)")


def check_x22():
    u = "x.grp.solvable.mixed-sheet.22"
    a3 = frozenset(k for k in range(6) if S3.order(k) in (1, 3))
    assert S3.is_abelian(a3) and S3.quotient(a3).is_abelian() and not S3.is_abelian()
    V = next(N for N in A4.normal_subgroups() if len(N) == 4)
    assert A4.sub(V).supersolvable() and A4.quotient(V).supersolvable() and not A4.supersolvable()
    Z = Q8.centre()
    assert len(Z) == 2 and Q8.quotient(Z).is_abelian() and not Q8.is_abelian()
    G = direct(S3, S3)
    for H in G.subgroups():
        assert G.sub(H).supersolvable()
    for N in G.normal_subgroups():
        assert G.quotient(N).supersolvable()
    assert direct(S3, DIC3).supersolvable()
    done(u)


def check_x23():
    u = "x.grp.solvable.mixed-sheet.23"
    for n, p in [(2, 3), (2, 5), (3, 2), (3, 3), (4, 2)]:
        B = borel(n, p)
        # the chain of the solution: positions added one at a time, highest diagonal first, then the diagonal
        positions = sorted(((i, j) for i in range(n) for j in range(i + 1, n)), key=lambda t: (-(t[1] - t[0]), t[0]))
        chain = [frozenset([B.e])]
        for k in range(1, len(positions) + 1):
            S = set(positions[:k])
            chain.append(frozenset(x for x, A in enumerate(B.el)
                                   if all(A[i][i] == 1 for i in range(n))
                                   and all(A[i][j] == 0 for i in range(n) for j in range(i + 1, n) if (i, j) not in S)))
        for k in range(1, n + 1):
            chain.append(frozenset(x for x, A in enumerate(B.el) if all(A[i][i] == 1 for i in range(k, n))))
        chain = list(dict.fromkeys(chain))
        chain.reverse()
        assert B.is_normal_series_with_cyclic_factors(chain)
    # B_2(F_4): not supersolvable; no normal subgroup of order 2; centre of order 3
    B4 = FG([((a, b), (0, d)) for a in (1, 2, 3) for b in range(4) for d in (1, 2, 3)], m4)
    assert B4.n == 36 and len(B4.centre()) == 3 and not B4.supersolvable()
    assert all(len(N) != 2 for N in B4.normal_subgroups())
    U = frozenset(x for x, A in enumerate(B4.el) if A[0][0] == 1 and A[1][1] == 1)
    assert len(U) == 4 and B4.is_abelian(U) and all(B4.order(x) <= 2 for x in U)
    # h = diag(t, 1) acts on U as multiplication by t
    for t in (1, 2, 3):
        h = B4.i(((t, 0), (0, 1)))
        for z in range(4):
            assert B4.m(h, B4.i(((1, z), (0, 1))), B4.inv[h]) == B4.i(((1, f4mul(t, z)), (0, 1)))
    # F_9 = F_3[i], i^2 = -1: no additive subgroup of order 3 is closed under multiplication by F_9^*
    els = [(a, b) for a in range(3) for b in range(3)]
    mul9 = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    lines = {frozenset([(0, 0), w, ((2 * w[0]) % 3, (2 * w[1]) % 3)]) for w in els if w != (0, 0)}
    assert len(lines) == 4
    assert not any(all(mul9(t, w) in L for t in els if t != (0, 0) for w in L) for L in lines)
    done(u, "(chains for five B_n(F_p); B_2(F_4); F_9)")


def main():
    check_abelian_normal_inside_normal()
    check_triangular_solvable()
    check_eg_order_24()
    check_false_without_solvability()
    check_false_cyclic()
    check_false_unitriangular()
    check_x01()
    check_x02()
    check_x03()
    check_x04()
    check_x05()
    check_x06()
    check_x07()
    check_x09()
    check_x10()
    check_x11()
    check_x12()
    check_x13()
    check_x14()
    check_x16()
    check_x17()
    check_x18()
    check_x19()
    check_x20()
    check_x21()
    check_x22()
    check_x23()


if __name__ == "__main__":
    main()
