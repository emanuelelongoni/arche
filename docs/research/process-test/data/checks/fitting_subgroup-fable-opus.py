"""Checks of the concrete claims in 11-fitting-subgroup.md.

Run from the cluster directory: python3 checks/fitting_subgroup.py
Needs sympy (pip install sympy), which supplies the elements of the permutation groups.

Every group is turned into a multiplication table on 0..n-1 with identity 0; a subgroup is a
frozenset of indices. Points are numbered from 0 here and from 1 in the lesson. The Fitting
subgroup is found by brute force, as the largest nilpotent normal subgroup, and never through a
theorem of the lesson. Where a theorem of the lesson is tested on the stock of groups, that is a
test of instances and not a proof; such tests are grouped at the end and named as tests.
"""
from itertools import product

from sympy.combinatorics import Permutation, PermutationGroup


def done(unit):
    print("ok", unit)


# --- a small engine for finite groups given by a multiplication table --------------
class Grp:
    def __init__(self, elems, mul, identity):
        elems = [identity] + [x for x in elems if x != identity]
        self.elems = elems
        index = {x: i for i, x in enumerate(elems)}
        assert len(index) == len(elems)
        self.n = n = len(elems)
        self.T = [[index[mul(a, b)] for b in elems] for a in elems]
        self.inv = [row.index(0) for row in self.T]
        self.all = frozenset(range(n))
        self.one = frozenset([0])
        self.index = index
        self._normals = None
        self._subs = None

    # the lesson's conjugate g x g^-1 and its commutator [x, y] = x^-1 y^-1 x y
    def conj(self, g, x):
        return self.T[self.T[g][x]][self.inv[g]]

    def comm(self, x, y):
        T, inv = self.T, self.inv
        return T[T[inv[x]][inv[y]]][T[x][y]]

    def gen(self, gens):
        T = self.T
        gens = [g for g in set(gens) if g != 0]
        seen = {0}
        frontier = [0]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = T[x][g]
                    if y not in seen:
                        seen.add(y)
                        new.append(y)
            frontier = new
        return frozenset(seen)

    def order(self, x):
        k, y = 1, x
        while y != 0:
            y = self.T[y][x]
            k += 1
        return k

    def is_normal(self, H, K=None):
        """Is H normalised by every element of K (default: the whole group)?"""
        K = self.all if K is None else K
        return all(self.conj(g, h) in H for g in K for h in H)

    def normal_closure(self, S, K=None):
        K = self.all if K is None else K
        return self.gen({self.conj(g, x) for g in K for x in S})

    def normal_subgroups(self):
        if self._normals is None:
            found = {self.one, self.all}
            found |= {self.normal_closure([x]) for x in range(self.n)}
            grew = True
            while grew:
                grew = False
                for A in list(found):
                    for B in list(found):
                        C = self.gen(A | B)
                        if C not in found:
                            found.add(C)
                            grew = True
            self._normals = sorted(found, key=len)
        return self._normals

    def subgroups(self):
        """All subgroups, by adjoining one element at a time. Use only for small groups."""
        if self._subs is None:
            found = {self.one}
            frontier = [self.one]
            while frontier:
                new = []
                for H in frontier:
                    for x in range(self.n):
                        if x not in H:
                            K = self.gen(H | {x})
                            if K not in found:
                                found.add(K)
                                new.append(K)
                frontier = new
            self._subs = sorted(found, key=len)
        return self._subs

    def maximal_subgroups(self):
        subs = [H for H in self.subgroups() if H != self.all]
        return [M for M in subs if not any(M < H for H in subs)]

    def frattini(self):
        out = self.all
        for M in self.maximal_subgroups():
            out &= M
        return out

    def commutator_subgroup(self, A, B):
        return self.gen({self.comm(a, b) for a in A for b in B})

    def lower_series(self, H):
        """gamma_1(H), gamma_2(H), ... until the series stops shrinking."""
        series = [H]
        while True:
            nxt = self.commutator_subgroup(series[-1], H)
            if nxt == series[-1]:
                return series
            series.append(nxt)

    def is_nilpotent(self, H):
        return self.lower_series(H)[-1] == self.one

    def nil_class(self, H):
        series = self.lower_series(H)
        assert series[-1] == self.one
        return len(series) - 1

    def is_abelian(self, H):
        return all(self.T[a][b] == self.T[b][a] for a in H for b in H)

    def centre(self, H=None):
        H = self.all if H is None else H
        return frozenset(z for z in H if all(self.T[z][h] == self.T[h][z] for h in H))

    def centraliser(self, S):
        return frozenset(g for g in self.all if all(self.T[g][s] == self.T[s][g] for s in S))

    def normals_of(self, H=None):
        """The normal subgroups of the subgroup H (default G), smallest first."""
        if H is None or H == self.all:
            return self.normal_subgroups()
        cands = {self.one, H} | {self.normal_closure([x], H) for x in H}
        grew = True
        while grew:
            grew = False
            for A in list(cands):
                for B in list(cands):
                    C = self.gen(A | B)
                    if C not in cands:
                        cands.add(C)
                        grew = True
        return sorted(cands, key=len)

    def fitting(self, H=None):
        """The largest nilpotent normal subgroup of H (default G), by brute force."""
        nil = [N for N in self.normals_of(H) if self.is_nilpotent(N)]
        top = max(nil, key=len)
        assert all(N <= top for N in nil), "no largest nilpotent normal subgroup"
        return top

    def sylow_one(self, p):
        P = self.one
        grew = True
        while grew:
            grew = False
            for x in range(self.n):
                if x in P or not is_power_of(self.order(x), p):
                    continue
                Q = self.gen(P | {x})
                if is_power_of(len(Q), p):
                    P, grew = Q, True
                    break
        assert len(P) == p_part(self.n, p)
        return P

    def sylows(self, p):
        P = self.sylow_one(p)
        return {frozenset(self.conj(g, x) for x in P) for g in range(self.n)}

    def p_core(self, p, H=None):
        """The largest normal p-subgroup of H (default G), by brute force over the normal subgroups."""
        cands = [N for N in self.normals_of(H) if is_power_of(len(N), p)]
        top = max(cands, key=len)
        assert all(N <= top for N in cands)
        return top

    def is_subnormal(self, H):
        K = self.all
        while True:
            L = self.normal_closure(H, K)
            if L == H:
                return True
            if L == K:
                return False
            K = L

    def quotient(self, N):
        """G/N as a Grp, together with the map from subsets of G to subsets of G/N."""
        assert self.is_normal(N)
        coset_of = {}
        reps = []
        for x in range(self.n):
            if x not in coset_of:
                for y in N:
                    coset_of[self.T[x][y]] = len(reps)
                reps.append(x)
        Q = Grp(list(range(len(reps))), lambda a, b: coset_of[self.T[reps[a]][reps[b]]], 0)
        image = lambda S: frozenset(Q.index[coset_of[x]] for x in S)
        preimage = lambda S: frozenset(x for x in range(self.n) if Q.index[coset_of[x]] in S)
        return Q, image, preimage

    def involutions(self):
        return [x for x in range(self.n) if self.order(x) == 2]

    def order_counts(self, H=None):
        H = self.all if H is None else H
        counts = {}
        for x in H:
            k = self.order(x)
            counts[k] = counts.get(k, 0) + 1
        return counts


def is_power_of(n, p):
    while n % p == 0:
        n //= p
    return n == 1


def p_part(n, p):
    q = 1
    while n % p == 0:
        n //= p
        q *= p
    return q


def primes_of(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]


def perm_group(gens, degree):
    """A Grp from permutations written as lists of 0-based cycles."""
    G = PermutationGroup([Permutation(c, size=degree) for c in gens])
    elems = [tuple(g.array_form) for g in G.generate()]
    # the lesson's product: (a b)(i) = a(b(i))
    return Grp(elems, lambda a, b: tuple(a[b[i]] for i in range(degree)), tuple(range(degree)))


def idx(G, cycles, degree):
    return G.index[tuple(Permutation(cycles, size=degree).array_form)]


def matrix_group(gens, p):
    """The group generated by 2 x 2 matrices over F_p, each a tuple (a, b, c, d) for [[a, b], [c, d]]."""
    mul = lambda x, y: ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
                        (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)
    one = (1, 0, 0, 1)
    seen = {one}
    frontier = [one]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return Grp(sorted(seen), mul, one)


def metacyclic(n, m, u):
    """<a, b : a^n = b^m = e, b a b^-1 = a^u>, elements a^i b^j as (i, j). Needs u^m = 1 mod n."""
    assert pow(u, m, n) == 1 % n
    mul = lambda x, y: ((x[0] + pow(u, x[1], n) * y[0]) % n, (x[1] + y[1]) % m)
    return Grp(list(product(range(n), range(m))), mul, (0, 0))


def dicyclic(n):
    """<a, b : a^2n = e, b^2 = a^n, b^-1 a b = a^-1>, of order 4n, elements a^i b^e as (i, e)."""
    def mul(x, y):
        i = x[0] + (y[0] if x[1] == 0 else -y[0])
        e = x[1] + y[1]
        if e == 2:
            i, e = i + n, 0
        return (i % (2 * n), e)
    return Grp(list(product(range(2 * n), range(2))), mul, (0, 0))


def direct(G, H):
    mul = lambda x, y: (G.T[x[0]][y[0]], H.T[x[1]][y[1]])
    return Grp(list(product(range(G.n), range(H.n))), mul, (0, 0))


def cyclic(n):
    return Grp(list(range(n)), lambda a, b: (a + b) % n, 0)


def dihedral(n):
    """D_n of order 2n: r = (1, 0) of order n and s = (0, 1) with s r s^-1 = r^-1."""
    return metacyclic(n, 2, n - 1) if n > 2 else direct(cyclic(n), cyclic(2))


def check_axioms(G):
    T, n = G.T, G.n
    assert all(T[0][x] == x == T[x][0] for x in range(n))
    assert all(T[T[a][b]][c] == T[a][T[b][c]] for a in range(n) for b in range(n) for c in range(n))


def shape(G, H):
    """Order and element orders of H: enough to name the small groups met here."""
    return len(H), tuple(sorted(G.order_counts(H).items()))


CYCLIC = lambda n: (n, tuple(sorted({d: sum(1 for k in range(n) if n // gcd(n, k) == d)
                                     for d in range(1, n + 1) if n % d == 0}.items())))


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# --- the stock of groups ------------------------------------------------------------
S3 = perm_group([[[0, 1, 2]], [[0, 1]]], 3)
S4 = perm_group([[[0, 1, 2, 3]], [[0, 1]]], 4)
A4 = perm_group([[[0, 1, 2]], [[0, 1], [2, 3]]], 4)
A5 = perm_group([[[0, 1, 2, 3, 4]], [[0, 1, 2]]], 5)
S5 = perm_group([[[0, 1, 2, 3, 4]], [[0, 1]]], 5)
F20 = perm_group([[[0, 1, 2, 3, 4]], [[1, 2, 4, 3]]], 5)          # x -> x + 1 and x -> 2x on F_5
S3xS3 = perm_group([[[0, 1, 2]], [[0, 1]], [[3, 4, 5]], [[3, 4]]], 6)
S3wrC2 = perm_group([[[0, 1, 2]], [[0, 1]], [[0, 3], [1, 4], [2, 5]]], 6)
SL23 = matrix_group([(1, 1, 0, 1), (1, 0, 1, 1)], 3)
GL23 = matrix_group([(1, 1, 0, 1), (1, 0, 1, 1), (1, 0, 0, 2)], 3)
SL25 = matrix_group([(1, 1, 0, 1), (1, 0, 1, 1)], 5)
D = {n: dihedral(n) for n in (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 32)}
Q8 = dicyclic(2)
Dic3 = dicyclic(3)
Dic6 = dicyclic(6)
C4xS3 = direct(cyclic(4), S3)
C3sdC8 = metacyclic(3, 8, 2)
for name, G, n in [("S3", S3, 6), ("S4", S4, 24), ("A4", A4, 12), ("A5", A5, 60), ("S5", S5, 120),
                   ("F20", F20, 20), ("S3xS3", S3xS3, 36), ("S3wrC2", S3wrC2, 72), ("SL23", SL23, 24),
                   ("GL23", GL23, 48), ("SL25", SL25, 120), ("Q8", Q8, 8), ("Dic3", Dic3, 12),
                   ("Dic6", Dic6, 24), ("C4xS3", C4xS3, 24), ("C3sdC8", C3sdC8, 24)]:
    assert G.n == n, name
for G in [Q8, Dic3, Dic6, C3sdC8] + [D[n] for n in (3, 4, 6, 8, 9, 12)]:
    check_axioms(G)
for n, G in D.items():
    assert G.n == 2 * n

# --- grp.nilpotent.pair-s4-and-d6 ---------------------------------------------------
V4 = S4.gen([idx(S4, [[0, 1], [2, 3]], 4), idx(S4, [[0, 2], [1, 3]], 4)])
A4inS4 = S4.gen([idx(S4, [[0, 1, 2]], 4), idx(S4, [[0, 1], [2, 3]], 4)])
assert S4.normal_subgroups() == [S4.one, V4, A4inS4, S4.all]
assert [S4.is_nilpotent(N) for N in S4.normal_subgroups()] == [True, True, False, False]
assert S4.centre(A4inS4) == S4.one and S4.centre() == S4.one
# a Sylow 2-subgroup of S_4 is nilpotent, has order 8 and is not inside V_4
P2 = S4.sylow_one(2)
assert len(P2) == 8 and S4.is_nilpotent(P2) and not P2 <= V4 and not S4.is_normal(P2)
D6 = D[6]
r, s = D6.index[(1, 0)], D6.index[(0, 1)]
r2, r3 = D6.T[r][r], D6.T[D6.T[r][r]][r]
R, R2, R3 = D6.gen([r]), D6.gen([r2]), D6.gen([r3])
T1, T2 = D6.gen([r2, s]), D6.gen([r2, D6.T[r][s]])
assert set(D6.normal_subgroups()) == {D6.one, R3, R2, R, T1, T2, D6.all}
assert [len(N) for N in (R3, R2, R, T1, T2)] == [2, 3, 6, 6, 6]
assert {N for N in D6.normal_subgroups() if D6.is_nilpotent(N)} == {D6.one, R3, R2, R}
assert D6.gen(R2 | R3) == R and not D6.is_nilpotent(T1) and not D6.is_nilpotent(T2)
assert shape(D6, T1) == shape(S3, S3.all) == shape(D6, T2)
assert D6.conj(s, r2) == D6.inv[r2] and D6.conj(D6.T[r][s], r2) == D6.inv[r2]
assert S4.gen(frozenset().union(*S4.sylows(2))) == S4.all and len(S4.sylows(2)) == 3
done("grp.nilpotent.pair-s4-and-d6")

# --- grp.nilpotent.eg-fitting-subgroups-of-ten-groups -------------------------------
assert S3.fitting() == S3.gen([idx(S3, [[0, 1, 2]], 3)]) and len(S3.fitting()) == 3
for n, G in D.items():
    F = G.fitting()
    if is_power_of(n, 2):
        assert F == G.all, n
    else:
        assert F == G.gen([G.index[(1, 0)]]) and len(F) == n, n
assert len(A4.fitting()) == 4 and A4.is_abelian(A4.fitting()) and A4.order_counts(A4.fitting()) == {1: 1, 2: 3}
assert S4.fitting() == V4
FSL = SL23.fitting()
assert shape(SL23, FSL) == shape(Q8, Q8.all) == (8, ((1, 1), (2, 1), (4, 6)))
FGL = GL23.fitting()
assert shape(GL23, FGL) == shape(Q8, Q8.all)
assert {GL23.elems[x] for x in FGL} == {SL23.elems[x] for x in FSL}
assert shape(F20, F20.fitting()) == CYCLIC(5)
F33 = S3xS3.fitting()
assert len(F33) == 9 and S3xS3.order_counts(F33) == {1: 1, 3: 8}
assert A5.fitting() == A5.one and S5.fitting() == S5.one
assert len(A5.normal_subgroups()) == 2 and [len(N) for N in S5.normal_subgroups()] == [1, 60, 120]
# F_20: the centraliser of the Sylow 5-subgroup is that subgroup
P5 = F20.sylow_one(5)
assert F20.centraliser(P5) == P5 == F20.fitting()
# quotients by the Fitting subgroup
assert shape(*(lambda Q: (Q, Q.all))(S4.quotient(V4)[0])) == shape(S3, S3.all)
assert GL23.quotient(FGL)[0].n == 6 and not GL23.quotient(FGL)[0].is_abelian(GL23.quotient(FGL)[0].all)
assert SL23.quotient(FSL)[0].n == 3
QF = F20.quotient(F20.fitting())[0]
assert shape(QF, QF.all) == CYCLIC(4)
Q33 = S3xS3.quotient(F33)[0]
assert Q33.order_counts() == {1: 1, 2: 3}
QG = GL23.quotient(FGL)[0]
assert shape(QG, QG.all) == shape(S3, S3.all)
QA = A4.quotient(A4.fitting())[0]
assert QA.n == 3 and S3.quotient(S3.fitting())[0].n == 2
# two different Sylow 3-subgroups of SL_2(F_3)
assert SL23.gen([SL23.index[(1, 1, 0, 1)]]) != SL23.gen([SL23.index[(1, 0, 1, 1)]])
assert len(SL23.gen([SL23.index[(1, 1, 0, 1)]])) == 3 == len(SL23.gen([SL23.index[(1, 0, 1, 1)]]))
done("grp.nilpotent.eg-fitting-subgroups-of-ten-groups")

# --- grp.nilpotent.eg-p-cores-of-s4 -------------------------------------------------
syl2, syl3 = S4.sylows(2), S4.sylows(3)
assert len(syl2) == 3 and len(syl3) == 4
assert frozenset.intersection(*syl2) == V4 == S4.p_core(2)
assert frozenset.intersection(*syl3) == S4.one == S4.p_core(3)
# any two of the three Sylow 2-subgroups already meet in V_4
assert all(P & Q == V4 for P in syl2 for Q in syl2 if P != Q)
def listed(cycle_lists):
    return frozenset(idx(S4, c, 4) for c in cycle_lists)


P1 = V4 | listed([[[0, 2]], [[1, 3]], [[0, 1, 2, 3]], [[0, 3, 2, 1]]])
P2 = V4 | listed([[[0, 1]], [[2, 3]], [[0, 2, 1, 3]], [[0, 3, 1, 2]]])
P3 = V4 | listed([[[0, 3]], [[1, 2]], [[0, 1, 3, 2]], [[0, 2, 3, 1]]])
assert syl2 == {P1, P2, P3}
assert syl3 == {S4.gen([idx(S4, [c], 4)]) for c in ([0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3])}
done("grp.nilpotent.eg-p-cores-of-s4")

# --- grp.nilpotent.eg-class-bound-attained-in-d4-and-d8 -----------------------------
D4 = D[4]
r, s = D4.index[(1, 0)], D4.index[(0, 1)]
H, K = D4.gen([r]), D4.gen([s, D4.T[r][r]])
assert D4.is_normal(H) and D4.is_normal(K) and D4.is_abelian(H) and D4.is_abelian(K)
assert len(H) == 4 == len(K) and D4.gen(H | K) == D4.all and D4.nil_class(D4.all) == 2
assert D4.order_counts(K) == {1: 1, 2: 3} and len(H & K) == 2
D8 = D[8]
r, s = D8.index[(1, 0)], D8.index[(0, 1)]
H, K = D8.gen([r]), D8.gen([D8.T[r][r], s])
assert D8.is_normal(H) and D8.is_normal(K) and len(H) == 8 == len(K)
assert D8.nil_class(H) == 1 and D8.nil_class(K) == 2 and D8.gen(H | K) == D8.all
assert D8.nil_class(D8.all) == 3
assert shape(D8, K) == shape(D4, D4.all)
done("grp.nilpotent.eg-class-bound-attained-in-d4-and-d8")

# --- grp.nilpotent.eg-fitting-series-of-s4 ------------------------------------------
def fitting_series(G):
    """The upper Fitting series, as subgroups of G; stops when it stops growing."""
    series = [G.one]
    while True:
        Q, image, preimage = G.quotient(series[-1])
        nxt = preimage(Q.fitting())
        if nxt == series[-1]:
            return series
        series.append(nxt)


assert fitting_series(S4) == [S4.one, V4, A4inS4, S4.all]
Q, image, preimage = S4.quotient(V4)
assert Q.n == 6 and len(Q.fitting()) == 3 and preimage(Q.fitting()) == A4inS4
assert fitting_series(A5) == [A5.one] and fitting_series(S5) == [S5.one]
# the derived series of S_4 is the same chain read downwards
d1 = S4.commutator_subgroup(S4.all, S4.all)
d2 = S4.commutator_subgroup(d1, d1)
d3 = S4.commutator_subgroup(d2, d2)
assert [d1, d2, d3] == [A4inS4, V4, S4.one]
done("grp.nilpotent.eg-fitting-series-of-s4")

# --- grp.nilpotent.eg-trivial-fitting-subgroup-in-a5-and-s5 -------------------------
assert A5.fitting() == A5.one and S5.fitting() == S5.one and A5.centre() == A5.one
assert all(S5.p_core(p) == S5.one for p in (2, 3, 5)) and all(A5.p_core(p) == A5.one for p in (2, 3, 5))
done("grp.nilpotent.eg-trivial-fitting-subgroup-in-a5-and-s5")

# --- grp.nilpotent.false-product-of-nilpotent-subgroups -----------------------------
A3 = S3.gen([idx(S3, [[0, 1, 2]], 3)])
T = S3.gen([idx(S3, [[0, 1]], 3)])
assert S3.is_abelian(A3) and S3.is_abelian(T) and S3.is_normal(A3) and not S3.is_normal(T)
assert {S3.T[a][t] for a in A3 for t in T} == S3.all and not S3.is_nilpotent(S3.all)
assert S3.commutator_subgroup(A3, S3.all) == A3 and S3.commutator_subgroup(A3, A3) == S3.one
assert S3.commutator_subgroup(T, A3) == A3 and not S3.commutator_subgroup(T, A3) <= T
done("grp.nilpotent.false-product-of-nilpotent-subgroups")

# --- grp.nilpotent.false-product-of-abelian-normal-is-abelian -----------------------
i, j = Q8.index[(1, 0)], Q8.index[(0, 1)]
I, J = Q8.gen([i]), Q8.gen([j])
assert Q8.is_normal(I) and Q8.is_normal(J) and Q8.is_abelian(I) and Q8.is_abelian(J)
assert Q8.gen(I | J) == Q8.all and not Q8.is_abelian(Q8.all) and Q8.nil_class(Q8.all) == 2
assert not D4.is_abelian(D4.all)
# the groups of order below 8 that are not abelian: only S_3 among those built here, and it is not nilpotent
assert not S3.is_nilpotent(S3.all)
r, s = D4.index[(1, 0)], D4.index[(0, 1)]
r2 = D4.T[r][r]
HD, KD = D4.gen([r]), D4.gen([s, r2])
assert HD & KD == D4.gen([r2]) == D4.centre() and D4.comm(r, s) == r2
assert D4.commutator_subgroup(HD, KD) <= HD & KD
done("grp.nilpotent.false-product-of-abelian-normal-is-abelian")

# --- grp.nilpotent.false-fitting-in-infinite-groups (partial: the unit is check=none) ------
# the classes of the summands D_{2^k} grow without bound: class k for k = 1, ..., 5
for k in range(1, 6):
    assert D[2 ** k].nil_class(D[2 ** k].all) == k
done("grp.nilpotent.false-fitting-in-infinite-groups")

# --- grp.nilpotent.false-fitting-of-quotient ----------------------------------------
Q, image, preimage = S3.quotient(A3)
assert S3.fitting() == A3 and image(S3.gen(S3.fitting() | A3)) == Q.one
assert Q.n == 2 and Q.fitting() == Q.all
done("grp.nilpotent.false-fitting-of-quotient")

# --- grp.nilpotent.false-fitting-monotone -------------------------------------------
assert S3.fitting(T) == T and not T <= S3.fitting() and T & S3.fitting() == S3.one
done("grp.nilpotent.false-fitting-monotone")

# --- grp.nilpotent.false-fitting-quotient-is-nilpotent ------------------------------
Q, image, preimage = S4.quotient(S4.fitting())
assert Q.n == 6 and not Q.is_nilpotent(Q.all)
# the non-abelian groups of orders 12, 18 and 20 built here have a nilpotent quotient by F
for G in (A4, D[6], Dic3, D[9], D[10], F20):
    Q = G.quotient(G.fitting())[0]
    assert Q.is_nilpotent(Q.all)
done("grp.nilpotent.false-fitting-quotient-is-nilpotent")

# --- x.grp.nilpotent.fitting-subgroup.01 --------------------------------------------
assert len(A4.fitting()) == 4 and len(A4.p_core(2)) == 4 and len(A4.p_core(3)) == 1
D9 = D[9]
assert D9.fitting() == D9.gen([D9.index[(1, 0)]]) == D9.p_core(3) and len(D9.p_core(2)) == 1
assert len(D9.sylows(2)) == 9
assert len(F20.fitting()) == 5 and len(F20.p_core(5)) == 5 and len(F20.p_core(2)) == 1
assert len(F20.sylows(2)) == 5
assert len(S3xS3.fitting()) == 9 and S3xS3.p_core(3) == S3xS3.fitting() and len(S3xS3.p_core(2)) == 1
assert len(A4.sylows(3)) == 4 and len(S3xS3.sylows(2)) == 9
done("x.grp.nilpotent.fitting-subgroup.01")

# --- x.grp.nilpotent.fitting-subgroup.02 --------------------------------------------
# D_8 = <r><r^2, s> with classes 1 + 2 = 3 was checked above; H = K = D_8 gives class 3 < 3 + 3;
# and <r^4> (class 1) times <r> (class 1) is <r>, of class 1 < 2
r = D8.index[(1, 0)]
r4 = D8.T[D8.T[r][r]][D8.T[r][r]]
assert D8.gen(D8.gen([r4]) | D8.gen([r])) == D8.gen([r]) and D8.nil_class(D8.gen([r])) == 1
lower = D8.lower_series(D8.all)
assert [len(X) for X in lower] == [16, 4, 2, 1]
done("x.grp.nilpotent.fitting-subgroup.02")

# --- x.grp.nilpotent.fitting-subgroup.03 --------------------------------------------
Q = S3.quotient(S3.fitting())[0]
assert Q.fitting() == Q.all and Q.n == 2                      # (a) F(G/F(G)) is not trivial for S_3
assert S3.fitting(T) != T & S3.fitting()                      # (b)
for G in (S3, S4, A4, D[6], SL23, F20):                       # (c) H cap F(G) <= F(H) for every subgroup H
    F = G.fitting()
    for Hs in G.subgroups():
        assert Hs & F <= G.fitting(Hs)
done("x.grp.nilpotent.fitting-subgroup.03")

# --- x.grp.nilpotent.fitting-subgroup.04 --------------------------------------------
A3g = perm_group([[[0, 1, 2]]], 3)
assert A3g.fitting() == A3g.all and len(S3.fitting()) == 3
assert len(A4.fitting()) == 4 and len(S4.fitting()) == 4
assert len(A5.fitting()) == 1 and len(S5.fitting()) == 1
A6 = perm_group([[[0, 1, 2, 3, 4]], [[3, 4, 5]]], 6)
assert A6.n == 360 and A6.normal_subgroups() == [A6.one, A6.all] and A6.centre() == A6.one
assert A6.fitting() == A6.one
done("x.grp.nilpotent.fitting-subgroup.04")

# --- x.grp.nilpotent.fitting-subgroup.05 --------------------------------------------
for G, H in ((S3, S3), (S3, D[4]), (A4, S3), (D[6], Q8)):
    P = direct(G, H)
    expected = frozenset(P.index[(x, y)] for x in G.fitting() for y in H.fitting())
    assert P.fitting() == expected
done("x.grp.nilpotent.fitting-subgroup.05")

# --- x.grp.nilpotent.fitting-subgroup.06 (instances only: the unit is check=none) ------
STOCK = [S3, S4, A4, F20, S3xS3, SL23, GL23, D[6], D[9], D[10], D[12], Dic3, Dic6, C4xS3, C3sdC8, Q8, D[4]]
for G in STOCK:
    for p in primes_of(G.n):
        core = G.p_core(p)
        Q = G.quotient(core)[0]
        assert Q.p_core(p) == Q.one
        for N in G.normal_subgroups():
            assert G.p_core(p, N) == N & core
done("x.grp.nilpotent.fitting-subgroup.06")

# --- x.grp.nilpotent.fitting-subgroup.09 --------------------------------------------
# the witness to the flawed step: [A_3, S_3] = A_3 although A_3 is abelian (asserted above)
assert S3.commutator_subgroup(A3, S3.all) != S3.one
done("x.grp.nilpotent.fitting-subgroup.09")

# --- x.grp.nilpotent.fitting-subgroup.10 --------------------------------------------
SMALL = [S3, S4, A4, F20, SL23, GL23, D[6], D[9], D[10], D[12], Dic3, Dic6, C4xS3, C3sdC8, Q8, D[4], D[8]]
PHI = {id(G): G.frattini() for G in SMALL}
for G in SMALL:
    Q, image, preimage = G.quotient(PHI[id(G)])
    assert Q.is_abelian(image(G.fitting()))
ZSL = SL23.centre()
assert PHI[id(SL23)] == ZSL and len(ZSL) == 2
Q, image, preimage = SL23.quotient(ZSL)
assert Q.order_counts(image(SL23.fitting())) == {1: 1, 2: 3}
assert PHI[id(S4)] == S4.one and S4.is_abelian(S4.fitting())
stabs = [frozenset(x for x in S4.all if S4.elems[x][i] == i) for i in range(4)]
assert all(M in S4.maximal_subgroups() for M in stabs) and frozenset.intersection(*stabs) == S4.one
done("x.grp.nilpotent.fitting-subgroup.10")

# --- x.grp.nilpotent.fitting-subgroup.12 --------------------------------------------
Z = SL25.centre()
minus_one = SL25.index[(4, 0, 0, 4)]
assert Z == frozenset([0, minus_one]) and SL25.involutions() == [minus_one]
assert SL25.normal_subgroups() == [SL25.one, Z, SL25.all]
assert SL25.fitting() == Z
Q = SL25.quotient(Z)[0]
assert Q.n == 60 and len(Q.normal_subgroups()) == 2 and Q.fitting() == Q.one
# Phi is normal, so it is 1, Z or G; it is Z as soon as some maximal subgroup is proper and every
# subgroup of even order contains the only involution. A direct check: -1 is a non-generator,
# in the sense that <x, y, -1> = G forces <x, y> = G for all x, y (and G is generated by two elements).
a, b = SL25.index[(1, 1, 0, 1)], SL25.index[(1, 0, 1, 1)]
assert SL25.gen([a, b]) == SL25.all
for M in {SL25.gen([x, y]) for x in range(SL25.n) for y in range(x, SL25.n)}:
    assert M == SL25.all or SL25.gen(M | Z) != SL25.all
done("x.grp.nilpotent.fitting-subgroup.12")

# --- x.grp.nilpotent.fitting-subgroup.13 --------------------------------------------
for G in SMALL:
    F = G.fitting()
    for M in G.maximal_subgroups():
        assert F <= M or G.is_normal(M & F)
# both cases occur in S_4: A_4 contains V_4, and a point stabiliser meets V_4 in 1
stab = frozenset(x for x in S4.all if S4.elems[x][3] == 3)
assert stab in S4.maximal_subgroups() and stab & V4 == S4.one
assert A4inS4 in S4.maximal_subgroups() and V4 <= A4inS4
# in D_6 the maximal subgroup <r^2, s> meets F = <r> in <r^2>
assert T1 in D6.maximal_subgroups() and T1 & R == R2
done("x.grp.nilpotent.fitting-subgroup.13")

# --- x.grp.nilpotent.fitting-subgroup.15 --------------------------------------------
series = fitting_series(GL23)
assert [len(X) for X in series] == [1, 8, 24, 48]
assert {GL23.elems[x] for x in series[2]} == set(SL23.elems)
inv = GL23.involutions()
det = lambda m: (m[0] * m[3] - m[1] * m[2]) % 3
assert len(inv) == 13 and sum(1 for x in inv if det(GL23.elems[x]) == 2) == 12
assert len(GL23.centraliser([GL23.index[(1, 0, 0, 2)]])) == 4
two_elements = [x for x in range(GL23.n) if is_power_of(GL23.order(x), 2)]
assert len(two_elements) > 16
assert len(GL23.sylows(2)) == 3 and len(GL23.sylows(3)) == 4
assert len(GL23.p_core(2)) == 8 and len(GL23.p_core(3)) == 1
W = S3wrC2
series = fitting_series(W)
assert [len(X) for X in series] == [1, 9, 72]
E = series[1]
assert W.order_counts(E) == {1: 1, 3: 8} and W.p_core(2) == W.one and W.p_core(3) == E
base = frozenset(x for x in W.all if all(W.elems[x][i] < 3 for i in range(3)))
assert len(base) == 36 and W.is_normal(base) and W.fitting(base) == E
assert all(not E <= W.centraliser([x]) for x in W.all - base)
QW = W.quotient(E)[0]
assert shape(QW, QW.all) == shape(D4, D4.all) and QW.nil_class(QW.all) == 2
done("x.grp.nilpotent.fitting-subgroup.15")

# --- x.grp.nilpotent.fitting-subgroup.17 --------------------------------------------
def pair(G):
    F = G.fitting()
    Q = G.quotient(F)[0]
    return shape(G, F), shape(Q, Q.all)


assert pair(D[6]) == pair(Dic3) == (CYCLIC(6), CYCLIC(2))
assert pair(A4) == ((4, ((1, 1), (2, 3))), CYCLIC(3))
assert len(D[6].involutions()) == 7 and len(Dic3.involutions()) == 1
four = [D[12], Dic6, C4xS3, C3sdC8]
assert all(pair(G) == (CYCLIC(12), CYCLIC(2)) for G in four)
assert [len(G.involutions()) for G in four] == [13, 1, 7, 1]
assert 8 not in Dic6.order_counts() and C3sdC8.order_counts()[8] == 12
# the action of an element outside F on a generator a of F: a -> a^u
def action_exponents(G):
    F = G.fitting()
    out = set()
    for a in F:
        if G.order(a) != len(F):
            continue
        for g in G.all - F:
            image = G.conj(g, a)
            power, u = a, 1
            while power != image:
                power, u = G.T[power][a], u + 1
            out.add(u)
    return out


assert action_exponents(D[12]) == {11} == action_exponents(Dic6)
assert action_exponents(C4xS3) == {5} == action_exponents(C3sdC8)
assert action_exponents(D[6]) == {5} == action_exponents(Dic3)
# an involution outside F exists (the extension splits) for D_6, D_12 and C_4 x S_3 only
outside = lambda G: any(x not in G.fitting() for x in G.involutions())
assert [outside(G) for G in (D[6], Dic3, D[12], Dic6, C4xS3, C3sdC8)] == [True, False, True, False, True, False]
assert pair(S4)[0][0] == 4 and pair(SL23)[0][0] == 8 and pair(S4)[1] == shape(S3, S3.all)
C2 = cyclic(2)
C2xD6, C2xDic3 = direct(C2, D[6]), direct(C2, Dic3)
C6xC2 = direct(cyclic(6), C2)
assert pair(C2xD6) == pair(C2xDic3) == (shape(C6xC2, C6xC2.all), CYCLIC(2))
assert len(C2xD6.involutions()) == 15 and len(C2xDic3.involutions()) == 3
assert shape(SL23, SL23.fitting()) == shape(Q8, Q8.all) and pair(SL23)[1] == CYCLIC(3)
done("x.grp.nilpotent.fitting-subgroup.17")

# --- tests of the theorems on the stock of groups (instances, not proofs) -----------
ALL = STOCK + [A5, S5, S3wrC2, D[8], D[16]]
for G in ALL:
    F = G.fitting()
    normals = G.normal_subgroups()
    nil = [N for N in normals if G.is_nilpotent(N)]
    # grp.nilpotent.fitting-theorem: the class of HK is at most the sum of the classes
    for Hn in nil:
        for Kn in nil:
            HK = G.gen(Hn | Kn)
            assert G.nil_class(HK) <= G.nil_class(Hn) + G.nil_class(Kn)
    # grp.nilpotent.p-core-is-intersection-of-sylows and grp.nilpotent.fitting-as-product-of-p-cores
    cores = []
    for p in primes_of(G.n):
        core = G.p_core(p)
        assert core == frozenset.intersection(*G.sylows(p))
        assert core == frozenset(x for x in F if is_power_of(G.order(x), p))
        cores.append(core)
    prod_order = 1
    for core in cores:
        prod_order *= len(core)
    assert prod_order == len(F) and G.gen(frozenset().union(*cores)) == F
    # grp.nilpotent.fitting-contains-subnormal-nilpotent: x lies in F(G) iff <x> is subnormal,
    # and F(N) = N cap F(G) for N normal
    for x in range(G.n):
        assert (x in F) == G.is_subnormal(G.gen([x]))
    for N in normals:
        assert G.fitting(N) == N & F
    # grp.nilpotent.fitting-centralises-chief-factors and grp.nilpotent.fitting-nontrivial-in-solvable
    minimal = [N for N in normals if len(N) > 1 and not any(G.one < M < N for M in normals)]
    for N in minimal:
        assert all(G.comm(x, y) == 0 for x in N for y in F)
        if G.is_abelian(N):
            assert N <= G.centre(F)
    assert (F == G.one) == all(not G.is_abelian(N) for N in minimal)
    chain = [G.one]
    while chain[-1] != G.all:
        above = [N for N in normals if chain[-1] < N]
        chain.append(min(above, key=len))
    cent = G.all
    for lo, hi in zip(chain, chain[1:]):
        assert not any(lo < M < hi for M in normals)
        cent &= frozenset(g for g in G.all if all(G.comm(h, g) in lo for h in hi))
    assert cent == F
    # grp.nilpotent.frattini-in-fitting, the half about the centre
    Zg = G.centre()
    Q, image, preimage = G.quotient(Zg)
    assert Zg <= F and Q.fitting() == image(F)
for G in SMALL:
    # grp.nilpotent.frattini-in-fitting, the half about the Frattini subgroup
    Phi = PHI[id(G)]
    Q, image, preimage = G.quotient(Phi)
    assert Phi <= G.fitting() and Q.fitting() == image(G.fitting())
print("ok tests of the seven theorems on", len(ALL), "groups (instances only)")
