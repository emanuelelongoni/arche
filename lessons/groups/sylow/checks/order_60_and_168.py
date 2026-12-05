"""Checks of the concrete claims in 10-order-60-and-168.md.

Run from the cluster directory: python3 checks/order_60_and_168.py
Plain Python; sympy is used only for divisors.

A finite group is built from a list of elements and a multiplication and stored by its Cayley
table on the indices 0, ..., n-1. Nothing relies on sympy's convention for multiplying
permutations: a permutation is a tuple t with t[i] the image of i, and mul(a, b) applies b first
and a last, as in the lesson. Points are numbered from 0 here and from 1 in the lesson; the
non-zero vectors of F_2^3 are numbered 1, ..., 7 by x1 + 2 x2 + 4 x3, in both places.
"""
from itertools import permutations, product
from math import factorial, gcd

from sympy import divisors


def done(unit, what=""):
    print("ok", unit, what)


# --- arithmetic ---------------------------------------------------------------------
def split(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a, n


def allowed(n, p):
    """The values of n_p allowed by the counting theorem: divisors of m that are 1 mod p."""
    _, m = split(n, p)
    return [d for d in divisors(m) if d % p == 1 % p]


def lcm(a, b):
    return a * b // gcd(a, b)


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


# --- permutations -------------------------------------------------------------------
def mul(a, b):
    return tuple(a[i] for i in b)


def perm(cycles, n):
    t = list(range(n))
    for c in cycles:
        for i, x in enumerate(c):
            t[x] = c[(i + 1) % len(c)]
    return tuple(t)


def cycle_type(t):
    seen, out = set(), []
    for i in range(len(t)):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.add(j)
            j, k = t[j], k + 1
        out.append(k)
    return tuple(sorted(out, reverse=True))


def sign(t):
    return 1 if sum(k - 1 for k in cycle_type(t)) % 2 == 0 else -1


def closure(gens, op, e):
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = op(g, x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


# --- finite groups by Cayley table ----------------------------------------------------
class Group:
    def __init__(self, elements, op, name):
        self.name = name
        self.els = list(elements)
        self.idx = {x: i for i, x in enumerate(self.els)}
        assert len(self.idx) == len(self.els)
        self.n = len(self.els)
        self.t = [[self.idx[op(x, y)] for y in self.els] for x in self.els]
        es = [i for i in range(self.n) if all(self.t[i][j] == j for j in range(self.n))]
        assert len(es) == 1
        self.e = es[0]
        self.inv = [self.t[i].index(self.e) for i in range(self.n)]
        self.ord = [self._order(i) for i in range(self.n)]

    def _order(self, i):
        k, x = 1, i
        while x != self.e:
            x, k = self.t[x][i], k + 1
        return k

    def gen(self, gens, limit=None):
        seen, todo = {self.e}, [self.e]
        while todo:
            x = todo.pop()
            for g in gens:
                y = self.t[g][x]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
                    if limit is not None and len(seen) > limit:
                        return None
        return frozenset(seen)

    def conj(self, g, H):
        return frozenset(self.t[self.t[g][h]][self.inv[g]] for h in H)

    def is_normal(self, H):
        return all(self.conj(g, H) == H for g in range(self.n))

    def normaliser(self, H):
        return frozenset(g for g in range(self.n) if self.conj(g, H) == H)

    def centraliser(self, H):
        return frozenset(g for g in range(self.n) if all(self.t[g][h] == self.t[h][g] for h in H))

    def centre(self):
        return self.centraliser(range(self.n))

    def census(self):
        c = {}
        for k in self.ord:
            c[k] = c.get(k, 0) + 1
        return dict(sorted(c.items()))

    def abelian_set(self, H):
        return all(self.t[i][j] == self.t[j][i] for i in H for j in H)

    def sylow(self, p):
        a, _ = split(self.n, p)
        pel = [x for x in range(self.n) if self.ord[x] == p ** split(self.ord[x], p)[0]]
        H = frozenset([self.e])
        grown = True
        while grown:
            grown = False
            for x in pel:
                if x in H:
                    continue
                K = self.gen(list(H) + [x])
                if len(K) == p ** split(len(K), p)[0]:
                    H, grown = K, True
                    break
        assert len(H) == p ** a, (self.name, p, len(H))
        return {self.conj(g, H) for g in range(self.n)}

    def n_p(self, p):
        return len(self.sylow(p))

    def normal_closure(self, x):
        gens = {self.t[self.t[g][x]][self.inv[g]] for g in range(self.n)}
        return self.gen(list(gens))

    def simple(self):
        return all(len(self.normal_closure(x)) == self.n for x in range(self.n) if x != self.e)

    def subgroups_of_order(self, k):
        """Subgroups of order k generated by at most two elements."""
        out = set()
        cand = [x for x in range(self.n) if k % self.ord[x] == 0]
        for x in cand:
            for y in cand:
                H = self.gen([x, y], limit=k)
                if H is not None and len(H) == k:
                    out.add(H)
        return out


def perm_group(gens, name):
    e = tuple(range(len(gens[0])))
    return Group(sorted(closure(gens, mul, e)), mul, name)


def cyclic(n):
    return Group(range(n), lambda x, y: (x + y) % n, f"C{n}")


def direct(G, H):
    return Group(list(product(range(G.n), range(H.n))),
                 lambda x, y: (G.t[x[0]][y[0]], H.t[x[1]][y[1]]), f"{G.name}x{H.name}")


def dihedral(k):
    """D_k, of order 2k: pairs (i, j) meaning r^i s^j, with s r s^-1 = r^-1."""
    return Group(list(product(range(k), range(2))),
                 lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % k, (x[1] + y[1]) % 2), f"D{k}")


def action_hom(G, objects, act):
    """The permutation of range(len(objects)) by which each element of G acts."""
    pos = {o: i for i, o in enumerate(objects)}
    return [tuple(pos[act(g, o)] for o in objects) for g in range(G.n)]


def on_subgroups(G):
    return lambda g, H: G.conj(g, H)


# ======================================================================================
# A_5 on the points 0..4
S5 = perm_group([perm([[0, 1, 2, 3, 4]], 5), perm([[0, 1]], 5)], "S5")
A5_els = [x for x in S5.els if sign(x) == 1]
A5 = Group(A5_els, mul, "A5")
assert A5.n == 60 and A5.simple()
assert A5.census() == {1: 1, 2: 15, 3: 20, 5: 24}
P = lambda cycles: A5.idx[perm(cycles, 5)]

# --- grp.sylow.pair-sylow-2-and-sylow-5-in-a5 -----------------------------------------
# Case 1: V_i = e and the three double transpositions fixing i; g V_i g^-1 = V_{g(i)}.
V = []
for i in range(5):
    others = [j for j in range(5) if j != i]
    a, b, c, d = others
    V.append(frozenset([A5.e, P([[a, b], [c, d]]), P([[a, c], [b, d]]), P([[a, d], [b, c]])]))
assert set(V) == A5.sylow(2) and len(set(V)) == 5
for g in range(A5.n):
    for i in range(5):
        assert A5.conj(g, V[i]) == V[A5.els[g][i]]
hom5 = action_hom(A5, V, on_subgroups(A5))
assert all(hom5[g] == A5.els[g] for g in range(A5.n))  # the action on the V_i is the action on points
# Case 2: P_abc = <(1 2 a b c)>, labels in the order 345, 354, 435, 453, 534, 543
labels = [(2, 3, 4), (2, 4, 3), (3, 2, 4), (3, 4, 2), (4, 2, 3), (4, 3, 2)]
Syl5 = [A5.gen([P([[0, 1, a, b, c]])]) for a, b, c in labels]
assert set(Syl5) == A5.sylow(5) and len(set(Syl5)) == 6
for k, (a, b, c) in enumerate(labels):  # each P contains exactly one 5-cycle sending 1 to 2
    assert [x for x in Syl5[k] if A5.els[x][0] == 1] == [P([[0, 1, a, b, c]])]
hom6 = action_hom(A5, Syl5, on_subgroups(A5))
c5, t3, s2 = P([[0, 1, 2, 3, 4]]), P([[0, 1, 2]]), P([[0, 1], [2, 3]])
# images, as permutations of the labels 1..6 (0..5 here)
assert hom6[c5] == perm([[1, 3, 5, 4, 2]], 6), hom6[c5]  # (2 4 6 5 3)
assert hom6[t3] == perm([[0, 2, 3], [1, 4, 5]], 6), hom6[t3]  # (1 3 4)(2 5 6)
assert hom6[s2] == perm([[0, 4], [2, 5]], 6), hom6[s2]  # (1 5)(3 6)
assert len(set(hom6)) == 60  # faithful
assert all(sign(x) == 1 for x in hom6)  # inside A_6
assert len({hom6[g][0] for g in range(60)}) == 6  # transitive
assert all(cycle_type(x) != (3, 1, 1, 1) for x in hom6)  # no 3-cycle in the image
types = {}
for g in range(60):
    types.setdefault(A5.ord[g], set()).add(cycle_type(hom6[g]))
assert types == {1: {(1,) * 6}, 2: {(2, 2, 1, 1)}, 3: {(3, 3)}, 5: {(5, 1)}}
# the stabiliser of V_5 is its normaliser, the even permutations of 1..4, of order 12 and index 5
assert A5.normaliser(V[4]) == frozenset(g for g in range(60) if A5.els[g][4] == 4)
assert len(A5.normaliser(V[4])) == 12 and 60 // 12 == 5
# s = (1 2)(3 4) sends (1 2 3 4 5) to (2 1 4 3 5), whose inverse is (1 2 5 3 4), in subgroup 534
assert A5.t[A5.t[s2][c5]][A5.inv[s2]] == P([[1, 0, 3, 2, 4]])
assert A5.inv[P([[1, 0, 3, 2, 4]])] == P([[0, 1, 4, 2, 3]]) and labels[4] == (4, 2, 3)
done("grp.sylow.pair-sylow-2-and-sylow-5-in-a5")

# --- grp.sylow.order-60-several-sylow-5 ------------------------------------------------
assert allowed(60, 5) == [1, 6] and 6 * 4 == 24
# orders of a proper normal subgroup divisible by 5 holding 24 elements of order 5 and e
assert [d for d in divisors(60) if d % 5 == 0 and d >= 25 and d < 60] == [30]
# orders of a proper non-trivial normal subgroup prime to 5, and the orders of the quotients
small = [d for d in divisors(60) if d % 5 and 1 < d]
assert small == [2, 3, 4, 6, 12] and [60 // d for d in small] == [30, 20, 15, 10, 5]
for k in (5, 10, 15, 20):
    assert allowed(k, 5) == [1]
assert allowed(30, 5) == [1, 6]  # order 30 needs the theorem on order 30, not arithmetic alone
assert [5 * d for d in (2, 3, 4, 6)] == [10, 15, 20, 30]
assert allowed(12, 2) == [1, 3] and allowed(12, 3) == [1, 4]
done("grp.sylow.order-60-several-sylow-5", "(arithmetic of the proof)")
assert A5.n_p(5) == 6 and A5.simple()
done("grp.permutations.a5-simple.proof-six-sylow-5-subgroups")

# --- grp.sylow.order-60-sylow-numbers --------------------------------------------------
assert allowed(60, 3) == [1, 4, 10] and allowed(60, 2) == [1, 3, 5, 15]
assert all(factorial(k) % 60 != 0 for k in (2, 3, 4)) and factorial(5) % 60 == 0
assert [d for d in divisors(60) if d % 4 == 0 and d > 4] == [12, 20, 60]
assert 15 * 3 + 6 * 4 > 59 and 15 * 3 + 24 + 20 > 59
assert 60 // 10 == 6 and 60 // 6 == 10 and 60 // 5 == 12
assert (A5.n_p(2), A5.n_p(3), A5.n_p(5)) == (5, 10, 6)
assert {len(A5.normaliser(H)) for H in A5.sylow(2)} == {12}
assert {len(A5.normaliser(H)) for H in A5.sylow(3)} == {6}
assert {len(A5.normaliser(H)) for H in A5.sylow(5)} == {10}
for k in range(2, 5):  # no proper subgroup of index below 5
    assert not A5.subgroups_of_order(60 // k)
done("grp.sylow.order-60-sylow-numbers")

# --- grp.sylow.simple-of-order-60 -------------------------------------------------------
# Proof A in A_5: the coset action on the cosets of N(V_5) is faithful with image A_5.
H = A5.normaliser(V[4])
assert len(H) == 12 and H == frozenset(g for g in range(60) if A5.els[g][4] == 4)  # even perms of 1..4
cosets = sorted({frozenset(A5.t[g][h] for h in H) for g in range(60)}, key=sorted)
assert len(cosets) == 5
act = action_hom(A5, cosets, lambda g, C: frozenset(A5.t[g][x] for x in C))
assert len(set(act)) == 60 and all(sign(x) == 1 for x in act)
# Proof B: K = image of A_5 in A_6 under the six-point action; A_6 on the six cosets of K.
S6 = perm_group([perm([[0, 1, 2, 3, 4, 5]], 6), perm([[0, 1]], 6)], "S6")
A6 = Group([x for x in S6.els if sign(x) == 1], mul, "A6")
assert A6.n == 360 and A6.simple()
K = frozenset(A6.idx[x] for x in hom6)
assert len(K) == 60 and 360 // 60 == 6
assert A6.gen(list(K)) == K
cosK = sorted({frozenset(A6.t[g][k] for k in K) for g in range(360)}, key=sorted)
assert len(cosK) == 6
psi = action_hom(A6, cosK, lambda g, C: frozenset(A6.t[g][x] for x in C))
assert len(set(psi)) == 360  # faithful
assert all(sign(x) == 1 for x in psi)  # image inside A_6, so equal to A_6
iK = cosK.index(K)
stab = {psi[g] for g in range(360) if psi[g][iK] == iK}
assert stab == {psi[k] for k in K} and len(stab) == 60
done("grp.sylow.simple-of-order-60", "(both proofs, instances in A_5 and A_6)")
# the comparison after Proof B: neither hypothesis of the general principle can be dropped
# C_2 is simple and {e} has index 2, but A_2 is trivial
C2 = cyclic(2)
assert C2.simple() and C2.n // 1 == 2 and factorial(2) // 2 == 1
# A_4 is not simple, has no subgroup of order 6 (so none of index 2), V_4 is normal of index 3,
# and |A_4| = 12 > 3 = |A_3|, so A_4 does not embed in A_3
A4w = perm_group([perm([[0, 1, 2]], 4), perm([[0, 1], [2, 3]], 4)], "A4")
assert A4w.n == 12 and not A4w.simple()
assert all(len(A4w.gen([x, y])) != 6 for x in range(12) for y in range(12))
V4w = frozenset(x for x in range(12) if A4w.ord[x] in (1, 2))
assert len(V4w) == 4 and A4w.gen(list(V4w)) == V4w and A4w.is_normal(V4w) and 12 // 4 == 3
assert factorial(3) // 2 == 3 < 12
done("grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups", "(the witnesses C_2 and A_4 of the comparison)")

# --- grp.sylow.simple-168-first-facts -------------------------------------------------
assert 168 == 2 ** 3 * 3 * 7
assert allowed(168, 7) == [1, 8] and allowed(168, 3) == [1, 4, 7, 28] and allowed(168, 2) == [1, 3, 7, 21]
assert all(factorial(k) % 168 != 0 for k in range(2, 7)) and factorial(7) % 168 == 0
assert 168 // 8 == 21 and 8 * 6 == 48 and 168 // 4 == 42 and 168 // 3 == 56
orders_s8 = {lambda_ for lambda_ in (
    __import__("functools").reduce(lcm, part, 1) for part in partitions(8))}
assert 21 not in orders_s8
assert 168 % 14 == 0 and 21 % 2 == 1
done("grp.sylow.simple-168-first-facts", "(arithmetic, and no element of order 21 in S_8)")


# --- grp.sylow.eg-gl3-f2 --------------------------------------------------------------
def vec(n):
    return (n & 1, (n >> 1) & 1, (n >> 2) & 1)


def num(v):
    return v[0] + 2 * v[1] + 4 * v[2]


def mat_apply(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(3)) % 2 for i in range(3))


def mat_mul(M, N):
    return tuple(tuple(sum(M[i][k] * N[k][j] for k in range(3)) % 2 for j in range(3)) for i in range(3))


def mat_perm(M):
    """M as a permutation of 0..7 (0 is the zero vector, fixed); the lesson uses 1..7."""
    return tuple(num(mat_apply(M, vec(n))) for n in range(8))


mats = []
for entries in product((0, 1), repeat=9):
    M = (entries[0:3], entries[3:6], entries[6:9])
    if len({mat_perm(M)[n] for n in range(1, 8)}) == 7:
        mats.append(M)
assert len(mats) == 168 == 7 * 6 * 4
for M in mats[:40]:
    for N in mats[:40]:
        assert mat_perm(mat_mul(M, N)) == mul(mat_perm(M), mat_perm(N))  # matrix product = composite
GL = Group([mat_perm(M) for M in mats], mul, "GL3F2")
assert GL.n == 168
assert GL.census() == {1: 1, 2: 21, 3: 56, 4: 42, 7: 48}
assert (GL.n_p(2), GL.n_p(3), GL.n_p(7)) == (21, 28, 8)
Syl7 = sorted(GL.sylow(7), key=sorted)
N7 = GL.normaliser(Syl7[0])
assert len(N7) == 21 and not GL.abelian_set(N7)
assert {len(GL.normaliser(Q)) for Q in GL.sylow(3)} == {6}
assert {len(GL.normaliser(Q)) for Q in GL.sylow(2)} == {8}
assert GL.simple()
assert all(sign(x) == 1 for x in GL.els)  # even on the eight points 0..7, and on 1..7


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % 2


assert all(det3(M) == 1 for M in mats)  # every determinant is 1
assert [M for M in mats if M in (((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((0, 0, 0), (0, 0, 0), (0, 0, 0)))] == [((1, 0, 0), (0, 1, 0), (0, 0, 1))]
assert 7 * 6 * 4 == 168 and 1 * 3 * 7 == 21
# the matrices A (x -> alpha x) and B (x -> x^2) on F_8 = F_2[alpha], alpha^3 = alpha + 1
A = ((0, 0, 1), (1, 0, 1), (0, 1, 0))  # e1 -> e2, e2 -> e3, e3 -> e1 + e2
B = ((1, 0, 0), (0, 0, 1), (0, 1, 1))  # e1 -> e1, e2 -> e3, e3 -> e2 + e3
pA, pB = mat_perm(A), mat_perm(B)
assert [num(mat_apply(A, vec(n))) for n in (1, 2, 4)] == [2, 4, 3]
assert [num(mat_apply(B, vec(n))) for n in (1, 2, 4)] == [1, 4, 6]
assert pA == perm([[1, 2, 4, 3, 6, 7, 5]], 8), pA
assert pB == perm([[2, 4, 6], [3, 5, 7]], 8), pB
iA, iB = GL.idx[pA], GL.idx[pB]
assert GL.ord[iA] == 7 and GL.ord[iB] == 3
assert GL.t[GL.t[iB][iA]][GL.inv[iB]] == GL.t[iA][iA]  # B A B^-1 = A^2
assert GL.gen([iA, iB]) == GL.normaliser(GL.gen([iA]))
# upper unitriangular matrices: a Sylow 2-subgroup, dihedral of order 8, its own normaliser
U = frozenset(GL.idx[mat_perm(((1, a, b), (0, 1, c), (0, 0, 1)))] for a, b, c in product((0, 1), repeat=3))
assert U in GL.sylow(2) and GL.normaliser(U) == U and not GL.abelian_set(U)
assert sorted(GL.ord[x] for x in U) == [1, 2, 2, 2, 2, 2, 4, 4]
# stabiliser of a non-zero vector: order 24; the action on the eight Sylow 7-subgroups is faithful
assert len([g for g in range(168) if GL.els[g][1] == 1]) == 24
hom8 = action_hom(GL, Syl7, on_subgroups(GL))
assert len(set(hom8)) == 168 and all(sign(x) == 1 for x in hom8)
# each Sylow 3-subgroup lies in exactly two of the eight normalisers N(P_7)
for Q in GL.sylow(3):
    assert sum(1 for R in Syl7 if Q <= GL.normaliser(R)) == 2
assert 8 * 7 == 56 == 28 * 2
done("grp.sylow.eg-gl3-f2")

# --- grp.sylow.false-order-60-means-a5 -------------------------------------------------
C60 = cyclic(60)
A4 = Group([x for x in perm_group([perm([[0, 1, 2]], 4), perm([[0, 1], [2, 3]], 4)], "A4").els], mul, "A4")
assert A4.n == 12
A4C5 = direct(A4, cyclic(5))
D30 = dihedral(30)
for G in (C60, A4C5, D30):
    assert G.n == 60 and G.n_p(5) == 1 and not G.simple()
    assert G.census() != A5.census()
assert C60.census()[60] == 16 and 4 not in A5.census()
assert all(max(G.ord) >= 10 for G in (C60, A4C5, D30)) and max(A5.ord) == 5
assert set(A5.census()) == {1, 2, 3, 5} and 15 in A4C5.census() and 30 in D30.census()
assert set(A4C5.census()) == {1, 2, 3, 5, 10, 15} and set(D30.census()) == {1, 2, 3, 5, 6, 10, 15, 30}
done("grp.sylow.false-order-60-means-a5")

# --- grp.sylow.false-several-sylow-5-means-simple ---------------------------------------
squares = sorted({(x * x) % 11 for x in range(1, 11)})
assert squares == [1, 3, 4, 5, 9]
Aff = Group([(c, d) for c in squares for d in range(11)],
            lambda f, g: ((f[0] * g[0]) % 11, (f[0] * g[1] + f[1]) % 11), "Aff55")
assert Aff.n == 55 and Aff.n_p(5) == 11 and Aff.n_p(11) == 1 and not Aff.simple()
assert Aff.census() == {1: 1, 5: 44, 11: 10}
for f in Aff.els:  # a map with a != 1 fixes exactly one residue
    if f[0] != 1:
        assert sum(1 for x in range(11) if (f[0] * x + f[1]) % 11 == x) == 1
assert S5.n_p(5) == 6 and not S5.simple()
# no smaller order allows n_5 > 1 except 30, which the theorem on order 30 settles
for n in range(5, 55, 5):
    if n != 30:
        assert allowed(n, 5) == [1], n
done("grp.sylow.false-several-sylow-5-means-simple")


# --- grp.sylow.false-six-sylow-5-in-order-120 -----------------------------------------
def m2(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) % 5 for j in range(2)) for i in range(2))


SL = Group([((a, b), (c, d)) for a, b, c, d in product(range(5), repeat=4) if (a * d - b * c) % 5 == 1],
           m2, "SL2F5")
assert SL.n == 120
nz = [v for v in product(range(5), repeat=2) if v != (0, 0)]
assert len(nz) == 24
as_perm = [tuple(nz.index(tuple(sum(M[i][j] * v[j] for j in range(2)) % 5 for i in range(2))) for v in nz)
           for M in SL.els]
assert len(set(as_perm)) == 120  # faithful on the 24 non-zero vectors
for x in range(0, 120, 7):
    for y in range(0, 120, 11):
        assert as_perm[SL.t[x][y]] == mul(as_perm[x], as_perm[y])
A5C2 = direct(A5, cyclic(2))
assert S5.n == 120 and A5C2.n == 120
assert S5.n_p(5) == SL.n_p(5) == A5C2.n_p(5) == 6
assert S5.census()[2] == 25 and SL.census()[2] == 1 and A5C2.census()[2] == 31
assert len(S5.centre()) == 1 and len(SL.centre()) == 2 and len(A5C2.centre()) == 2
minus = SL.idx[((4, 0), (0, 4))]
assert SL.ord[minus] == 2 and SL.centre() == frozenset([SL.e, minus])
kernels = {}
for G in (S5, SL, A5C2):
    syl = sorted(G.sylow(5), key=sorted)
    h = action_hom(G, syl, on_subgroups(G))
    kernels[G.name] = sum(1 for x in h if x == tuple(range(6)))
    assert {len(G.normaliser(Q)) for Q in syl} == {20}
assert kernels == {"S5": 1, "SL2F5": 2, "A5xC2": 2}
h5 = action_hom(S5, sorted(S5.sylow(5), key=sorted), on_subgroups(S5))
assert sign(h5[S5.idx[perm([[0, 1]], 5)]]) == -1 and cycle_type(h5[S5.idx[perm([[0, 1]], 5)]]) == (2, 2, 2)
# two different subgroups of order 5 in SL_2(F_5): upper and lower unitriangular
upper = frozenset(SL.idx[((1, a), (0, 1))] for a in range(5))
lower = frozenset(SL.idx[((1, 0), (a, 1))] for a in range(5))
assert upper != lower and upper in SL.sylow(5) and lower in SL.sylow(5) and allowed(120, 5) == [1, 6]
done("grp.sylow.false-six-sylow-5-in-order-120")

# --- exercises ----------------------------------------------------------------------
# 01: counting in order 60 with n_5 = 6 and n_3 = 10
assert 6 * 4 == 24 and 60 - 24 == 36 and 10 * 2 == 20 and 60 - 24 - 20 == 16 and 1 + 5 * 3 == 16
done("x.grp.sylow.order-60-and-168.01", "(arithmetic only)")
# 02: verdicts; A_5 has no normal subgroup of order 3 or 5, while A_4 x C_5 has one of order 5
assert A5.simple() and any(len(H) == 5 and A4C5.is_normal(H) for H in A4C5.sylow(5))
done("x.grp.sylow.order-60-and-168.02")
# 03: cycle types of the six-point images (asserted above under the pair); fixed points by order
inv_fix = [sum(1 for Q in Syl5 if s in A5.normaliser(Q)) for s in range(60) if A5.ord[s] == 2]
assert set(inv_fix) == {2} and 6 * 5 == 30 == 15 * 2
r = P([[1, 4], [2, 3]])
assert A5.t[A5.t[r][c5]][A5.inv[r]] == A5.inv[c5] and A5.normaliser(Syl5[0]) == A5.gen([c5, r])
for Q in Syl5:
    NQ = A5.normaliser(Q)
    assert sorted(A5.ord[x] for x in NQ) == [1] + [2] * 5 + [5] * 4
assert all(sum(1 for Q in Syl5 if x in A5.normaliser(Q)) == 0 for x in range(60) if A5.ord[x] == 3)
assert all(sum(1 for Q in Syl5 if x in A5.normaliser(Q)) == 1 for x in range(60) if A5.ord[x] == 5)
done("x.grp.sylow.order-60-and-168.03")
# 04: D_30 has fifteen Sylow 2-subgroups
assert D30.n_p(2) == 15 and D30.n_p(3) == 1 and len(D30.centre()) == 2 and C60.n_p(2) == C60.n_p(3) == 1
assert allowed(60, 2) == [1, 3, 5, 15] and A5.n_p(2) == 5
# the subgroups {e, r^15, s r^k, s r^(k+15)} for k = 0..14 are the fifteen Sylow 2-subgroups of D_30
d = D30.idx
assert {frozenset([d[(0, 0)], d[(15, 0)], d[(k, 1)], d[((k + 15) % 30, 1)]]) for k in range(15)} == D30.sylow(2)
# S_3 x C_10 has n_2 = 3: the subgroups {e, t, z, tz}, t a transposition of S_3, z of order 2 in C_10
S3 = perm_group([perm([[0, 1, 2]], 3), perm([[0, 1]], 3)], "S3")
S3C10 = direct(S3, cyclic(10))
assert S3C10.n == 60 and S3C10.n_p(2) == 3
transp = [i for i in range(6) if S3.ord[i] == 2]
z = S3C10.idx[(S3.e, 5)]
expect = {frozenset([S3C10.e, z, S3C10.idx[(t_, 0)], S3C10.idx[(t_, 5)]]) for t_ in transp}
assert len(transp) == 3 and expect == S3C10.sylow(2)
done("x.grp.sylow.order-60-and-168.04")
# 05: with a normal Sylow 5-subgroup, n_3 is 1 or 4; A_4 x C_5 has 4, A_5 has 10
assert A4C5.n_p(3) == 4 and A5.n_p(3) == 10 and [d for d in divisors(60) if 60 % d == 0 and d % 15 == 0]
assert [d for d in divisors(4)] == [1, 2, 4] and 3 % 4 and 4 % 3
done("x.grp.sylow.order-60-and-168.05")
# 06: in A_5: a subgroup of order 12, none of order 15, 20 or 30, no element of order 6
assert len(A5.subgroups_of_order(12)) == 5
assert not A5.subgroups_of_order(15) and not A5.subgroups_of_order(20) and not A5.subgroups_of_order(30)
assert 6 not in A5.census()
assert {lcm_ for lcm_ in (__import__("functools").reduce(lcm, p, 1) for p in partitions(5))} == {1, 2, 3, 4, 5, 6}
assert sign(perm([[0, 1], [2, 3, 4]], 5)) == -1
done("x.grp.sylow.order-60-and-168.06")
# 07: SL_2(F_5): kernel {I, -I} of order 2 (asserted above), normaliser of order 20
done("x.grp.sylow.order-60-and-168.07", "(the instance SL_2(F_5))")
# 08: no permutation of eight points has order 21 (above); a cycle of length 14 or 21 does not fit
assert 14 > 8 and 21 > 8 and 7 + 3 == 10 > 8 and 21 not in orders_s8
done("x.grp.sylow.order-60-and-168.08", "(arithmetic of line E)")
# 09: counting in the n_2 = 15 branch
assert 15 * 3 + 6 * 4 == 69 and 45 + 24 + 1 == 70 > 60
done("x.grp.sylow.order-60-and-168.09", "(arithmetic only)")
# 10: the subgroups of order 12 of A_5 are the five normalisers N(V_i), each isomorphic to A_4
assert A5.subgroups_of_order(12) == {A5.normaliser(Vi) for Vi in V}
for Hs in A5.subgroups_of_order(12):
    sub = Group([A5.els[h] for h in sorted(Hs)], mul, "H")
    assert sub.census() == A4.census() and sub.n_p(3) == 4 and sub.n_p(2) == 1
done("x.grp.sylow.order-60-and-168.10")
# 11: order 360: n_5 in {1, 6, 36}; A_6 has 144 five-cycles and 36 Sylow 5-subgroups
assert allowed(360, 5) == [1, 6, 36] and factorial(6) // 2 == 360
assert A6.census()[5] == 144 == factorial(6) // (5 * 1) and A6.n_p(5) == 36
done("x.grp.sylow.order-60-and-168.11")
# 12: kernel orders 1, 2, 2 (above); S_6 acting on cosets of the image of S_5
hS = action_hom(S5, sorted(S5.sylow(5), key=sorted), on_subgroups(S5))
img = frozenset(S6.idx[x] for x in hS)
assert len(img) == 120 and S6.gen(list(img)) == img
cosI = sorted({frozenset(S6.t[g][k] for k in img) for g in range(720)}, key=sorted)
psiS = action_hom(S6, cosI, lambda g, C: frozenset(S6.t[g][x] for x in C))
assert len(cosI) == 6 and len(set(psiS)) == 720
assert allowed(30, 5) == [1, 6] and 120 // 4 == 30 and [d for d in divisors(20) if d % 5 == 0] == [5, 10, 20]
done("x.grp.sylow.order-60-and-168.12")
# 13: B A B^-1 = A^2 (above); N(P) = <A, B> of order 21
assert len(GL.gen([iA, iB])) == 21
assert mul(mul(pB, pA), tuple(pB.index(i) for i in range(8))) == mul(pA, pA) == perm([[1, 4, 6, 5, 2, 3, 7]], 8)
done("x.grp.sylow.order-60-and-168.13")
# 14: GL_3(F_2): no element of order 14 or 21, a subgroup of order 24, none of order 56
assert 14 not in GL.census() and 21 not in GL.census()
assert not GL.subgroups_of_order(56)
done("x.grp.sylow.order-60-and-168.14")
# 15: n_3 = 28 in GL_3(F_2), each Sylow 3-subgroup in exactly two N(P_7) (above)
assert 7 * 8 == 56 and 56 // 7 == 8
done("x.grp.sylow.order-60-and-168.15")
# 16: A_6 has exactly 12 subgroups of order 60, in two classes of six; one class fixes a point
sub60 = set()
o5 = [x for x in range(360) if A6.ord[x] == 5]
o2 = [x for x in range(360) if A6.ord[x] == 2]
for x in o5:
    for y in o2:
        Hs = A6.gen([x, y], limit=60)
        if Hs is not None and len(Hs) == 60:
            sub60.add(Hs)
assert len(sub60) == 12
classes = []
for Hs in sub60:
    if not any(Hs in c for c in classes):
        classes.append({A6.conj(g, Hs) for g in range(360)})
assert sorted(len(c) for c in classes) == [6, 6]
fixers = [c for c in classes if all(any(all(A6.els[h][i] == i for h in Hs) for i in range(6)) for Hs in c)]
assert len(fixers) == 1 and K in [Hs for c in classes if c is not fixers[0] for Hs in c]
assert all(A6.normaliser(Hs) == Hs for Hs in sub60)
# (a), (b): every subgroup of order 60 is simple with the census of A_5; the point stabilisers H_i
H6 = [frozenset(g for g in range(360) if A6.els[g][i] == i) for i in range(6)]
assert all(len(Hi) == 60 for Hi in H6) and set(H6) == fixers[0]
assert all(any(A6.els[x][i] != i for x in K) for i in range(6))  # K moves every point
assert {A6.els[x][0] for x in K} == set(range(6))  # K is transitive
assert all(len([x for x in K if A6.els[x][i] == i]) == 10 for i in range(6))  # stabilisers K_i of order 10
for Hs in sub60:
    sub = Group([A6.els[h] for h in sorted(Hs)], mul, "J")
    assert sub.census() == A5.census() and sub.simple()
# (c) orbits: each J fixes a point (orbits 5 + 1) or is transitive with point stabilisers of order 10
for Hs in sub60:
    orbit_sizes = sorted(len({A6.els[h][i] for h in Hs}) for i in range(6))
    assert orbit_sizes in ([1, 5, 5, 5, 5, 5], [6] * 6)
    if orbit_sizes == [6] * 6:
        assert all(len([h for h in Hs if A6.els[h][i] == i]) == 10 for i in range(6))
# (c) in A_5 the subgroups of order 10 are the six normalisers of Sylow 5-subgroups, all conjugate
sub10 = A5.subgroups_of_order(10)
assert sub10 == {A5.normaliser(Q) for Q in Syl5} and len(sub10) == 6
assert {A5.conj(g, A5.normaliser(Syl5[0])) for g in range(60)} == sub10
# (c) tau = image of (1 2) under S_5 on the six subgroups, numbered as in the opening pair
S5syl = [S5.gen([S5.idx[perm([[0, 1, a, b, c]], 5)]]) for a, b, c in labels]
assert set(S5syl) == S5.sylow(5)
Phi = action_hom(S5, S5syl, on_subgroups(S5))
assert {Phi[S5.idx[A5.els[g]]] for g in range(60)} == set(hom6)  # restricted to A_5 the image is K
assert len(set(Phi)) == 120 and len({x[0] for x in Phi}) == 6 and 720 // 120 == 6  # transitive, index 6
tau = Phi[S5.idx[perm([[0, 1]], 5)]]
assert tau == perm([[0, 5], [1, 3], [2, 4]], 6) and sign(tau) == -1  # (1 6)(2 4)(3 5), odd
assert all(labels[tau[k]] == labels[k][::-1] for k in range(6))  # abc -> cba
assert frozenset(A6.idx[mul(mul(tau, A6.els[x]), tau)] for x in K) == K  # tau normalises K
# so the S_6-class of K is its A_6-class, and each of the twelve is A_6-conjugate to H_6 or to K
classK = {A6.conj(g, K) for g in range(360)}
classH = {A6.conj(g, H6[5]) for g in range(360)}
assert len(classK) == 6 and len(classH) == 6 and sub60 == classK | classH
Kperm = {A6.els[x] for x in K}
S6classK = {frozenset(mul(mul(s, x), tuple(s.index(i) for i in range(6))) for x in Kperm) for s in S6.els}
assert S6classK == {frozenset(A6.els[x] for x in c) for c in classK}  # S_6-class of K = its A_6-class
done("x.grp.sylow.order-60-and-168.16")
# 17: A_5 on the five cosets of a subgroup of order 12: faithful, image A_5 (asserted above)
done("x.grp.sylow.order-60-and-168.17", "(the instance A_5 only)")
# 18: in A_5 a Sylow 5-subgroup normalises no subgroup of order 3 or 4
for Q in Syl5:
    for T in A5.sylow(3) | A5.sylow(2):
        assert not all(A5.conj(x, T) == T for x in Q)
assert 15 > 10 and 20 > 10 and 10 % 3 and 10 % 4
done("x.grp.sylow.order-60-and-168.18")
