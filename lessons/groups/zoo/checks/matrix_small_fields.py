"""Checks of the concrete claims in 13-matrix-groups-over-small-fields.md.

Run from the cluster directory: python3 checks/matrix_small_fields.py

Needs sympy (pip install sympy), for one coset enumeration.

Conventions. A matrix is a tuple of rows with entries reduced modulo p. Matrices act on column
vectors. An element of PSL_2(F_7) is stored as the lexicographically smaller of A and -A.
Permutations of {0, ..., n-1} are tuples with p[i] the image of i (the lesson numbers lines and
points from 1); products are right to left as in the lesson: mulp(s, t)(i) = s(t(i)).
Finite groups are handled through a multiplication table on indices, so that subgroup searches
are fast.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product

from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.free_groups import free_group
from math import factorial, gcd



def done(unit):
    print("ok", unit)


# --- matrices -------------------------------------------------------------------------------

def mm(A, B, p):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)) for i in range(n))


def mv(A, v, p):
    return tuple(sum(A[i][k] * v[k] for k in range(len(v))) % p for i in range(len(A)))


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def det(A, p):
    if len(A) == 2:
        return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p
    (a, b, c), (d, e, f), (g, h, i) = A
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % p


def tr(A, p):
    return sum(A[i][i] for i in range(len(A))) % p


def neg(A, p):
    return tuple(tuple((-x) % p for x in row) for row in A)


def scal(x, n, p):
    return tuple(tuple(x % p if i == j else 0 for j in range(n)) for i in range(n))


def madd(A, B, p):
    return tuple(tuple((x + y) % p for x, y in zip(r, s)) for r, s in zip(A, B))


def M2(a, b, c, d, p):
    return ((a % p, b % p), (c % p, d % p))


def all_mats(n, p):
    return [tuple(tuple(e[n * i:n * i + n]) for i in range(n)) for e in product(range(p), repeat=n * n)]


def gl(n, p):
    return [A for A in all_mats(n, p) if det(A, p)]


def mpow(A, k, p):
    out = ident(len(A))
    for _ in range(k):
        out = mm(out, A, p)
    return out


def morder(A, p):
    k, B, I = 1, A, ident(len(A))
    while B != I:
        B, k = mm(B, A, p), k + 1
    return k


def charpoly(A, p):
    """(s, d): the characteristic polynomial is x^2 - s x + d."""
    return (tr(A, p), det(A, p))


# --- finite groups by multiplication table ------------------------------------------------------

class Grp:
    def __init__(self, elements, mul, e):
        self.el = list(elements)
        self.ix = {x: i for i, x in enumerate(self.el)}
        n = len(self.el)
        self.t = [[self.ix[mul(x, y)] for y in self.el] for x in self.el]
        self.e = self.ix[e]
        self.inv = [next(j for j in range(n) if self.t[i][j] == self.e) for i in range(n)]
        self.n = n

    def order(self, i):
        k, j = 1, i
        while j != self.e:
            j, k = self.t[j][i], k + 1
        return k

    def closure(self, gens):
        S, fr = {self.e}, [self.e]
        while fr:
            x = fr.pop()
            for g in gens:
                y = self.t[x][g]
                if y not in S:
                    S.add(y)
                    fr.append(y)
        return frozenset(S)

    def conj(self, g, x):
        return self.t[self.t[g][x]][self.inv[g]]

    def classes(self):
        seen, out = set(), []
        for x in range(self.n):
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in range(self.n))
                seen |= c
                out.append(c)
        return out

    def centre(self):
        return frozenset(x for x in range(self.n) if all(self.t[x][g] == self.t[g][x] for g in range(self.n)))

    def subgroups(self):
        """All subgroups, by joining cyclic subgroups until nothing new appears."""
        cyc = {}
        for x in range(self.n):
            cyc.setdefault(self.closure([x]), x)
        subs = {H: [g] for H, g in cyc.items()}
        frontier = list(subs)
        while frontier:
            new = []
            for H in frontier:
                for C, g in cyc.items():
                    if not C <= H:
                        K = self.closure(subs[H] + [g])
                        if K not in subs:
                            subs[K] = subs[H] + [g]
                            new.append(K)
            frontier = new
        return list(subs)

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in range(self.n) for h in H)

    def derived(self):
        comms = {self.t[self.t[x][y]][self.t[self.inv[x]][self.inv[y]]] for x in range(self.n) for y in range(self.n)}
        return self.closure(list(comms))

    def order_counts(self, S=None):
        S = range(self.n) if S is None else S
        return dict(sorted(Counter(self.order(x) for x in S).items()))


def mulp(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def perm_from_cycles(cycles, n):
    out = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            out[a] = b
    return tuple(out)


def cycle_type(s):
    seen, out = set(), []
    for i in range(len(s)):
        if i not in seen:
            k, j = 0, i
            while j not in seen:
                seen.add(j)
                j, k = s[j], k + 1
            out.append(k)
    return tuple(sorted(out, reverse=True))


def sign(s):
    return (-1) ** sum(k - 1 for k in cycle_type(s))


# =============================================================================================
# The groups over F_3
# =============================================================================================
p3 = 3
I2 = ident(2)
GL23 = gl(2, 3)
SL23 = [A for A in GL23 if det(A, 3) == 1]
G = Grp(GL23, lambda x, y: mm(x, y, 3), I2)
SLi = frozenset(G.ix[A] for A in SL23)
mI = neg(I2, 3)
u = M2(1, 1, 0, 1, 3)
a = M2(0, 1, -1, 0, 3)
b = M2(1, 1, 1, -1, 3)
c = M2(1, -1, -1, -1, 3)
r = M2(0, 1, -1, -1, 3)
d = M2(1, 0, 0, -1, 3)
h = M2(0, 1, 1, 1, 3)
inv3 = lambda A: G.el[G.inv[G.ix[A]]]
ui = inv3(u)
Qset = {I2, mI, a, neg(a, 3), b, neg(b, 3), c, neg(c, 3)}
Qi = frozenset(G.ix[A] for A in Qset)
lines = [(1, 0), (0, 1), (1, 1), (1, 2)]


def line_of(v, p=3):
    for k, L in enumerate(lines):
        if any(tuple(x * s % p for x in L) == v for s in (1, 2)):
            return k
    raise ValueError(v)


def pi(A):
    return tuple(line_of(mv(A, L, 3)) for L in lines)


S4 = sorted(permutations(range(4)))
S4g = Grp(S4, mulp, (0, 1, 2, 3))

# --- grp.zoo.pair-four-lines-and-seven-vectors ----------------------------------------------
assert len([v for v in product(range(3), repeat=2) if v != (0, 0)]) == 8 and len(lines) == 4
assert len({frozenset(tuple(x * s % 3 for x in L) for s in (1, 2)) for L in lines}) == 4
assert {A for A in GL23 if pi(A) == (0, 1, 2, 3)} == {I2, mI}
assert pi(u) == (0, 2, 3, 1)                     # L1 fixed, L2 -> L3 -> L4 -> L2
assert mv(u, (1, 1), 3) == (2, 1) == tuple(2 * x % 3 for x in (1, 2)) and mv(u, (1, 2), 3) == (0, 2)
GL32 = gl(3, 2)
I3 = ident(3)
V7 = [v for v in product(range(2), repeat=3) if any(v)]
assert len(V7) == 7 and len(GL32) == 168 == 7 * 6 * 4
assert [A for A in GL32 if all(mv(A, v, 2) == v for v in V7)] == [I3]
vperm = lambda A: tuple(V7.index(mv(A, v, 2)) for v in V7)
assert len({vperm(A) for A in GL32}) == 168 and 168 < factorial(7)
triples = {frozenset({v, w, tuple((x + y) % 2 for x, y in zip(v, w))}) for v in V7 for w in V7 if v != w}
assert len(triples) == 7
assert all({frozenset(mv(A, x, 2) for x in T) for T in triples} == triples for A in GL32)
# column-by-column count: 7, then 6 outside the line of the first, then 4 outside their plane
assert len([A for A in GL32 if (A[0][0], A[1][0], A[2][0]) == (1, 0, 0)]) == 168 // 7
done("grp.zoo.pair-four-lines-and-seven-vectors")

# --- grp.zoo.sl2-f3, grp.zoo.gl2-f3 -----------------------------------------------------------
assert len(GL23) == 48 == (9 - 1) * (9 - 3) and len(SL23) == 24
assert {det(A, 3) for A in GL23} == {1, 2}
assert mm(a, b, 3) == c and all(det(A, 3) == 1 for A in (u, a, b, c, r))
assert len(Qset) == 8 and G.is_normal(SLi)
assert all(pi(mm(A, B, 3)) == mulp(pi(A), pi(B)) for A in GL23 for B in GL23)
done("grp.zoo.sl2-f3")
assert det(d, 3) == 2 and det(h, 3) == 2
done("grp.zoo.gl2-f3")

# --- grp.zoo.psl2-f7 -------------------------------------------------------------------------
p7 = 7
SL27 = [A for A in all_mats(2, 7) if det(A, 7) == 1]
assert len(SL27) == 336 == (49 - 1) * (49 - 7) // 6
cent27 = [A for A in SL27 if all(mm(A, B, 7) == mm(B, A, 7) for B in SL27[::7] + [M2(1, 1, 0, 1, 7), M2(1, 0, 1, 1, 7)])]
assert sorted(cent27) == sorted([ident(2), neg(ident(2), 7)])
key = lambda A: min(A, neg(A, 7))
PSLel = sorted({key(A) for A in SL27})
assert len(PSLel) == 168
P = Grp(PSLel, lambda x, y: key(mm(x, y, 7)), key(ident(2)))
t = P.ix[key(M2(1, 1, 0, 1, 7))]
m = P.ix[key(M2(3, 0, 0, 5, 7))]
w = P.ix[key(M2(0, -1, 1, 0, 7))]
assert det(M2(3, 0, 0, 5, 7), 7) == 1 and det(M2(0, -1, 1, 0, 7), 7) == 1
done("grp.zoo.psl2-f7")

# --- grp.zoo.two-by-two-normal-form (instances p = 3, 5 for parts 1 and 2; p = 3, 5, 7 for part 3) ---
for p in (3, 5):
    allm = all_mats(2, p)
    scalars = {scal(x, 2, p) for x in range(p)}
    for g in allm:
        if g in scalars:
            continue
        s, dd = charpoly(g, p)
        assert any(det(((v[0], mv(g, v, p)[0]), (v[1], mv(g, v, p)[1])), p) for v in product(range(p), repeat=2))
        comm = {B for B in allm if mm(B, g, p) == mm(g, B, p)}
        span = {madd(scal(al, 2, p), tuple(tuple(be * x % p for x in row) for row in g), p)
                for al in range(p) for be in range(p)}
        assert comm == span and len(span) == p * p
    Gp = gl(2, p)
    Gpg = Grp(Gp, lambda x, y, p=p: mm(x, y, p), I2)
    for cl in Gpg.classes():
        mats = [Gpg.el[i] for i in cl]
        if len(mats) > 1:
            assert len({charpoly(A, p) for A in mats}) == 1
    nonscalar_cp = Counter(charpoly(A, p) for A in Gp if A not in scalars)
    assert len(nonscalar_cp) == len([cl for cl in Gpg.classes() if len(cl) > 1])
for p in (3, 5, 7):
    for g in all_mats(2, p)[::3]:
        s, dd = charpoly(g, p)
        for al, be in product(range(p), repeat=2):
            X = madd(scal(al, 2, p), tuple(tuple(be * x % p for x in row) for row in g), p)
            assert det(X, p) == (al * al + s * al * be + dd * be * be) % p
print("ok grp.zoo.two-by-two-normal-form (instances p = 3, 5, and the determinant formula for p = 7)")

# --- grp.zoo.sl2-trace-count (instances p = 3, 5, 7, 11) -------------------------------------
for p in (3, 5, 7, 11):
    cnt = Counter(tr(A, p) for A in all_mats(2, p) if det(A, p) == 1)
    for s in range(p):
        roots = len([x for x in range(p) if (x * x - s * x + 1) % p == 0])
        assert cnt[s] == p * p - p + roots * p
print("ok grp.zoo.sl2-trace-count (instances p = 3, 5, 7, 11)")

# --- grp.zoo.sl2-f3-data-sheet and its proof ---------------------------------------------------
S = Grp(SL23, lambda x, y: mm(x, y, 3), I2)
sx = lambda A: S.ix[A]
byt = {s: [A for A in SL23 if tr(A, 3) == s] for s in range(3)}
assert set(byt[0]) == Qset - {I2, mI} and all(morder(A, 3) == 4 for A in byt[0])
assert I2 in byt[2] and len(byt[2]) == 9 and all(morder(A, 3) == 3 for A in byt[2] if A != I2)
assert mI in byt[1] and len(byt[1]) == 9 and all(morder(A, 3) == 6 for A in byt[1] if A != mI)
assert set(byt[1]) == {neg(A, 3) for A in byt[2]}
assert S.order_counts() == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
clsS = S.classes()
assert sorted(len(cl) for cl in clsS) == [1, 1, 4, 4, 4, 4, 6] and sum(len(cl) for cl in clsS) == 24
clu = next(cl for cl in clsS if sx(u) in cl)
assert {S.el[i] for i in clu} == {u, M2(1, 0, -1, 1, 3), r, M2(-1, 1, -1, 0, 3)}
clui = next(cl for cl in clsS if sx(ui) in cl)
assert clui != clu and {S.inv[i] for i in clu} == set(clui)
assert {frozenset(sx(neg(S.el[i], 3)) for i in clu), frozenset(sx(neg(S.el[i], 3)) for i in clui)} <= set(clsS)
assert frozenset(sx(A) for A in byt[0]) in clsS
assert {S.el[i] for i in S.centre()} == {I2, mI}
# the conjugators named in the proof
assert mm(mm(a, u, 3), inv3(a), 3) == M2(1, 0, -1, 1, 3)
assert mm(mm(M2(1, 0, 1, 1, 3), u, 3), inv3(M2(1, 0, 1, 1, 3)), 3) == r
k3 = mm(ui, a, 3)
assert mm(mm(k3, u, 3), inv3(k3), 3) == M2(-1, 1, -1, 0, 3)
# centraliser counts by trace: pairs with al^2 + s al be + be^2 = 1
pairs = lambda s, p: len([1 for al, be in product(range(p), repeat=2) if (al * al + s * al * be + be * be) % p == 1])
assert (pairs(0, 3), pairs(2, 3), pairs(1, 3)) == (4, 6, 6)
for A in SL23:
    if A not in (I2, mI):
        assert len([B for B in SL23 if mm(A, B, 3) == mm(B, A, 3)]) == pairs(tr(A, 3), 3)
# u and u^{-1} are not conjugate: k N = -N k forces gamma = 0, eps = -alpha, det = -alpha^2
assert not [k for k in SL23 if mm(mm(k, u, 3), inv3(k), 3) == ui]
assert not [x for x in range(3) if (x * x) % 3 == 2]
# subgroups
subsS = S.subgroups()
assert len(subsS) == 15
assert dict(sorted(Counter(len(H) for H in subsS).items())) == {1: 1, 2: 1, 3: 4, 4: 3, 6: 4, 8: 1, 24: 1}
for H in subsS:
    els = {S.el[i] for i in H}
    if len(H) == 3:
        x = next(A for A in els if A != I2)
        assert els == {I2, x, inv3(x)}
    if len(H) == 4:
        assert els in ({I2, mI, a, neg(a, 3)}, {I2, mI, b, neg(b, 3)}, {I2, mI, c, neg(c, 3)})
    if len(H) == 6:
        x = next(A for A in els if morder(A, 3) == 3)
        assert els == {I2, mI, x, inv3(x), neg(x, 3), neg(inv3(x), 3)} and any(S.order(i) == 6 for i in H)
    if len(H) == 8:
        assert els == Qset
assert not [H for H in subsS if len(H) == 12]
normS = [H for H in subsS if S.is_normal(H)]
assert sorted({frozenset(S.el[i] for i in H) for H in normS}, key=len) == \
    [frozenset({I2}), frozenset({I2, mI}), frozenset(Qset), frozenset(SL23)]
for H in subsS:
    if len(H) in (3, 4, 6):
        x = next(i for i in H if S.order(i) == len(H) or (len(H) == 6 and S.order(i) == 3))
        assert len(next(cl for cl in clsS if x in cl)) >= 4 and len([i for i in H if S.order(i) == S.order(x)]) <= 2
der = S.derived()
assert {S.el[i] for i in der} == Qset
# central quotient: pi maps SL onto A_4 with kernel {I, -I}
A4 = {s for s in S4 if sign(s) == 1}
assert {pi(A) for A in SL23} == A4 and len(A4) == 12
assert {A for A in SL23 if pi(A) == (0, 1, 2, 3)} == {I2, mI}
done("grp.zoo.sl2-f3-data-sheet")
done("grp.zoo.sl2-f3-data-sheet.proof-sort-by-trace")

# --- grp.zoo.sl2-f3-quaternion-subgroup and Proof A ---------------------------------------------
assert {A for A in SL23 if mpow(A, 4, 3) == I2} == Qset
assert mm(a, a, 3) == mI == mm(b, b, 3) and mm(b, a, 3) == neg(c, 3)
assert mm(mm(b, a, 3), inv3(b), 3) == inv3(a) == neg(a, 3)
Qcl = S.closure([sx(a), sx(b)])
assert {S.el[i] for i in Qcl} == Qset
# Q is Q_8: the map A^i B^j -> a^i b^j from the presentation of Q_8 is a bijection respecting products
q8_words = [(i, j) for i in range(4) for j in range(2)]
img = {(i, j): mm(mpow(a, i, 3), mpow(b, j, 3), 3) for i, j in q8_words}
assert len(set(img.values())) == 8


def q8_mul(x, y):          # in <A, B | A^4, A^2 = B^2, B A B^-1 = A^-1>: B^j A^k = A^((-1)^j k) B^j
    (i, j), (k, l) = x, y
    i2 = (i + (k if j == 0 else -k)) % 4
    j2 = j + l
    if j2 == 2:
        i2, j2 = (i2 + 2) % 4, 0
    return (i2, j2)


assert all(img[q8_mul(x, y)] == mm(img[x], img[y], 3) for x in q8_words for y in q8_words)
assert [H for H in subsS if len(H) == 8] == [frozenset(sx(A) for A in Qset)] and S.is_normal(Qcl)
assert len(SL23) // len(Qset) == 3
done("grp.zoo.sl2-f3-quaternion-subgroup")
done("grp.zoo.sl2-f3-quaternion-subgroup.proof-elements-of-order-four-close-up")

# --- grp.zoo.sl2-f3-not-s4 and its proof ----------------------------------------------------------
assert S.order_counts().get(2) == 1 and S4g.order_counts()[2] == 9 == 6 + 3
assert len(S.centre()) == 2 and len(S4g.centre()) == 1
s4subs = S4g.subgroups()
assert len([H for H in s4subs if len(H) == 3]) == 4 == len([H for H in subsS if len(H) == 3])
done("grp.zoo.sl2-f3-not-s4")
done("grp.zoo.sl2-f3-not-s4.proof-count-involutions")

# --- grp.zoo.sl2-f3-no-subgroup-of-order-12, Proof A ------------------------------------------
squares = {mm(A, A, 3) for A in SL23}
assert {A for A in SL23 if morder(A, 3) == 3} <= squares and mI in squares
assert {neg(A, 3) for A in SL23 if morder(A, 3) == 3} == {A for A in SL23 if morder(A, 3) == 6}
assert 1 + 1 + 8 + 8 == 18 > 12
A4g = Grp(sorted(A4), mulp, (0, 1, 2, 3))
assert not [H for H in A4g.subgroups() if len(H) == 6]
done("grp.zoo.sl2-f3-no-subgroup-of-order-12")
done("grp.zoo.sl2-f3-no-subgroup-of-order-12.proof-index-two-would-hold-all-elements-of-order-three")

# --- grp.zoo.gl2-f3-acts-on-four-lines and its proof ------------------------------------------
assert {pi(A) for A in GL23} == set(S4)
assert {A for A in GL23 if pi(A) == (0, 1, 2, 3)} == {I2, mI}
V = {s for s in S4 if cycle_type(s) in ((1, 1, 1, 1), (2, 2))}
assert {pi(A) for A in Qset} == V and S4g.is_normal(frozenset(S4g.ix[s] for s in V))
assert {pi(A) for A in SL23} == A4
# Q is normal in GL_2(F_3): the elements of SL_2(F_3) of order dividing 4, a set conjugation preserves
assert Qset == {A for A in SL23 if mpow(A, 4, 3) == I2} and G.is_normal(Qi)
assert all(det(mm(mm(g_, A, 3), inv3(g_), 3), 3) == det(A, 3) for g_ in GL23 for A in Qset)
done("grp.zoo.gl2-f3-acts-on-four-lines")
done("grp.zoo.gl2-f3-acts-on-four-lines.proof-kernel-is-the-scalars")

# --- grp.zoo.gl2-f3-data-sheet and its proof ---------------------------------------------------
clsG = G.classes()
assert sorted(len(cl) for cl in clsG) == [1, 1, 6, 6, 6, 8, 8, 12] and sum(len(cl) for cl in clsG) == 48
hi = inv3(h)
table = [(I2, (2, 1), 1, 1, 1, (1, 1, 1, 1)), (mI, (1, 1), 1, 2, 1, (1, 1, 1, 1)),
         (d, (0, 2), 12, 2, 2, (2, 1, 1)), (u, (2, 1), 8, 3, 1, (3, 1)), (neg(u, 3), (1, 1), 8, 6, 1, (3, 1)),
         (a, (0, 1), 6, 4, 1, (2, 2)), (h, (1, 2), 6, 8, 2, (4,)), (hi, (2, 2), 6, 8, 2, (4,))]
# characteristic polynomial x^2 - s x + det: (2, 1) is x^2 + x + 1 = (x - 1)^2, (1, 1) is (x + 1)^2,
# (0, 2) is x^2 - 1, (0, 1) is x^2 + 1, (1, 2) is x^2 - x - 1, (2, 2) is x^2 + x - 1
for A, cp, size, order, dt, ct in table:
    cl = next(cl for cl in clsG if G.ix[A] in cl)
    assert charpoly(A, 3) == cp and len(cl) == size and morder(A, 3) == order and det(A, 3) == dt
    assert {cycle_type(pi(G.el[i])) for i in cl} == {ct}
    if A not in (I2, mI):
        assert {G.el[i] for i in cl} == {B for B in GL23 if charpoly(B, 3) == cp and B not in (I2, mI)}
assert len({G.ix[A] for A, *_ in table}) == 8 and len({next(cl for cl in clsG if G.ix[A] in cl) for A, *_ in table}) == 8
assert G.order_counts() == {1: 1, 2: 13, 3: 8, 4: 6, 6: 8, 8: 12}
assert {G.el[i] for i in G.centre()} == {I2, mI}
assert {G.el[i] for i in G.derived()} == set(SL23)
# the proof: irreducibility of x^2 + 1, x^2 - x - 1, x^2 + x - 1 and the unit counts 8, 4, 6
for s_, d_ in ((0, 1), (1, 2), (2, 2)):
    assert not [x for x in range(3) if (x * x - s_ * x + d_) % 3 == 0]
units = lambda s_, d_: len([1 for al, be in product(range(3), repeat=2) if (al * al + s_ * al * be + d_ * be * be) % 3])
assert [units(*cp) for cp in ((0, 1), (1, 2), (2, 2), (0, 2), (2, 1), (1, 1))] == [8, 8, 8, 4, 6, 6]
# g^{-1} = (det g)^{-1} ((tr g) I - g) for 2 x 2 matrices
assert all(inv3(A) == tuple(tuple(pow(det(A, 3), -1, 3) * x % 3 for x in row)
                            for row in madd(scal(tr(A, 3), 2, 3), neg(A, 3), 3)) for A in GL23)
assert mpow(h, 4, 3) == mI and mpow(hi, 4, 3) == mI
assert pi(d) == (0, 1, 3, 2) and pi(a) == (1, 0, 3, 2) and pi(h) == (1, 2, 3, 0)
# two-to-one onto the cycle types
for ct, n_src, n_img in (((2, 1, 1), 12, 6), ((4,), 12, 6), ((2, 2), 6, 3), ((3, 1), 16, 8)):
    src = [A for A in GL23 if cycle_type(pi(A)) == ct]
    assert len(src) == n_src and len({pi(A) for A in src}) == n_img
# normal subgroups and all subgroups
subsG = G.subgroups()
assert len(subsG) == 55
assert dict(sorted(Counter(len(H) for H in subsG).items())) == \
    {1: 1, 2: 13, 3: 4, 4: 9, 6: 12, 8: 7, 12: 4, 16: 3, 24: 1, 48: 1}
normG = [frozenset(G.el[i] for i in H) for H in subsG if G.is_normal(H)]
assert sorted(normG, key=len) == [frozenset({I2}), frozenset({I2, mI}), frozenset(Qset), frozenset(SL23), frozenset(GL23)]
iM = G.ix[mI]
with_m = [H for H in subsG if iM in H]
without = [H for H in subsG if iM not in H]
assert len(with_m) == 30 == len(s4subs) and len(without) == 25
assert dict(sorted(Counter(len(H) for H in without).items())) == {1: 1, 2: 12, 3: 4, 6: 8}
assert sorted(Counter(len(H) for H in with_m).values()) == sorted(Counter(2 * len(K) for K in s4subs).values())
assert {frozenset(S4g.ix[pi(G.el[i])] for i in H) for H in with_m} == set(s4subs)
# every element of order 4, 6 or 8 has a power equal to -I
assert all(mI in {mpow(A, k, 3) for k in range(1, 9)} for A in GL23 if morder(A, 3) in (4, 6, 8))
# two distinct commuting elements of the class of d: y = -x
cld = [A for A in GL23 if charpoly(A, 3) == (0, 2)]
assert all(y == neg(x, 3) for x in cld for y in cld if x != y and mm(x, y, 3) == mm(y, x, 3))
# subgroups of S_4 made of e, transpositions and 3-cycles, with no two commuting transpositions
good = [K for K in s4subs
        if all(cycle_type(S4g.el[i]) in ((1, 1, 1, 1), (2, 1, 1), (3, 1)) for i in K)
        and not [(x, y) for x in K for y in K if x != y and cycle_type(S4g.el[x]) == (2, 1, 1)
                 and cycle_type(S4g.el[y]) == (2, 1, 1) and S4g.t[x][y] == S4g.t[y][x]]]
assert sorted(len(K) for K in good) == [1] + [2] * 6 + [3] * 4 + [6] * 4
assert Counter(frozenset(S4g.ix[pi(G.el[i])] for i in H) for H in without) == \
    Counter({K: (1 if len(K) == 1 else 2 if len(K) in (2, 6) else 1) for K in good})
# the S_3 case: both <v, x1> and <v, -x1> have order 6 and avoid -I
for K in good:
    if len(K) == 6:
        pre = [A for A in GL23 if S4g.ix[pi(A)] in K]
        v_ = next(A for A in pre if morder(A, 3) == 3)
        x1 = next(A for A in pre if charpoly(A, 3) == (0, 2))
        for xx in (x1, neg(x1, 3)):
            H = G.closure([G.ix[v_], G.ix[xx]])
            assert len(H) == 6 and iM not in H
done("grp.zoo.gl2-f3-data-sheet")
done("grp.zoo.gl2-f3-data-sheet.proof-normal-forms-and-the-map-to-s4")

# --- grp.zoo.gl2-f3-not-a-direct-product and its proof -------------------------------------------
C2 = (0, 1)
SLxC2 = Grp([(A, z) for A in SL23 for z in C2], lambda x, y: (mm(x[0], y[0], 3), (x[1] + y[1]) % 2), (I2, 0))
S4xC2 = Grp([(s, z) for s in S4 for z in C2], lambda x, y: (mulp(x[0], y[0]), (x[1] + y[1]) % 2), ((0, 1, 2, 3), 0))
assert len(SLxC2.centre()) == 4 and len(G.centre()) == 2 and len(S4xC2.centre()) == 2
assert 8 not in SLxC2.order_counts() and 8 not in S4xC2.order_counts() and G.order_counts()[8] == 12
assert set(SLxC2.order_counts()) == {1, 2, 3, 4, 6} and set(S4xC2.order_counts()) == {1, 2, 3, 4, 6}
done("grp.zoo.gl2-f3-not-a-direct-product")
done("grp.zoo.gl2-f3-not-a-direct-product.proof-centre-and-elements-of-order-eight")

# =============================================================================================
# PSL_2(F_7)
# =============================================================================================
sq7 = {x * x % 7 for x in range(7)}
assert sq7 == {0, 1, 2, 4}
I27 = ident(2)
mI7 = neg(I27, 7)
# trace counts and roots
cnt7 = Counter(tr(A, 7) for A in SL27)
assert [cnt7[s] for s in range(7)] == [42, 56, 49, 42, 42, 49, 56]
assert [((s * s - 4) % 7) for s in range(7)] == [3, 4, 0, 5, 5, 0, 4]
# centraliser pair counts and the substitution sigma = 2 alpha + s beta
assert [pairs(s, 7) for s in range(7)] == [8, 6, 14, 8, 8, 14, 6]
for s in range(7):
    assert pairs(s, 7) == len([1 for sg, be in product(range(7), repeat=2) if (sg * sg - (s * s - 4) * be * be) % 7 == 4])
for A in SL27[::5]:
    if A not in (I27, mI7):
        assert len([B for B in SL27 if mm(A, B, 7) == mm(B, A, 7)]) == pairs(tr(A, 7), 7)
SLg7 = Grp(SL27, lambda x, y: mm(x, y, 7), I27)
cls7 = SLg7.classes()
assert len(cls7) == 11
assert sorted((tr(SLg7.el[next(iter(cl))], 7), len(cl)) for cl in cls7) == \
    sorted([(2, 1), (5, 1), (0, 42), (1, 56), (6, 56), (3, 42), (4, 42), (2, 24), (2, 24), (5, 24), (5, 24)])
# orders in SL_2(F_7) by trace
for A in SL27:
    s = tr(A, 7)
    if s == 0:
        assert mm(A, A, 7) == mI7
    if s == 1:
        assert mpow(A, 3, 7) == mI7
    if s == 6:
        assert mpow(A, 3, 7) == I27
    if s in (3, 4):
        assert mpow(A, 4, 7) == mI7 and mm(A, A, 7) not in (I27, mI7)
    if s == 2 and A != I27:
        N = madd(A, mI7, 7)
        assert mm(N, N, 7) == ((0, 0), (0, 0)) and morder(A, 7) == 7
# classes of PSL_2(F_7)
clsP = P.classes()
assert sorted(len(cl) for cl in clsP) == [1, 21, 24, 24, 42, 56]
reps = [(key(I27), 1, 1), (P.el[w], 21, 2), (key(M2(0, 1, -1, 1, 7)), 56, 3), (key(M2(0, 1, -1, 3, 7)), 42, 4),
        (P.el[t], 24, 7), (P.el[P.inv[t]], 24, 7)]
for A, size, order in reps:
    cl = next(cl for cl in clsP if P.ix[A] in cl)
    assert len(cl) == size and P.order(P.ix[A]) == order
    assert {tr(P.el[i], 7) in (tr(A, 7), (-tr(A, 7)) % 7) for i in cl} == {True}
clt = next(cl for cl in clsP if t in cl)
assert P.inv[t] not in clt
tk = [t]
for _ in range(5):
    tk.append(P.t[tk[-1]][t])
assert [k for k in range(1, 7) if tk[k - 1] in clt] == [1, 2, 4]
assert P.order_counts() == {1: 1, 2: 21, 3: 56, 4: 42, 7: 48} and sum(len(cl) for cl in clsP) == 168
# conjugating by diag(lambda, lambda^-1) gives t^(lambda^2)
for lam in range(1, 7):
    D = M2(lam, 0, 0, pow(lam, -1, 7), 7)
    assert mm(mm(D, M2(1, 1, 0, 1, 7), 7), M2(pow(lam, -1, 7), 0, 0, lam, 7), 7) == M2(1, lam * lam, 0, 1, 7)
# simplicity by sums
sizes = [21, 56, 42, 24, 24]
sums = {1 + sum(cmb) for k in range(1, 6) for cmb in combinations(sizes, k)}
assert [n for n in sums if 168 % n == 0] == [168]
assert sorted({sum(cmb) for k in range(1, 5) for cmb in combinations([21, 42, 24, 24], k)}) == \
    [21, 24, 42, 45, 48, 63, 66, 69, 87, 90, 111]
assert [n for n in range(22, 168) if 168 % n == 0] == [24, 28, 42, 56, 84]
done("grp.zoo.psl2-f7-classes-and-simplicity")
done("grp.zoo.psl2-f7-classes-and-simplicity.proof-class-sizes-and-lagrange")

# --- grp.zoo.psl2-f7-presentation and its proof ----------------------------------------------
Pm = lambda *xs: reduce(lambda x, y: P.t[x][y], xs)
Ppow = lambda x, k: P.e if k == 0 else Pm(*([x] * k))
e = P.e
assert Ppow(t, 7) == e and Ppow(m, 3) == e and Pm(m, t, P.inv[m]) == Ppow(t, 2)
assert Ppow(w, 2) == e and Ppow(Pm(w, m), 2) == e and Ppow(Pm(t, w), 3) == e
assert mpow(M2(1, 1, 0, 1, 7), 7, 7) == I27 and mpow(M2(3, 0, 0, 5, 7), 3, 7) == mI7
assert mm(M2(0, -1, 1, 0, 7), M2(3, 0, 0, 5, 7), 7) == M2(0, -5, 3, 0, 7)
assert mpow(mm(M2(1, 1, 0, 1, 7), M2(0, -1, 1, 0, 7), 7), 3, 7) == mI7
for x in range(7):
    W_ = M2(0, -1, 1, 0, 7)
    assert mm(mm(W_, M2(1, -x, 0, 1, 7), 7), M2(0, 1, -1, 0, 7), 7) == M2(1, 0, x, 1, 7)
assert len(P.closure([t, w])) == 168
# rewriting identities used in the proof
assert Pm(w, t, w) == Pm(P.inv[t], w, P.inv[t]) and Pm(w, P.inv[t], w) == Pm(t, w, t)
assert Pm(P.inv[m], t, m) == Ppow(t, 4)
for j in range(3):
    assert Pm(w, Ppow(m, j), w) == Ppow(m, (-j) % 3)
    for k in range(7):
        assert Pm(w, Ppow(t, k), Ppow(m, j)) == Pm(Ppow(m, (-j) % 3), w, Ppow(t, (4 ** j * k) % 7))
for j in (1, 2):
    for sg in (1, -1):
        assert Ppow(t, (sg * 2 ** j) % 7) == Pm(Ppow(m, j), Ppow(t, sg % 7), Ppow(m, (-j) % 3))
words = [(i, j, None) for i in range(7) for j in range(3)] + [(i, j, k) for i in range(7) for j in range(3) for k in range(7)]
val = lambda wd: Pm(Ppow(t, wd[0]), Ppow(m, wd[1])) if wd[2] is None else Pm(Ppow(t, wd[0]), Ppow(m, wd[1]), w, Ppow(t, wd[2]))
assert len(words) == 168 and len({val(wd) for wd in words}) == 168
# the upper bound |P| <= 168 from the relations alone, by coset enumeration (sympy)
Fr, xg, yg, zg = free_group("x y z")
Ppres = FpGroup(Fr, [xg ** 7, yg ** 3, yg * xg * yg ** -1 * xg ** -2, zg ** 2, (zg * yg) ** 2, (xg * zg) ** 3])
assert Ppres.order() == 168
done("grp.zoo.psl2-f7-presentation")
done("grp.zoo.psl2-f7-presentation.proof-normal-form-and-count")

# --- grp.zoo.psl2-f7-fano-model and its proof ----------------------------------------------------
T = ((0, 0, 1), (1, 0, 1), (0, 1, 0))
M = ((1, 0, 0), (0, 0, 1), (0, 1, 1))
W = ((1, 0, 0), (0, 0, 1), (0, 1, 0))
E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
col = lambda A, j: tuple(A[i][j] for i in range(3))
assert [col(T, j) for j in range(3)] == [(0, 1, 0), (0, 0, 1), (1, 1, 0)]
assert [col(M, j) for j in range(3)] == [(1, 0, 0), (0, 0, 1), (0, 1, 1)]
assert [col(W, j) for j in range(3)] == [(1, 0, 0), (0, 0, 1), (0, 1, 0)]
mul2 = lambda *xs: reduce(lambda x, y: mm(x, y, 2), xs)
Minv = next(B for B in GL32 if mm(M, B, 2) == I3)
assert mpow(T, 3, 2) == madd(T, I3, 2) and mpow(T, 7, 2) == I3 and T != I3
assert mpow(M, 3, 2) == I3 and mul2(M, T, Minv) == mpow(T, 2, 2) and mm(W, W, 2) == I3
assert mpow(mm(W, M, 2), 2, 2) == I3 and mpow(mm(T, W, 2), 3, 2) == I3
assert [mv(mm(T, W, 2), v, 2) for v in E3] == [(0, 1, 0), (1, 1, 0), (0, 0, 1)]
assert [mv(mm(W, M, 2), v, 2) for v in E3] == [(1, 0, 0), (0, 1, 0), (0, 1, 1)]
assert [Wc for Wc in GL32 if mm(Wc, Wc, 2) == I3 and mpow(mm(Wc, M, 2), 2, 2) == I3
        and mpow(mm(T, Wc, 2), 3, 2) == I3] == [W]
# T is multiplication by alpha and M is squaring in F_8 = F_2[alpha]/(alpha^3 + alpha + 1), basis 1, alpha, alpha^2


def f8mul(x, y):
    prod = [0] * 5
    for i in range(3):
        for j in range(3):
            prod[i + j] ^= x[i] & y[j]
    for k in (4, 3):                     # alpha^3 = alpha + 1
        if prod[k]:
            prod[k] = 0
            prod[k - 3] ^= 1
            prod[k - 2] ^= 1
    return tuple(prod[:3])


alpha = (0, 1, 0)
for v in product(range(2), repeat=3):
    assert mv(T, v, 2) == f8mul(alpha, v) and mv(M, v, 2) == f8mul(v, v)
assert len({mul2(mpow(T, i, 2), mpow(M, j, 2)) for i in range(7) for j in range(3)}) == 21
# the homomorphism through normal forms
Lg = Grp(GL32, lambda x, y: mm(x, y, 2), I3)
gT, gM, gW = Lg.ix[T], Lg.ix[M], Lg.ix[W]
Lm = lambda *xs: reduce(lambda x, y: Lg.t[x][y], xs)
Lpow = lambda x, k: Lg.e if k == 0 else Lm(*([x] * k))
valL = lambda wd: Lm(Lpow(gT, wd[0]), Lpow(gM, wd[1])) if wd[2] is None else Lm(Lpow(gT, wd[0]), Lpow(gM, wd[1]), gW, Lpow(gT, wd[2]))
theta = {val(wd): valL(wd) for wd in words}
assert len(theta) == 168 and len(set(theta.values())) == 168
assert all(theta[P.t[x][y]] == Lg.t[theta[x]][theta[y]] for x in range(168) for y in range(168))
assert theta[t] == gT and theta[m] == gM and theta[w] == gW
assert Lg.order_counts() == {1: 1, 2: 21, 3: 56, 4: 42, 7: 48}
done("grp.zoo.psl2-f7-fano-model")
done("grp.zoo.psl2-f7-fano-model.proof-check-relations-on-generators")

# =============================================================================================
# Example and false statements
# =============================================================================================
assert morder(r, 3) == 3 and tr(r, 3) == 2
assert mm(mm(r, a, 3), inv3(r), 3) == b and mm(mm(r, b, 3), inv3(r), 3) == c and mm(mm(r, c, 3), inv3(r), 3) == a
assert S.closure([sx(a), sx(b), sx(r)]) == frozenset(range(24))
assert S.closure([sx(r)]) & Qcl == frozenset({sx(I2)})
Q8xC3 = Grp([(x, z) for x in q8_words for z in range(3)], lambda x, y: (q8_mul(x[0], y[0]), (x[1] + y[1]) % 3), ((0, 0), 0))
assert len(Q8xC3.centre()) == 6 and len(S.centre()) == 2
done("grp.zoo.eg-sl2-f3-as-q8-by-c3")

# false: order 24 with four subgroups of order 3
P3 = [H for H in subsS if len(H) == 3]
normalisers = [frozenset(g for g in range(24) if frozenset(S.conj(g, x) for x in H) == H) for H in P3]
Hu = S.closure([sx(u)])
NHu = next(Nn for H, Nn in zip(P3, normalisers) if H == Hu)
assert {S.el[i] for i in NHu} == {I2, mI, u, ui, neg(u, 3), neg(ui, 3)}
assert {S.el[i] for i in frozenset.intersection(*normalisers)} == {I2, mI}
P3s4 = [H for H in s4subs if len(H) == 3]
norms4 = [frozenset(g for g in range(24) if frozenset(S4g.conj(g, x) for x in H) == H) for H in P3s4]
assert all(len(Nn) == 6 for Nn in norms4) and frozenset.intersection(*norms4) == frozenset({S4g.e})
assert all(any(all(S4g.el[i][k] == k for i in Nn) for k in range(4)) for Nn in norms4)   # point stabilisers
# the image of the conjugation action on the four subgroups is A_4
act = {tuple(P3.index(frozenset(S.conj(g, x) for x in H)) for H in P3) for g in range(24)}
assert len(act) == 12 and all(sign(s) == 1 for s in act)
done("grp.zoo.false-order-24-with-four-subgroups-of-order-three-is-s4")

# false: GL is SL times scalars
assert det(mI, 3) == 1 and {scal(x, 2, 3) for x in (1, 2)} <= set(SL23)
for n, p in ((2, 2), (2, 3), (2, 5), (2, 7), (3, 2), (3, 3)):
    nGL = len(gl(n, p)) if (n, p) != (3, 3) else (27 - 1) * (27 - 3) * (27 - 9)
    nSL = nGL // (p - 1)
    meet = len([x for x in range(1, p) if pow(x, n, p) == 1])
    dets = {pow(x, n, p) for x in range(1, p)}
    direct = meet == 1 and len(dets) == p - 1
    assert direct == (gcd(n, p - 1) == 1)
    assert (nSL * (p - 1) // meet == nGL) == direct
done("grp.zoo.false-gl-is-sl-times-scalars")

# false: simple groups are cyclic or alternating
assert any(168 % q == 0 for q in range(2, 168)) and 168 == 2 ** 3 * 3 * 7
assert [n for n in range(1, 12) if factorial(n) // 2 == 168] == [] and factorial(5) // 2 == 60 and factorial(6) // 2 == 360
done("grp.zoo.false-simple-groups-are-cyclic-or-alternating")

# false: elements of simple groups are conjugate to their inverses
assert P.inv[t] not in clt
A5 = [s for s in permutations(range(5)) if sign(s) == 1]
A5g = Grp(A5, mulp, tuple(range(5)))
assert all(A5g.inv[x] in next(cl for cl in A5g.classes() if x in cl) for x in range(60))
f = perm_from_cycles([[0, 1, 2, 3, 4]], 5)
sconj = perm_from_cycles([[1, 4], [2, 3]], 5)
assert sign(sconj) == 1 and mulp(mulp(sconj, f), sconj) == tuple(f.index(i) for i in range(5))
assert not [k for k in SL27 if mm(k, M2(1, 1, 0, 1, 7), 7) == mm(M2(1, -1, 0, 1, 7), k, 7)]
assert 6 not in sq7
done("grp.zoo.false-elements-of-simple-groups-are-conjugate-to-their-inverses")

# false: PSL_2(F_p) is always simple
key3 = lambda A: min(A, neg(A, 3))
P3g = Grp(sorted({key3(A) for A in SL23}), lambda x, y: key3(mm(x, y, 3)), key3(I2))
assert P3g.n == 12 and sorted(len(cl) for cl in P3g.classes()) == [1, 3, 4, 4]
Vq = frozenset(P3g.ix[key3(A)] for A in Qset)
assert len(Vq) == 4 and P3g.is_normal(Vq) and P3g.closure(list(Vq)) == Vq
SL22 = [A for A in all_mats(2, 2) if det(A, 2) == 1]
P2g = Grp(SL22, lambda x, y: mm(x, y, 2), ident(2))
assert P2g.n == 6 and any(len(H) == 3 and P2g.is_normal(H) for H in P2g.subgroups())
done("grp.zoo.false-psl2-always-simple")

# =============================================================================================
# Exercises
# =============================================================================================
A1, A2_, A3_, A4_ = M2(0, 1, 1, 1, 3), M2(1, 1, 0, -1, 3), M2(-1, 1, 0, -1, 3), M2(1, -1, 1, 1, 3)
assert [(morder(X, 3), det(X, 3)) for X in (A1, A2_, A3_, A4_)] == [(8, 2), (2, 2), (6, 1), (8, 2)]
assert mpow(A1, 4, 3) == mI and mpow(A3_, 3, 3) == mI and mpow(A4_, 4, 3) == mI
done("x.grp.zoo.matrix-groups-over-small-fields.01")

listed = [a, neg(a, 3), b, neg(b, 3), c, neg(c, 3)]
assert set(listed) == {A for A in SL23 if tr(A, 3) == 0} and all(mm(X, X, 3) == mI for X in listed)
done("x.grp.zoo.matrix-groups-over-small-fields.02")

assert morder(h, 3) == 8 and 8 not in S.order_counts()
assert all(det(A, 3) == 1 for A in GL23 if morder(A, 3) == 4)
assert all(charpoly(A, 3) == (0, 1) for A in GL23 if morder(A, 3) == 4)
done("x.grp.zoo.matrix-groups-over-small-fields.03")

cGL = {A for A in GL23 if mm(A, u, 3) == mm(u, A, 3)}
cSL = {A for A in SL23 if mm(A, u, 3) == mm(u, A, 3)}
assert cGL == cSL == {I2, mI, u, ui, neg(u, 3), neg(ui, 3)} == {M2(al, be, 0, al, 3) for al in (1, 2) for be in range(3)}
assert len(next(cl for cl in clsG if G.ix[u] in cl)) == 8 and len(clu) == 4
assert mm(mm(d, u, 3), inv3(d), 3) == ui
assert G.ix[ui] in next(cl for cl in clsG if G.ix[u] in cl)
done("x.grp.zoo.matrix-groups-over-small-fields.05")

assert Q8xC3.order_counts()[2] == 1 and len(Q8xC3.centre()) == 6 and 12 in Q8xC3.order_counts()
assert any(Q8xC3.t[x][y] != Q8xC3.t[y][x] for x in range(24) for y in range(24))
# Dic_6 = <A, X | A^12, X^2 = A^6, X A X^-1 = A^-1>, elements A^i X^j


def dic_mul(x, y, n=6):
    (i, j), (k, l) = x, y
    i2 = (i + (k if j == 0 else -k)) % (2 * n)
    j2 = j + l
    if j2 == 2:
        i2, j2 = (i2 + n) % (2 * n), 0
    return (i2, j2)


Dic6 = Grp([(i, j) for i in range(12) for j in range(2)], dic_mul, (0, 0))
assert all(Dic6.t[Dic6.t[x][y]][z] == Dic6.t[x][Dic6.t[y][z]] for x in range(24) for y in range(24) for z in range(0, 24, 5))
assert Dic6.order_counts()[2] == 1 and 12 in Dic6.order_counts() and 12 not in S.order_counts()
assert len(Dic6.centre()) == 2


def c3c8_mul(x, y):        # elements x^i y^j, with y x y^-1 = x^-1: y^j x^k = x^((-1)^j k) y^j
    (i, j), (k, l) = x, y
    return ((i + (k if j % 2 == 0 else -k)) % 3, (j + l) % 8)


C3C8 = Grp([(i, j) for i in range(3) for j in range(8)], c3c8_mul, (0, 0))
assert all(C3C8.t[C3C8.t[x][y]][z] == C3C8.t[x][C3C8.t[y][z]] for x in range(24) for y in range(24) for z in range(24))
assert any(C3C8.t[x][y] != C3C8.t[y][x] for x in range(24) for y in range(24))
assert C3C8.order_counts()[2] == 1 and C3C8.order_counts()[8] == 12 and len(C3C8.centre()) == 4
# the invariants that tell the four groups apart: centre orders 2, 6, 2, 4; elements of order 8 or 12
assert 8 not in S.order_counts() and 12 not in S.order_counts()
assert 8 not in Dic6.order_counts() and 8 not in Q8xC3.order_counts()
done("x.grp.zoo.matrix-groups-over-small-fields.06")

for p in (3, 5, 7, 11):
    assert [A for A in all_mats(2, p) if det(A, p) == 1 and mm(A, A, p) == ident(2) and A != ident(2)] == [neg(ident(2), p)]
assert len([A for A in SL22 if mm(A, A, 2) == ident(2) and A != ident(2)]) == 3
print("ok x.grp.zoo.matrix-groups-over-small-fields.07 (instances p = 3, 5, 7, 11 and p = 2 only)")

# Exercise 8: each line needs some facts and gives others; an order is valid when every line's needs
# were given by earlier lines. The encoding of the lines is ours, so this checks the combinatorics only.
ex8_old_E = {"C": (set(), {"H"}), "E": (set(), {"sq3"}), "A": ({"H", "sq3"}, {"all3"}),
             "G": ({"H", "all3"}, {"mI"}), "B": ({"mI", "all3"}, {"all6"}), "D": ({"all3", "mI", "all6"}, set())}
ex8_new_E = dict(ex8_old_E, E=({"H"}, {"each3"}), A=({"each3"}, {"all3"}))


def valid_orders(lines):
    out = []
    for order in permutations(sorted(lines)):
        known = set()
        for ln in order:
            needs, gives = lines[ln]
            if not needs <= known:
                break
            known |= gives
        else:
            out.append("".join(order))
    return out


assert sorted(valid_orders(ex8_old_E)) == ["CEAGBD", "ECAGBD"]
assert valid_orders(ex8_new_E) == ["CEAGBD"]
print("ok x.grp.zoo.matrix-groups-over-small-fields.08 (the order of the lines, as we encode what each line needs)")

vv = M2(1, 0, 1, 1, 3)
assert mm(u, vv, 3) == M2(-1, 1, 1, 1, 3) and tr(mm(u, vv, 3), 3) == 0 and mpow(mm(u, vv, 3), 2, 3) == mI
assert S.closure([sx(A) for A in SL23 if morder(A, 3) == 3]) == frozenset(range(24))
ord3 = [A for A in SL23 if morder(A, 3) == 3]
assert len({pi(A) for A in ord3}) == 8 and {pi(A) for A in ord3} == {s for s in S4 if cycle_type(s) == (3, 1)}
assert all(morder(neg(A, 3), 3) == 6 for A in ord3)
assert A4g.closure([A4g.ix[s] for s in A4 if cycle_type(s) == (3, 1)]) == frozenset(range(12))
A4xC2 = Grp([(s, z) for s in sorted(A4) for z in C2], lambda x, y: (mulp(x[0], y[0]), (x[1] + y[1]) % 2), ((0, 1, 2, 3), 0))
assert A4xC2.order_counts()[2] == 7 == 4 * 2 - 1
done("x.grp.zoo.matrix-groups-over-small-fields.09")

syl3 = [H for H in subsG if len(H) == 3]
syl2 = [H for H in subsG if len(H) == 16]
assert len(syl3) == 4 and len(syl2) == 3
assert {G.el[i] for i in G.closure([G.ix[u]])} == {M2(1, be, 0, 1, 3) for be in range(3)}
for H in syl3:
    fixed = {v for v in product(range(3), repeat=2) if all(mv(G.el[i], v, 3) == v for i in H)}
    assert len(fixed) == 3                  # 0 and the two non-zero vectors of one line
mon = {A for A in GL23 if sum(x == 0 for row in A for x in row) == 2}
nozero = {A for A in GL23 if sum(x == 0 for row in A for x in row) == 0}
assert len(mon) == 8 and len(nozero) == 8 and frozenset(G.ix[A] for A in mon | nozero) in syl2
assert len([A for A in GL23 if sum(x == 0 for row in A for x in row) == 1]) == 32
nz = lambda A: sum(x == 0 for row in A for x in row)
assert len([A for A in all_mats(2, 3) if nz(A) == 0]) == 16 and len([A for A in all_mats(2, 3) if nz(A) == 2]) == 24
assert nozero == {A for A in all_mats(2, 3) if nz(A) == 0 and (A[0][0] * A[1][1] + A[0][1] * A[1][0]) % 3 == 0}
assert mon == {A for A in all_mats(2, 3) if nz(A) == 2 and det(A, 3) != 0}
assert {frozenset(S4g.ix[pi(G.el[i])] for i in H) for H in syl2} == {K for K in s4subs if len(K) == 8}
assert all(iM in H for H in syl2)
done("x.grp.zoo.matrix-groups-over-small-fields.10")

subsP = P.subgroups()
orders_P = sorted({len(H) for H in subsP})
assert orders_P == [1, 2, 3, 4, 6, 7, 8, 12, 21, 24, 168]
assert 84 not in orders_P
stab = [A for A in GL32 if mv(A, (1, 0, 0), 2) == (1, 0, 0)]
assert len(stab) == 24 == 168 // 7
assert all(sign(vperm(A)) == 1 for A in GL32)
assert 720 % 168 != 0
done("x.grp.zoo.matrix-groups-over-small-fields.11")

invs = [A for A in GL32 if mm(A, A, 2) == I3 and A != I3]
assert len(invs) == 21
rank1 = set()
for v in V7:
    for fv in V7:
        if sum(x * y for x, y in zip(fv, v)) % 2 == 0:
            rank1.add(madd(I3, tuple(tuple(v[i] * fv[j] for j in range(3)) for i in range(3)), 2))
assert rank1 == set(invs) and len([fv for fv in V7 if sum(fv[i] * (1, 0, 0)[i] for i in range(3)) % 2 == 0]) == 3
for g_ in invs:
    N = madd(g_, I3, 2)
    rows = {row for row in N if any(row)}
    cols = {col(N, j) for j in range(3) if any(col(N, j))}
    assert len(rows) == 1 and len(cols) == 1
    (fv,), (v,) = rows, cols
    assert N == tuple(tuple(v[i] * fv[j] for j in range(3)) for i in range(3))
done("x.grp.zoo.matrix-groups-over-small-fields.13")

n3 = [H for H in subsP if len(H) == 3]
n7 = [H for H in subsP if len(H) == 7]
assert len(n3) == 28 and len(n7) == 8
normP = lambda H: frozenset(g for g in range(168) if frozenset(P.conj(g, x) for x in H) == H)
assert all(len(normP(H)) == 6 for H in n3) and all(len(normP(H)) == 21 for H in n7)
Ht = P.closure([t])
upper = {P.ix[key(M2(lam, be, 0, pow(lam, -1, 7), 7))] for lam in range(1, 7) for be in range(7)}
assert len(upper) == 21 and normP(Ht) == frozenset(upper) == P.closure([t, m])
done("x.grp.zoo.matrix-groups-over-small-fields.15")

assert not [H for H in subsP if len(H) in (14, 28, 56, 84)]
print("ok x.grp.zoo.matrix-groups-over-small-fields.16 (the subgroup orders of PSL_2(F_7) only)")
print("ok x.grp.zoo.matrix-groups-over-small-fields.12 (n_7 = 8, n_3 = 28 and 48 elements of order 7 in PSL_2(F_7) only)")

monH = frozenset(G.ix[A] for A in mon)
assert G.closure(list(monH)) == monH and len(monH) == 8
assert Counter(G.order(i) for i in monH) == Counter({1: 1, 2: 5, 4: 2})
assert {G.el[i] for i in monH if G.order(i) == 4} == {a, neg(a, 3)}
assert mm(a, d, 3) == M2(0, -1, -1, 0, 3) and mm(d, a, 3) == M2(0, 1, 1, 0, 3)
assert G.t[G.ix[a]][G.ix[d]] != G.t[G.ix[d]][G.ix[a]] and G.ix[d] not in G.closure([G.ix[a]])
assert not [H for H in subsG if len(H) == 8 and Counter(G.order(i) for i in H)[2] == 7]
assert frozenset(G.ix[A] for A in Qset) in subsG
nonab8 = [H for H in subsG if len(H) == 8 and any(G.t[x][y] != G.t[y][x] for x in H for y in H)]
d4s = [H for H in nonab8 if Counter(G.order(i) for i in H)[2] == 5]
q8s = [H for H in nonab8 if Counter(G.order(i) for i in H)[2] == 1]
assert len(d4s) == 3 and q8s == [Qi] and len(nonab8) == 4 and monH in d4s
assert len([H for H in subsG if len(H) == 8]) == 7 and len([H for H in subsG if len(H) == 8 and 8 in Counter(G.order(i) for i in H)]) == 3
two_disjoint = {frozenset(S4g.closure([S4g.ix[perm_from_cycles([[i, j]], 4)], S4g.ix[perm_from_cycles([[k, l]], 4)]]))
                for (i, j, k, l) in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))}
assert {frozenset(S4g.ix[pi(G.el[i])] for i in H) for H in d4s} == two_disjoint and len(two_disjoint) == 3
assert all(H == frozenset(i for i in range(48) if S4g.ix[pi(G.el[i])] in K) for H in d4s
           for K in [frozenset(S4g.ix[pi(G.el[i])] for i in H)])
done("x.grp.zoo.matrix-groups-over-small-fields.17")

# Exercise 14: u conjugate to u^{-1} in SL_2(F_p) exactly when p = 1 mod 4 (instances)
for p in (3, 5, 7, 11, 13):
    U, Ui = M2(1, 1, 0, 1, p), M2(1, -1, 0, 1, p)
    found = any(det(k, p) == 1 and mm(k, U, p) == mm(Ui, k, p) for k in all_mats(2, p))
    assert found == (p % 4 == 1) == ((p - 1) % p in {x * x % p for x in range(p)})
print("ok x.grp.zoo.matrix-groups-over-small-fields.14 (instances p = 3, 5, 7, 11, 13 only)")
