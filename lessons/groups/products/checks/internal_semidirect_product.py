"""Checks of the concrete claims in 08-internal-semidirect-product.md.

Run from the cluster directory: python3 checks/internal_semidirect_product.py
Plain Python, no imports beyond the standard library. Points are numbered from 0 here
and from 1 in the lesson. Permutations compose right to left, as in the lesson:
mul(s, t) is s after t.
"""
from collections import Counter
from itertools import product


def done(unit):
    print("ok", unit)


# --- finite groups as (elements, multiplication, identity) ----------------------------

def closure(gens, mul, e):
    found, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in found:
                    found.add(y)
                    new.append(y)
        frontier = new
    return frozenset(found)


class Group:
    def __init__(self, gens, mul, e):
        self.mul, self.e, self.gens = mul, e, list(gens)
        self.elts = sorted(closure(self.gens, mul, e))
        self._inv = {}
        for g in self.elts:
            for h in self.elts:
                if mul(g, h) == e:
                    self._inv[g] = h
                    break
        self._subs = None

    def __len__(self):
        return len(self.elts)

    def inv(self, g):
        return self._inv[g]

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def gen(self, *gs):
        return closure(list(gs), self.mul, self.e)

    def subgroups(self):
        if self._subs is None:
            cyc = {self.gen(g) for g in self.elts}
            subs, frontier = set(cyc), set(cyc)
            while frontier:
                new = set()
                for A in frontier:
                    for C in cyc:
                        if not C <= A:
                            J = closure(list(A | C), self.mul, self.e)
                            if J not in subs:
                                subs.add(J)
                                new.add(J)
                frontier = new
            self._subs = subs
        return self._subs

    def is_normal(self, N):
        return all(self.conj(g, n) in N for g in self.elts for n in N)

    def normal_subgroups(self):
        return [N for N in self.subgroups() if self.is_normal(N)]

    def product_set(self, A, B):
        return frozenset(self.mul(a, b) for a in A for b in B)

    def complements(self, N):
        """Subgroups H with N H = G and N cap H = {e}."""
        return [H for H in self.subgroups()
                if len(H) * len(N) == len(self) and N & H == {self.e}]

    def decompositions(self):
        """Pairs (N, H) of proper non-trivial subgroups with N normal, NH = G, N cap H = {e}."""
        out = []
        for N in self.normal_subgroups():
            if 1 < len(N) < len(self):
                out += [(N, H) for H in self.complements(N)]
        return out

    def conj_classes_of_subgroups(self, subs):
        classes, seen = [], set()
        for H in subs:
            if H in seen:
                continue
            cls = {frozenset(self.conj(g, h) for h in H) for g in self.elts}
            cls &= set(subs)
            seen |= cls
            classes.append(cls)
        return classes

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def centre(self):
        return frozenset(z for z in self.elts if all(self.mul(z, g) == self.mul(g, z) for g in self.elts))

    def endomorphisms(self):
        """All endomorphisms, as dicts, found from the images of the generators."""
        out = []
        for imgs in product(self.elts, repeat=len(self.gens)):
            f, frontier, ok = {self.e: self.e}, [self.e], True
            while frontier and ok:
                new = []
                for x in frontier:
                    for s, fs in zip(self.gens, imgs):
                        y, fy = self.mul(x, s), self.mul(f[x], fs)
                        if y in f:
                            if f[y] != fy:
                                ok = False
                                break
                        else:
                            f[y] = fy
                            new.append(y)
                    if not ok:
                        break
                frontier = new
            if ok:
                assert all(f[self.mul(x, y)] == self.mul(f[x], f[y]) for x in self.elts for y in self.elts)
                out.append(f)
        return out


def is_iso_type(G, sub, kind):
    """kind: 'cyclic' or 'klein' for a subgroup of order 4."""
    orders = sorted(G.order(x) for x in sub)
    return orders == ([1, 2, 4, 4] if kind == "cyclic" else [1, 2, 2, 2])


def pmul(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def P(n, *cycles):
    """The permutation of {1..n} with the given cycles (1-based), stored 0-based."""
    p = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a - 1] = b - 1
    return tuple(p)


def sym(n):
    return Group([P(n, tuple(range(1, n + 1))), P(n, (1, 2))] if n > 1 else [P(1)], pmul, P(n))


def cyclic_by_cyclic(n, m, t):
    """Z/n x| Z/m with the generator of Z/m acting as multiplication by t: (x, j)(y, k) = (x + t^j y, j + k)."""
    def mul(a, b):
        return ((a[0] + pow(t, a[1], n) * b[0]) % n, (a[1] + b[1]) % m)
    return Group([(1, 0), (0, 1)], mul, (0, 0))


def matmul(p):
    def mul(A, B):
        k = len(A)
        return tuple(tuple(sum(A[i][l] * B[l][j] for l in range(k)) % p for j in range(k)) for i in range(k))
    return mul


def det2(A, p):
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p


I2 = ((1, 0), (0, 1))

# --- grp.products.pair-s3-and-c6-conjugation ----------------------------------------
S3 = sym(3)
e3 = P(3)
c, t = P(3, (1, 2, 3)), P(3, (1, 2))
N = S3.gen(c)
H = S3.gen(t)
assert N == {e3, c, pmul(c, c)} and H == {e3, t}
assert S3.is_normal(N) and N & H == {e3}
factor = {}
for i in range(3):
    for j in range(2):
        ci = S3.e if i == 0 else (c if i == 1 else pmul(c, c))
        tj = e3 if j == 0 else t
        factor[pmul(ci, tj)] = (i, j)
assert len(factor) == 6
# the products c t = (1 3) and c^2 t = (2 3), and t c t^{-1} = c^2 = c^{-1}
assert pmul(c, t) == P(3, (1, 3)) and pmul(pmul(c, c), t) == P(3, (2, 3))
assert S3.conj(t, c) == pmul(c, c)
# the rule (c^i t^j)(c^k t^l) = c^(i + (-1)^j k) t^(j + l)
for g1, (i, j) in factor.items():
    for g2, (k, l) in factor.items():
        assert factor[pmul(g1, g2)] == ((i + (-1) ** j * k) % 3, (j + l) % 2)
# the sample product in the text: (c t)(c^2 t) = c^(1 - 2) t^2 = c^2
assert pmul(pmul(c, t), pmul(pmul(c, c), t)) == pmul(c, c)
# Case 1: C_6 = <g>, N = <g^2>, H = <g^3>; additive model Z/6
fac6 = {(2 * i + 3 * j) % 6: (i, j) for i in range(3) for j in range(2)}
assert len(fac6) == 6
for x, (i, j) in fac6.items():
    for y, (k, l) in fac6.items():
        assert fac6[(x + y) % 6] == ((i + k) % 3, (j + l) % 2)
done("grp.products.pair-s3-and-c6-conjugation")

# --- S_4 and its subgroups, used below ------------------------------------------------
S4 = sym(4)
e4 = P(4)
V = frozenset([e4, P(4, (1, 2), (3, 4)), P(4, (1, 3), (2, 4)), P(4, (1, 4), (2, 3))])
y = {1: P(4, (1, 4), (2, 3)), 2: P(4, (1, 3), (2, 4)), 3: P(4, (1, 2), (3, 4))}  # y_j pairs 4 with j
Pt = frozenset(g for g in S4.elts if g[3] == 3)  # stabiliser of 4
A4 = frozenset(g for g in S4.elts if g in closure([P(4, (1, 2, 3)), P(4, (1, 2), (3, 4))], pmul, e4))
assert len(A4) == 12 and len(Pt) == 6
stabs = {frozenset(g for g in S4.elts if g[k] == k) for k in range(4)}

# --- grp.products.eg-s4-over-klein ----------------------------------------------------
assert S4.is_normal(V) and V & Pt == {e4} and S4.product_set(V, Pt) == frozenset(S4.elts)
for s in Pt:
    for j in (1, 2, 3):
        assert S4.conj(s, y[j]) == y[s[j - 1] + 1]   # conjugation by s sends y_j to y_{s(j)}
c4 = P(4, (1, 2, 3))
C3 = S4.gen(c4)
assert S4.is_normal(V) and V & C3 == {e4} and S4.product_set(V, C3) == A4
assert [S4.conj(c4, y[j]) for j in (1, 2, 3)] == [y[2], y[3], y[1]]
assert A4 & Pt == C3
# the action of Pt on V is faithful: only e fixes all three y_j
assert [s for s in Pt if all(S4.conj(s, y[j]) == y[j] for j in (1, 2, 3))] == [e4]
done("grp.products.eg-s4-over-klein")

# --- grp.products.eg-sn-by-a-transposition (instances only) ----------------------------
for n in (2, 3, 4, 5):
    Sn = sym(n)
    An = frozenset(g for g in Sn.elts if sum(1 for i in range(n) for j in range(i) if g[j] > g[i]) % 2 == 0)
    T = Sn.gen(P(n, (1, 2)))
    assert Sn.is_normal(An) and An & T == {P(n)} and Sn.product_set(An, T) == frozenset(Sn.elts)
    assert Sn.is_normal(T) == (n == 2)
print("instances only (n = 2..5): grp.products.eg-sn-by-a-transposition")

# --- grp.products.eg-d4-two-ways -----------------------------------------------------
r, s = P(4, (1, 2, 3, 4)), P(4, (2, 4))
D4 = Group([r, s], pmul, e4)
assert len(D4) == 8
R = D4.gen(r)
S = D4.gen(s)
assert D4.is_normal(R) and R & S == {e4} and D4.product_set(R, S) == frozenset(D4.elts)
assert D4.conj(s, r) == pmul(pmul(r, r), r)                   # s r s^{-1} = r^{-1}
assert V <= frozenset(D4.elts) and D4.is_normal(V) and V & S == {e4}
assert D4.product_set(V, S) == frozenset(D4.elts)
assert D4.conj(s, y[3]) == y[1] and D4.conj(s, y[1]) == y[3] and D4.conj(s, y[2]) == y[2]
# rs = (1 2)(3 4), r^2 s = (1 3), r^3 s = (1 4)(2 3)
assert pmul(r, s) == P(4, (1, 2), (3, 4)) and pmul(pmul(r, r), s) == P(4, (1, 3))
assert pmul(pmul(pmul(r, r), r), s) == P(4, (1, 4), (2, 3))
assert pmul(r, r) == P(4, (1, 3), (2, 4))
assert not is_iso_type(D4, V, "cyclic") and is_iso_type(D4, R, "cyclic")
# relabelling r^k s^j -> (k, j) is an isomorphism D_4 -> C_4 x|_{-1} C_2 (an instance of the relabelling theorem)
C4m1 = cyclic_by_cyclic(4, 2, 3)
rp = [e4, r, pmul(r, r), pmul(pmul(r, r), r)]
lab = {pmul(rp[k], s if j else e4): (k, j) for k in range(4) for j in range(2)}
assert len(lab) == 8 and all(lab[pmul(g, h)] == C4m1.mul(lab[g], lab[h]) for g in D4.elts for h in D4.elts)
done("grp.products.eg-d4-two-ways")

# --- Q_8 inside SL_2(F_3) ------------------------------------------------------------
m3 = matmul(3)
qi, qj = ((0, 1), (2, 0)), ((1, 1), (1, 2))
Q8 = Group([qi, qj], m3, I2)
minus = ((2, 0), (0, 2))
qk = m3(qi, qj)
assert len(Q8) == 8 and m3(qi, qi) == minus and m3(qj, qj) == minus and m3(qk, qk) == minus
assert qk == ((1, 2), (2, 2)) and m3(qj, qi) == m3(minus, qk)
subsQ = Q8.subgroups()
assert sorted(len(K) for K in subsQ) == [1, 2, 4, 4, 4, 8]
assert all(minus in K for K in subsQ if len(K) > 1)

# --- grp.products.eg-no-decomposition ------------------------------------------------
C4 = cyclic_by_cyclic(4, 1, 1)
C9 = cyclic_by_cyclic(9, 1, 1)
for G in (C4, C9, Q8):
    nontriv = [K for K in G.subgroups() if len(K) > 1]
    assert all(len(A & B) > 1 for A in nontriv for B in nontriv)
    assert G.decompositions() == []
assert sorted(len(K) for K in C4.subgroups()) == [1, 2, 4] and sorted(len(K) for K in C9.subgroups()) == [1, 3, 9]
done("grp.products.eg-no-decomposition")

# --- grp.products.false-quotient-lifts-to-subgroup -------------------------------------
N2 = frozenset([(0, 0), (2, 0)])
assert C4.is_normal(N2) and [K for K in C4.subgroups() if len(K) == 2] == [N2]
assert C4.complements(N2) == []
done("grp.products.false-quotient-lifts-to-subgroup")

# --- grp.products.false-trivial-intersection-not-needed --------------------------------
Ni, Hj = Q8.gen(qi), Q8.gen(qj)
assert Q8.is_normal(Ni) and Q8.product_set(Ni, Hj) == frozenset(Q8.elts)
assert Ni & Hj == {I2, minus} and len(Ni) * len(Hj) == 16
# (i^2, e) and (e, j^2) have the same product -1
assert m3(m3(qi, qi), I2) == m3(I2, m3(qj, qj)) == minus
done("grp.products.false-trivial-intersection-not-needed")

# --- grp.products.false-nonsimple-groups-split -----------------------------------------
assert len(C4.normal_subgroups()) == 3 and C4.decompositions() == []
assert len(Q8.normal_subgroups()) == 6 and Q8.decompositions() == []
assert len(S3.decompositions()) == 3 and len(D4.decompositions()) == 8
print("concrete witnesses only (unit marked none): grp.products.false-nonsimple-groups-split")

# --- grp.products.false-subgroups-of-semidirect-split ----------------------------------
K = S3.gen(P(3, (1, 3)))
assert K & N == {e3} and K & H == {e3} and len(K) == 2
assert pmul(c, t) == P(3, (1, 3))
done("grp.products.false-subgroups-of-semidirect-split")

# --- grp.products.false-exact-factorisation-is-semidirect ------------------------------
Cyc = S4.gen(r)
assert Cyc & Pt == {e4} and S4.product_set(Cyc, Pt) == frozenset(S4.elts)
assert not S4.is_normal(Cyc) and not S4.is_normal(Pt)
assert sorted(g[3] + 1 for g in Cyc if g != e4) == [1, 2, 3]
assert S4.conj(P(4, (1, 2)), r) == P(4, (2, 1, 3, 4)) and P(4, (2, 1, 3, 4)) not in Cyc
assert {frozenset(S4.conj(g, x) for x in Pt) for g in S4.elts} == stabs
assert sorted(len(Nn) for Nn in S4.normal_subgroups()) == [1, 4, 12, 24]
assert is_iso_type(S4, V, "klein")
done("grp.products.false-exact-factorisation-is-semidirect")

# --- x.grp.products.internal-semidirect-product.01 (A_4) --------------------------------
cc = pmul(c4, c4)
assert pmul(y[1], cc) == P(4, (1, 2, 4))
assert pmul(y[1], c4) == P(4, (1, 3, 4))
g1, g2 = P(4, (1, 2, 4)), P(4, (1, 3, 4))
prod12 = pmul(g1, g2)
# twisted rule: (y_1 c^2)(y_1 c) = y_1 (c^2 y_1 c^-2) c^3 = y_1 y_3 = y_2
assert S4.conj(cc, y[1]) == y[3] and pmul(y[1], y[3]) == y[2]
assert prod12 == y[2] == P(4, (1, 3), (2, 4))
done("x.grp.products.internal-semidirect-product.01")

# --- x.grp.products.internal-semidirect-product.05 (all decompositions) -----------------
A4G = Group([P(4, (1, 2, 3)), P(4, (1, 2), (3, 4))], pmul, e4)
table = {}
for name, G in (("S3", S3), ("D4", D4), ("Q8", Q8), ("A4", A4G), ("S4", S4)):
    table[name] = Counter(len(Nn) for Nn, Hh in G.decompositions())
assert table["S3"] == {3: 3}
assert table["D4"] == {4: 8}
assert table["Q8"] == Counter()
assert table["A4"] == {4: 4}
assert table["S4"] == {4: 4, 12: 6}
assert sorted(g for g in D4.elts if D4.order(g) == 2) == sorted([pmul(r, r), s, pmul(r, s), pmul(pmul(r, r), s), pmul(pmul(pmul(r, r), r), s)])
# D4: <r> has 4 complements (the reflections), V and the other Klein group have 2 each
d4 = Counter()
for Nn, Hh in D4.decompositions():
    d4[Nn] += 1
assert d4[R] == 4 and d4[V] == 2 and d4[frozenset([e4, pmul(r, r), s, pmul(pmul(r, r), s)])] == 2
# S4: the complements of V are the four point stabilisers; of A_4, the six transposition subgroups
assert set(S4.complements(V)) == stabs
assert {next(iter(Hh - {e4})) for Hh in S4.complements(A4)} == {P(4, (a, b)) for a in range(1, 5) for b in range(a + 1, 5)}
assert sum(sum(v.values()) for v in table.values()) == 3 + 8 + 0 + 4 + 10
# the reflection subgroups are not normal: r s r^-1 = r^2 s and r (r s) r^-1 = r^3 s
assert D4.conj(r, s) == pmul(pmul(r, r), s) and D4.conj(r, pmul(r, s)) == pmul(pmul(pmul(r, r), r), s)
assert sorted(len(Nn) for Nn in D4.normal_subgroups()) == [1, 2, 4, 4, 4, 8]
done("x.grp.products.internal-semidirect-product.05")

# --- x.grp.products.internal-semidirect-product.06 (classes of complements) ------------
cl = S3.conj_classes_of_subgroups(S3.complements(N))
assert len(S3.complements(N)) == 3 and len(cl) == 1
compR = D4.complements(R)
clR = D4.conj_classes_of_subgroups(compR)
assert len(compR) == 4 and len(clR) == 2
assert {frozenset(next(iter(Hh - {e4})) for Hh in cls) for cls in clR} == {
    frozenset([s, pmul(pmul(r, r), s)]), frozenset([pmul(r, s), pmul(pmul(pmul(r, r), r), s)])}
V4 = cyclic_by_cyclic(2, 2, 1)
a_ = frozenset([(0, 0), (1, 0)])
compsV = V4.complements(a_)
assert len(compsV) == 2 and len(V4.conj_classes_of_subgroups(compsV)) == 2
done("x.grp.products.internal-semidirect-product.06")

# --- x.grp.products.internal-semidirect-product.07 (finite witnesses only) --------------
assert C4.complements(N2) == []
assert Q8.complements(Ni) == [] and all(Q8.order(g) == 4 and m3(g, g) == minus for g in Q8.elts if g not in Ni)
print("instances only: x.grp.products.internal-semidirect-product.07")

# --- x.grp.products.internal-semidirect-product.10 (triangular matrices over F_5) -------
p = 5
m5 = matmul(p)
B = Group([((a, 0), (0, 1)) for a in range(1, p)] + [((1, 0), (0, d)) for d in range(1, p)] + [((1, 1), (0, 1))], m5, I2)
assert len(B) == 80 and all(g[1][0] == 0 and g[0][0] and g[1][1] for g in B.elts)
U = frozenset(((1, b), (0, 1)) for b in range(p))
T = frozenset(((a, 0), (0, d)) for a in range(1, p) for d in range(1, p))
assert B.is_normal(U) and U & T == {I2} and B.product_set(U, T) == frozenset(B.elts)
for a in range(1, p):
    for d in range(1, p):
        for b in range(p):
            assert B.conj(((a, 0), (0, d)), ((1, b), (0, 1))) == ((1, a * b * pow(d, -1, p) % p), (0, 1))
kernel = [g for g in T if all(B.conj(g, u) == u for u in U)]
assert sorted(kernel) == sorted(((a, 0), (0, a)) for a in range(1, p))
compU = B.complements(U)
assert len(compU) == 5 and not any(B.is_normal(Hh) for Hh in compU)
assert len(B.conj_classes_of_subgroups(compU)) == 1 and T in compU
assert all(B.order(g) in (1, 2, 4) for g in T)
assert all(m5(g, h) == m5(h, g) for g in T for h in T) and sum(1 for g in T if B.order(g) <= 2) == 4
for a in range(1, p):
    for d in range(1, p):
        for b in range(p):
            assert B.conj(((1, b), (0, 1)), ((a, 0), (0, d))) == ((a, b * (d - a) % p), (0, d))
done("x.grp.products.internal-semidirect-product.10")

# --- x.grp.products.internal-semidirect-product.12 (subgroups between) -------------------
between3 = [Kk for Kk in S3.subgroups() if N <= Kk]
assert sorted(len(Kk) for Kk in between3) == [3, 6]
between = [Kk for Kk in S4.subgroups() if V <= Kk]
assert sorted(len(Kk) for Kk in between) == [4, 8, 8, 8, 12, 24]
assert sorted(len(Kk & Pt) for Kk in between) == [1, 2, 2, 2, 3, 6]
for Kk in between:
    L = Kk & Pt
    assert S4.product_set(V, L) == Kk and V & L == {e4}
    assert S4.is_normal(Kk) == (Group(list(Pt), pmul, e4).is_normal(L))
assert {len(Kk) for Kk in between if S4.is_normal(Kk)} == {4, 12, 24}
assert S4.product_set(V, frozenset([e4, P(4, (1, 2))])) == frozenset([e4, P(4, (1, 2)), P(4, (3, 4)), P(4, (1, 2), (3, 4)),
    P(4, (1, 3), (2, 4)), P(4, (1, 4), (2, 3)), P(4, (1, 3, 2, 4)), P(4, (1, 4, 2, 3))])
# the three subgroups of order 8 meet Pt in the three transposition subgroups of Pt
assert {next(iter((Kk & Pt) - {e4})) for Kk in between if len(Kk) == 8} == {P(4, (1, 2)), P(4, (1, 3)), P(4, (2, 3))}
done("x.grp.products.internal-semidirect-product.12")

# --- x.grp.products.internal-semidirect-product.13 (example hunt) -----------------------
C4C2 = cyclic_by_cyclic(4, 2, 1)
N1, N2b = frozenset([(0, 0), (0, 1)]), frozenset([(0, 0), (2, 0)])
assert len(C4C2.complements(N1)) == 2 and C4C2.complements(N2b) == []
assert frozenset((k, 0) for k in range(4)) in C4C2.complements(N1)
assert sorted(C4C2.order(g) for g in C4C2.elts if C4C2.order(g) == 2) == [2, 2, 2]
assert all(Kk >= N2b for Kk in C4C2.subgroups() if len(Kk) == 4)
assert len([Kk for Kk in C4C2.subgroups() if len(Kk) == 4]) == 3


def mul442(a, b):
    return ((a[0] + b[0]) % 4, (a[1] + b[1]) % 2, (a[2] + b[2]) % 2)


G16 = Group([(1, 0, 0), (0, 1, 0), (0, 0, 1)], mul442, (0, 0, 0))
Acyc = G16.gen((1, 0, 0))
Bkl = G16.gen((0, 1, 0), (0, 0, 1))
assert len(G16) == 16 and Acyc & Bkl == {(0, 0, 0)} and G16.product_set(Acyc, Bkl) == frozenset(G16.elts)
assert is_iso_type(G16, Acyc, "cyclic") and is_iso_type(G16, Bkl, "klein")
done("x.grp.products.internal-semidirect-product.13")

# --- x.grp.products.internal-semidirect-product.14 (Q_8 flaw) ---------------------------
assert m3(qj, qj) == minus and minus in Ni and len(Ni & Hj) == 2
assert [g for g in Q8.elts if Q8.order(g) == 2] == [minus] and len(Hj) == 4
done("x.grp.products.internal-semidirect-product.14")

# --- x.grp.products.internal-semidirect-product.15 (D_4 witness) -----------------------
Z = D4.gen(pmul(r, r))
assert D4.is_normal(Z) and Z <= R and D4.complements(R) != [] and D4.complements(Z) == []
assert sorted(len(Kk) for Kk in D4.subgroups() if len(Kk) == 4) == [4, 4, 4]
assert all(pmul(r, r) in Kk for Kk in D4.subgroups() if len(Kk) == 4)
done("x.grp.products.internal-semidirect-product.15")

# --- x.grp.products.internal-semidirect-product.17 (idempotent endomorphisms) ----------
idem = {}
for name, G in (("C4", C4), ("V4", V4), ("S3", S3), ("Q8", Q8)):
    ends = G.endomorphisms()
    idem[name] = [f for f in ends if all(f[f[x]] == f[x] for x in G.elts)]
    # each idempotent is determined by its kernel and image, and these are a decomposition
    pairs = set()
    for f in idem[name]:
        ker = frozenset(x for x in G.elts if f[x] == G.e)
        im = frozenset(f.values())
        assert G.is_normal(ker) and ker & im == {G.e} and len(ker) * len(im) == len(G)
        pairs.add((ker, im))
    assert len(pairs) == len(idem[name]) == len(G.decompositions()) + 2
assert {k: len(v) for k, v in idem.items()} == {"C4": 2, "V4": 8, "S3": 5, "Q8": 2}
assert len(C4.endomorphisms()) == 4 and len(S3.endomorphisms()) == 10
done("x.grp.products.internal-semidirect-product.17")

# --- x.grp.products.internal-semidirect-product.18 (a chain in S_4) ---------------------
W = frozenset([e4, P(4, (1, 2), (3, 4))])
H2 = frozenset([e4, P(4, (1, 3), (2, 4))])
H3 = S4.gen(c4)
H4 = frozenset([e4, P(4, (1, 2))])
chain = [frozenset([e4]), W, V, A4, frozenset(S4.elts)]
comps = [W, H2, H3, H4]
for k in range(1, 5):
    big = Group(list(chain[k]), pmul, e4)
    assert big.is_normal(chain[k - 1]) and chain[k - 1] & comps[k - 1] == {e4}
    assert big.product_set(chain[k - 1], comps[k - 1]) == chain[k]
assert not S4.is_normal(W)
words = Counter()
rep = {}
for a in W:
    for b in H2:
        for d in H3:
            for f in H4:
                g = pmul(pmul(pmul(a, b), d), f)
                words[g] += 1
                rep[g] = (a, b, d, f)
assert len(words) == 24 and set(words.values()) == {1}
assert rep[P(4, (1, 2, 3, 4))] == (P(4, (1, 2), (3, 4)), P(4, (1, 3), (2, 4)), c4, P(4, (1, 2)))
assert rep[P(4, (1, 3))] == (e4, e4, c4, P(4, (1, 2)))
assert pmul(P(4, (1, 2, 3, 4)), P(4, (1, 2))) == P(4, (1, 3, 4))
assert pmul(P(4, (1, 3, 4)), P(4, (1, 3, 2))) == P(4, (1, 4), (2, 3))
assert pmul(P(4, (1, 4), (2, 3)), P(4, (1, 3), (2, 4))) == P(4, (1, 2), (3, 4))
assert pmul(P(4, (1, 3)), P(4, (1, 2))) == P(4, (1, 2, 3))
assert S4.conj(P(4, (1, 3)), P(4, (1, 2), (3, 4))) == P(4, (1, 4), (2, 3))
done("x.grp.products.internal-semidirect-product.18")

# --- x.grp.products.internal-semidirect-product.19 (order 12) ---------------------------
twelve = {
    "C12": cyclic_by_cyclic(12, 1, 1),
    "C6xC2": cyclic_by_cyclic(6, 2, 1),
    "D6": cyclic_by_cyclic(6, 2, 5),
    "Dic3": cyclic_by_cyclic(3, 4, 2),
    "A4": A4G,
}
answer = {}
for name, G in twelve.items():
    assert len(G) == 12
    syl3 = [Kk for Kk in G.subgroups() if len(Kk) == 3]
    syl2 = [Kk for Kk in G.subgroups() if len(Kk) == 4]
    n3 = syl3[0] if len(syl3) == 1 else None
    n2 = syl2[0] if len(syl2) == 1 else None
    three_by_four = n3 is not None and G.complements(n3) != []
    four_by_three = any(G.is_normal(Kk) and G.complements(Kk) for Kk in syl2)
    kinds = set()
    if n3 is not None:
        for Hh in G.complements(n3):
            kinds.add("cyclic" if is_iso_type(G, Hh, "cyclic") else "klein")
            # kernel of the conjugation action of Hh on n3
            kinds.add(("kernel", sum(1 for h in Hh if all(G.conj(h, x) == x for x in n3))))
    answer[name] = (len(syl3), len(syl2), three_by_four, four_by_three, len(G.centre()), frozenset(kinds))
assert answer["C12"][:5] == (1, 1, True, True, 12)
assert answer["C6xC2"][:5] == (1, 1, True, True, 12)
assert answer["D6"][:5] == (1, 3, True, False, 2)
assert answer["Dic3"][:5] == (1, 3, True, False, 2)
assert answer["A4"][:5] == (4, 1, False, True, 1)
assert answer["D6"][5] == {"klein", ("kernel", 2)} and answer["Dic3"][5] == {"cyclic", ("kernel", 2)}
assert answer["C12"][5] == {"cyclic", ("kernel", 4)} and answer["C6xC2"][5] == {"klein", ("kernel", 4)}
assert len(twelve["D6"].complements([Kk for Kk in twelve["D6"].subgroups() if len(Kk) == 3][0])) == 3
assert len(twelve["Dic3"].complements([Kk for Kk in twelve["Dic3"].subgroups() if len(Kk) == 3][0])) == 3
assert len(A4G.complements(V)) == 4
D6 = twelve["D6"]
assert {Kk for Kk in D6.subgroups() if len(Kk) == 4} == {frozenset([(0, 0), (3, 0), (i, 1), (i + 3, 1)]) for i in range(3)}
assert frozenset([(0, 0), (3, 0), (0, 1), (3, 1)]) in D6.complements(D6.gen((2, 0)))
Dic = twelve["Dic3"]
xx, yy = (1, 0), (0, 1)
assert Dic.order(yy) == 4 and Dic.conj(xx, yy) == Dic.mul(Dic.mul(xx, xx), yy)
assert {Kk for Kk in Dic.subgroups() if len(Kk) == 4} == {Dic.gen(yy), Dic.gen(Dic.mul(xx, yy)), Dic.gen(Dic.mul(Dic.mul(xx, xx), yy))}
# the invariants read off the table (abelian or not, number of Sylow subgroups, type of the
# Sylow 2-subgroups) separate the five groups
inv = {}
for name, G in twelve.items():
    syl2 = [Kk for Kk in G.subgroups() if len(Kk) == 4]
    types = {"cyclic" if is_iso_type(G, Kk, "cyclic") else "klein" for Kk in syl2}
    assert len(types) == 1
    inv[name] = (len(G.centre()) == 12, answer[name][0], answer[name][1], types.pop())
assert len(set(inv.values())) == 5
assert inv["C12"][3] == "cyclic" and inv["C6xC2"][3] == "klein" and inv["D6"][3] == "klein" and inv["Dic3"][3] == "cyclic"
done("x.grp.products.internal-semidirect-product.19")

# --- x.grp.products.internal-semidirect-product.20 (SL_2(F_3)) --------------------------
SL = Group([((1, 1), (0, 1)), ((1, 0), (1, 1))], m3, I2)
assert len(SL) == 24 and all(det2(g, 3) == 1 for g in SL.elts)
assert [g for g in SL.elts if SL.order(g) == 2] == [minus]
Qs = frozenset(g for g in SL.elts if SL.order(g) in (1, 2, 4))
assert Qs == frozenset(Q8.elts) and SL.is_normal(Qs)
assert m3(qj, qi) == m3(minus, qk) and det2(((0, 1), (2, 2)), 3) == 1
x = ((0, 1), (2, 2))   # rows (0, 1) and (-1, -1)
X = SL.gen(x)
assert SL.order(x) == 3 and X & Qs == {I2} and SL.product_set(Qs, X) == frozenset(SL.elts)
# conjugation by x sends i -> j -> k -> i
assert SL.conj(x, qi) == qj and SL.conj(x, qj) == qk and SL.conj(x, qk) == qi
assert len([g for g in SL.elts if SL.order(g) == 3]) == 8
assert SL.centre() == {I2, minus}
assert [Kk for Kk in SL.subgroups() if len(Kk) == 12] == []
assert sorted(len(Nn) for Nn in SL.normal_subgroups()) == [1, 2, 8, 24]
assert SL.complements(frozenset([I2, minus])) == []
assert len(SL.complements(Qs)) == 4 and len(SL.conj_classes_of_subgroups(SL.complements(Qs))) == 1
# the further products jk = i, ki = j, kj = -i, ik = -j, and the eight matrices are distinct
neg = lambda g: m3(minus, g)
assert m3(qj, qk) == qi and m3(qk, qi) == qj and m3(qk, qj) == neg(qi) and m3(qi, qk) == neg(qj)
eight = [I2, minus, qi, neg(qi), qj, neg(qj), qk, neg(qk)]
assert len(set(eight)) == 8 and frozenset(eight) == Qs
assert all(m3(minus, g) == m3(g, minus) for g in SL.elts)
assert SL.conj(x, neg(qi)) == neg(qj) and SL.conj(x, neg(qj)) == neg(qk) and SL.conj(x, neg(qk)) == neg(qi)
# SL_2(F_3)/Z is isomorphic to A_4: f(q x^m) = alpha(qZ) c^m is a surjective homomorphism with kernel Z
alpha = {}
for g, v in ((I2, e4), (qi, y[1]), (qj, y[2]), (qk, y[3])):
    alpha[g] = alpha[neg(g)] = v
xpow = [I2, x, m3(x, x)]
cpow = [e4, c4, pmul(c4, c4)]
fmap = {}
for q in Qs:
    for mm in range(3):
        fmap[m3(q, xpow[mm])] = pmul(alpha[q], cpow[mm])
assert len(fmap) == 24
assert all(fmap[m3(g, h)] == pmul(fmap[g], fmap[h]) for g in SL.elts for h in SL.elts)
assert frozenset(fmap.values()) == A4 and frozenset(g for g in SL.elts if fmap[g] == e4) == {I2, minus}
done("x.grp.products.internal-semidirect-product.20")
# SL_2(F_3) is a semidirect product over Q and has a normal subgroup (its centre) with no complement
assert SL.complements(Qs) and SL.complements(frozenset([I2, minus])) == []
done("grp.products.eg-no-decomposition (the SL_2(F_3) sentence)")

# --- GL_n and SL_n: instances for the example and Exercise 9 ----------------------------
GL23 = Group([((2, 0), (0, 1)), ((1, 1), (0, 1)), ((1, 0), (1, 1))], m3, I2)
assert len(GL23) == 48
SL23 = frozenset(g for g in GL23.elts if det2(g, 3) == 1)
Dm = frozenset([I2, ((2, 0), (0, 1))])
assert GL23.is_normal(SL23) and SL23 & Dm == {I2} and GL23.product_set(SL23, Dm) == frozenset(GL23.elts)
assert not GL23.is_normal(Dm)
order2_normal = [Kk for Kk in GL23.normal_subgroups() if len(Kk) == 2]
assert order2_normal == [frozenset([I2, minus])] and minus in SL23
GL25 = Group([((2, 0), (0, 1)), ((1, 1), (0, 1)), ((1, 0), (1, 1))], m5, I2)
assert len(GL25) == 480
SLgens = [((1, 1), (0, 1)), ((1, 0), (1, 1))]
cent = [g for g in GL25.elts if all(m5(g, h) == m5(h, g) for h in SLgens)]
assert sorted(cent) == sorted(((a, 0), (0, a)) for a in range(1, 5))
assert sorted(a * a % 5 for a in range(1, 5)) == [1, 1, 4, 4]          # x -> x^2 is not injective on F_5^*
assert sorted(a ** 3 % 3 for a in range(1, 3)) == [1, 2]               # x -> x^3 is a bijection of F_3^*
print("instances only: GL_2(F_3), GL_2(F_5) for grp.products.eg-gl-by-diagonal and x.grp.products.internal-semidirect-product.09")
