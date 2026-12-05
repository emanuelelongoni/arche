"""Checks of the concrete claims in lessons/techniques/lift-from-a-quotient.md.

Run from the repository root:
    python3 lessons/techniques/checks/lift-from-a-quotient.py
Plain Python, standard library only.

Conventions. A finite group is built from a list of elements (or generators) and a
multiplication; it is then stored as a multiplication table on the indices 0..n-1.
Subgroups are frozensets of indices, listed by closing up joins of cyclic subgroups.
Quotients are built from cosets, and preimages by taking unions of cosets, by listing
elements. Nothing below uses the correspondence theorem: each claim about subgroups
above N is checked by listing the subgroups of G and of G/N separately and comparing.
Permutations are tuples p on 0..n-1 with p[i] the image of i; the product pq means
"p after q", as in the lesson.
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd


def done(unit, what=""):
    print("ok", unit, ("- " + what) if what else "")


# --- finite groups -------------------------------------------------------------------------
class Group:
    def __init__(self, elements, mul, e, name=""):
        self.name = name
        self.els = list(elements)
        self.idx = {g: i for i, g in enumerate(self.els)}
        self.n = len(self.els)
        self.e = self.idx[e]
        self.t = [[self.idx[mul(a, b)] for b in self.els] for a in self.els]
        self.inv = [next(j for j in range(self.n) if self.t[i][j] == self.e) for i in range(self.n)]
        self.ord = [self._order(i) for i in range(self.n)]
        self._subs = None

    @classmethod
    def generated(cls, gens, mul, e, name=""):
        seen, todo = {e}, [e]
        while todo:
            g = todo.pop()
            for x in gens:
                h = mul(g, x)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        return cls(sorted(seen, key=repr), mul, e, name)

    def _order(self, i):
        k, x = 1, i
        while x != self.e:
            x, k = self.t[x][i], k + 1
        return k

    def m(self, a, b):
        return self.t[a][b]

    def power(self, a, k):
        x = self.e
        for _ in range(k % self.ord[a]):
            x = self.t[x][a]
        return x

    def gen(self, S):
        H = {self.e}
        todo = [self.e]
        S = list(S)
        while todo:
            g = todo.pop()
            for s in S:
                h = self.t[g][s]
                if h not in H:
                    H.add(h)
                    todo.append(h)
        return frozenset(H)

    def subgroups(self):
        if self._subs is None:
            cyc = {self.gen([i]) for i in range(self.n)}
            subs = set(cyc)
            frontier = set(cyc)
            while frontier:
                new = set()
                for H in frontier:
                    for C in cyc:
                        if not C <= H:
                            J = self.gen(H | C)
                            if J not in subs:
                                new.add(J)
                subs |= new
                frontier = new
            self._subs = sorted(subs, key=lambda H: (len(H), sorted(H)))
        return self._subs

    def conj(self, g, H):
        return frozenset(self.t[self.t[g][h]][self.inv[g]] for h in H)

    def is_normal(self, H, within=None):
        within = range(self.n) if within is None else within
        return all(self.conj(g, H) == H for g in within)

    def normal_subgroups(self):
        return [H for H in self.subgroups() if self.is_normal(H)]

    def whole(self):
        return frozenset(range(self.n))

    def maximal_subgroups(self):
        props = [H for H in self.subgroups() if len(H) < self.n]
        return [H for H in props if not any(H < K for K in props)]

    def frattini(self):
        F = self.whole()
        for M in self.maximal_subgroups():
            F = F & M
        return F

    def derived(self):
        comms = [self.t[self.t[a][b]][self.t[self.inv[a]][self.inv[b]]] for a in range(self.n) for b in range(self.n)]
        return self.gen(comms)

    def centre(self):
        return frozenset(z for z in range(self.n) if all(self.t[z][g] == self.t[g][z] for g in range(self.n)))

    def is_abelian(self):
        return len(self.centre()) == self.n

    def coset(self, g, H):
        return frozenset(self.t[g][h] for h in H)

    def quotient(self, N):
        """Return (Q, proj): the quotient group G/N on coset labels, and proj[i] = label of iN."""
        assert self.is_normal(N)
        labels, proj = {}, [None] * self.n
        for g in range(self.n):
            c = self.coset(g, N)
            if c not in labels:
                labels[c] = len(labels)
            proj[g] = labels[c]
        reps = {}
        for g in range(self.n):
            reps.setdefault(proj[g], g)

        def mul(a, b):
            return proj[self.t[reps[a]][reps[b]]]

        Q = Group(range(len(labels)), mul, proj[self.e], self.name + "/N")
        return Q, proj

    def product_set(self, A, B):
        return frozenset(self.t[a][b] for a in A for b in B)

    def sub(self, H, name=""):
        """H as a group in its own right (elements are indices of self)."""
        return Group(sorted(H), lambda a, b: self.t[a][b], self.e, name)

    def order_stats(self, H=None):
        H = range(self.n) if H is None else H
        st = {}
        for h in H:
            st[self.ord[h]] = st.get(self.ord[h], 0) + 1
        return st


def preimage(proj, Hbar):
    return frozenset(i for i, c in enumerate(proj) if c in Hbar)


def image(proj, H):
    return frozenset(proj[h] for h in H)


def isomorphic(A, B):
    """Brute-force isomorphism test for small groups."""
    if A.n != B.n or A.order_stats() != B.order_stats() or A.is_abelian() != B.is_abelian():
        return False
    gens, H = [], frozenset([A.e])
    for g in sorted(range(A.n), key=lambda i: -A.ord[i]):
        if g not in H:
            gens.append(g)
            H = A.gen(gens)
        if len(H) == A.n:
            break
    # words: express every element as a product of generators
    word = {A.e: []}
    todo = [A.e]
    while todo:
        g = todo.pop(0)
        for k, s in enumerate(gens):
            h = A.t[g][s]
            if h not in word:
                word[h] = word[g] + [k]
                todo.append(h)
    cands = [[b for b in range(B.n) if B.ord[b] == A.ord[g]] for g in gens]
    for imgs in product(*cands):
        f = {}
        for g, w in word.items():
            x = B.e
            for k in w:
                x = B.t[x][imgs[k]]
            f[g] = x
        if len(set(f.values())) != A.n:
            continue
        if all(f[A.t[a][b]] == B.t[f[a]][f[b]] for a in range(A.n) for b in range(A.n)):
            return True
    return False


# --- standard groups -----------------------------------------------------------------------
def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0, f"C{n}")


def dihedral(n):
    """D_n of order 2n: (k, f) is r^k s^f, with s r s^{-1} = r^{-1}."""
    els = [(k, f) for f in (0, 1) for k in range(n)]
    return Group(els, lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % n, (x[1] + y[1]) % 2), (0, 0), f"D{n}")


def dicyclic(n):
    """Order 4n: a^k x^f with a^{2n} = e, x^2 = a^n, x a x^{-1} = a^{-1}. n = 2 gives Q_8."""
    def mul(x, y):
        k, f = x
        l, g = y
        return ((k + (-1) ** f * l + (n if f and g else 0)) % (2 * n), (f + g) % 2)
    els = [(k, f) for f in (0, 1) for k in range(2 * n)]
    return Group(els, mul, (0, 0), f"Dic{n}")


def pmul(p, q):
    return tuple(p[i] for i in q)


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i not in seen:
            j, L = i, 0
            while j not in seen:
                seen.add(j)
                j, L = p[j], L + 1
            s *= (-1) ** (L - 1)
    return s


def sym(n):
    return Group(sorted(permutations(range(n))), pmul, tuple(range(n)), f"S{n}")


def alt(n):
    return Group([p for p in sorted(permutations(range(n))) if sign(p) == 1], pmul, tuple(range(n)), f"A{n}")


def direct(A, B):
    els = [(a, b) for a in range(A.n) for b in range(B.n)]
    return Group(els, lambda x, y: (A.t[x[0]][y[0]], B.t[x[1]][y[1]]), (A.e, B.e), A.name + "x" + B.name)


def affine(p):
    """Maps x -> a x + b of F_p, as pairs (a, b); (a,b)(c,d) = (ac, ad + b)."""
    els = [(a, b) for a in range(1, p) for b in range(p)]
    return Group(els, lambda x, y: (x[0] * y[0] % p, (x[0] * y[1] + x[1]) % p), (1, 0), f"AGL1({p})")


def semidirect_cm(m, H, act):
    """C_m x| H with h acting on C_m as multiplication by act(h), a unit mod m."""
    els = [(a, h) for a in range(m) for h in range(H.n)]
    return Group(els, lambda x, y: ((x[0] + act(x[1]) * y[0]) % m, H.t[x[1]][y[1]]), (0, H.e), f"C{m}x|{H.name}")


def matmul3(X, Y):
    (a, b, c, d), (e, f, g, h) = X, Y
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)


def sl23():
    els = [M for M in product(range(3), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % 3 == 1]
    return Group(els, matmul3, (1, 0, 0, 1), "SL(2,3)")


C1, C2, C3, C4, C5, C6, C7, C8, C9 = (cyclic(k) for k in range(1, 10))
V4 = direct(C2, C2)
S3 = sym(3)
D4 = dihedral(4)
Q8 = dicyclic(2)
C4xC2 = direct(C4, C2)
C2cubed = direct(V4, C2)
ORDER_8 = [C8, C4xC2, C2cubed, D4, Q8]
SMALL = [C1, C2, C3, C4, V4, C5, C6, S3, C7] + ORDER_8  # every group of order at most 8
D6 = dihedral(6)
A4 = alt(4)
Dic3 = dicyclic(3)
C12 = cyclic(12)
C6xC2 = direct(C6, C2)
ORDER_12 = [C12, C6xC2, D6, A4, Dic3]
S4 = sym(4)
F20 = affine(5)

for X in ORDER_8:
    assert X.n == 8
for i, X in enumerate(ORDER_8):
    for Y in ORDER_8[i + 1:]:
        assert not isomorphic(X, Y)
for i, X in enumerate(ORDER_12):
    for Y in ORDER_12[i + 1:]:
        assert not isomorphic(X, Y)
assert isomorphic(D6, direct(S3, C2))


def subs_above(G, N):
    return [H for H in G.subgroups() if N <= H]


def find(G, pred):
    return [H for H in G.subgroups() if pred(H)]


def identify_s3(Q):
    return Q.n == 6 and not Q.is_abelian()


# =========================================================================================
# Three problems first (not units)
# Problem 1: normal subgroups of S4 with simple quotient.
def is_simple(Q):
    return Q.n > 1 and all(len(H) in (1, Q.n) for H in Q.normal_subgroups())


normals_s4 = S4.normal_subgroups()
assert sorted(len(N) for N in normals_s4) == [1, 4, 12, 24]
simple_quots = [len(N) for N in normals_s4 if len(N) < 24 and is_simple(S4.quotient(N)[0])]
assert simple_quots == [12]
# the criterion itself, in several groups: G/N simple iff no normal M strictly between N and G
for G in [S4, D4, Q8, D6, A4, Dic3, C12, direct(S3, C3)]:
    for N in G.normal_subgroups():
        if len(N) == G.n:
            continue
        between = [M for M in G.normal_subgroups() if N < M < G.whole()]
        assert is_simple(G.quotient(N)[0]) == (not between)
done("Problem 1", "S4/N simple only for N = A4; criterion checked in 8 groups")

# Problem 2: elements x + Z of Q/Z with 6x in Z are the k/6; (1/m)Z <= (1/n)Z iff m | n.
for b in range(1, 61):
    for a in range(b):
        x = Fraction(a, b)
        if (6 * x).denominator == 1:
            assert (x * 6).numerator == a * 6 // b and Fraction(int(6 * x), 6) == x
sixths = {Fraction(k, 6) for k in range(6)}
assert {Fraction(a, b) for b in range(1, 61) for a in range(b) if (6 * Fraction(a, b)).denominator == 1} == sixths
for m in range(1, 25):
    for n in range(1, 25):
        assert ((Fraction(1, m) / Fraction(1, n)).denominator == 1) == (n % m == 0)
done("Problem 2", "the subgroup of order 6 of Q/Z is {k/6}; inclusion of (1/m)Z in (1/n)Z iff m | n")

# Problem 3: for a group of order p^n and N normal of order p^k, normal subgroups of every
# order p^j (k <= j <= n) above N, and a chain of them.
D8 = dihedral(8)
Q16 = dicyclic(4)
C2xD4 = direct(C2, D4)
C4xC4 = direct(C4, C4)
C3xC9 = direct(C3, C9)
heis = None


def heisenberg3():
    els = list(product(range(3), repeat=3))
    return Group(els, lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3), (0, 0, 0), "Heis27")


heis = heisenberg3()
PGROUPS = ORDER_8 + [D8, Q16, C2xD4, C4xC4, C3xC9, heis, C9, direct(C3, C3)]
for G in PGROUPS:
    for N in G.normal_subgroups():
        orders_above = {len(H) for H in G.normal_subgroups() if N <= H}
        k = len(N)
        want = set()
        j = k
        while j <= G.n:
            want.add(j)
            j *= (2 if G.n % 2 == 0 else 3)
        assert want <= orders_above
done("Problem 3", f"normal subgroups of every admissible order above every normal N in {len(PGROUPS)} p-groups")

# =========================================================================================
# Worked instances
# eg-subgroups-above-the-centre-of-d6
Z = D6.centre()
assert len(Z) == 2
above = subs_above(D6, Z)
assert sorted(len(H) for H in above) == [2, 4, 4, 4, 6, 12]
assert sorted(len(H) for H in above if D6.is_normal(H)) == [2, 6, 12]
Q, proj = D6.quotient(Z)
assert identify_s3(Q) and isomorphic(Q, S3)
for H in above:
    Hb = image(proj, H)
    assert preimage(proj, Hb) == H and len(Hb) * 2 == len(H)
    assert (D6.n // len(H)) == Q.n // len(Hb)
    assert D6.is_normal(H) == Q.is_normal(Hb)
assert len(D6.subgroups()) == 16
assert all(Z <= H for H in D6.subgroups() if len(H) == 4)
assert len([H for H in D6.subgroups() if len(H) == 4]) == 3
# the three subgroups of order 4 are conjugate
fours = [H for H in D6.subgroups() if len(H) == 4]
assert all(any(D6.conj(g, fours[0]) == H for g in range(D6.n)) for H in fours)
# named elements: r = (1,0), s = (0,1); check the listed subgroups
r, s = D6.idx[(1, 0)], D6.idx[(0, 1)]


def el(G, word):
    x = G.e
    for g in word:
        x = G.t[x][g]
    return x


r3 = D6.power(r, 3)
listed = [frozenset([D6.e, r3]),
          frozenset([D6.e, r3, s, D6.t[r3][s]]),
          frozenset([D6.e, r3, D6.t[r][s], D6.t[D6.power(r, 4)][s]]),
          frozenset([D6.e, r3, D6.t[D6.power(r, 2)][s], D6.t[D6.power(r, 5)][s]]),
          D6.gen([r]),
          D6.whole()]
assert sorted(listed, key=lambda H: (len(H), sorted(H))) == sorted(above, key=lambda H: (len(H), sorted(H)))
done("tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6",
     "six subgroups above Z, orders 2,4,4,4,6,12, three normal; D6/Z is S3; 16 subgroups in all")

# eg-composition-series-through-a-normal-subgroup: S4 with N = V4.
V = [N for N in S4.normal_subgroups() if len(N) == 4][0]
A = [N for N in S4.normal_subgroups() if len(N) == 12][0]
Q, proj = S4.quotient(V)
assert isomorphic(Q, S3)
A3bar = [H for H in Q.subgroups() if len(H) == 3][0]
assert preimage(proj, A3bar) == A
chain = [S4.whole(), A, V]
two = [H for H in S4.subgroups() if len(H) == 2 and H < V][0]
chain += [two, frozenset([S4.e])]
factors = []
for big, small in zip(chain, chain[1:]):
    assert S4.is_normal(small, within=big)
    factors.append(len(big) // len(small))
assert factors == [2, 3, 2, 2]
# the general claim: for every normal N in S4, D4, A4, D6, a composition series of G/N lifts
for G in [S4, D4, A4, D6, Dic3]:
    for N in G.normal_subgroups():
        Q, proj = G.quotient(N)
        # every subnormal step in Q lifts to a subnormal step above N with the same index
        for Hb in Q.subgroups():
            for Kb in Q.subgroups():
                if Kb < Hb and Q.is_normal(Kb, within=Hb):
                    H, K = preimage(proj, Hb), preimage(proj, Kb)
                    assert G.is_normal(K, within=H) and len(H) // len(K) == len(Hb) // len(Kb)
                    QK = G.sub(H).quotient(frozenset(G.sub(H).idx[k] for k in K))[0]
                    QKb = Q.sub(Hb).quotient(frozenset(Q.sub(Hb).idx[k] for k in Kb))[0]
                    assert isomorphic(QK, QKb)
done("tech.lift-from-a-quotient.eg-composition-series-through-a-normal-subgroup",
     "S4 > A4 > V4 > C2 > 1 with factors 2,3,2,2; relative normality and factors lift in 5 groups")

# eg-sylow-from-a-central-element: G = C3 x S3, p = 3.
G = direct(C3, S3)
z = G.idx[(1, S3.e)]
assert G.ord[z] == 3 and z in G.centre()
Zs = G.gen([z])
Q, proj = G.quotient(Zs)
assert isomorphic(Q, S3)
P3bar = [H for H in Q.subgroups() if len(H) == 3]
assert len(P3bar) == 1
P = preimage(proj, P3bar[0])
assert len(P) == 9 and all(G.ord[x] in (1, 3) for x in P)
# the step in general: for p | |Z(G)|, a central z of order p, the preimage of a subgroup of
# order p^(a-1) of G/<z> has order p^a
for G in [direct(C3, S3), D6, Dic3, direct(C2, A4), direct(C5, D4), D4, Q8]:
    for p in (2, 3, 5):
        if G.n % p:
            continue
        pa = 1
        while G.n % (pa * p) == 0:
            pa *= p
        zs = [x for x in G.centre() if G.ord[x] == p]
        for x in zs:
            Q, proj = G.quotient(G.gen([x]))
            for Hb in Q.subgroups():
                if len(Hb) == pa // p:
                    assert len(preimage(proj, Hb)) == pa
assert S3.centre() == frozenset([S3.e])
done("tech.lift-from-a-quotient.eg-sylow-from-a-central-element",
     "C3 x S3: preimage of A3 has order 9; the lifting step in 7 groups")

# eg-maximal-subgroups-of-a-p-group
for G in PGROUPS:
    p = 2 if G.n % 2 == 0 else 3
    for M in G.maximal_subgroups():
        assert G.is_normal(M) and G.n // len(M) == p
    # maximal subgroups containing a normal N are the preimages of maximal subgroups of G/N
    for N in G.normal_subgroups():
        if len(N) == G.n:
            continue
        Q, proj = G.quotient(N)
        assert sorted(preimage(proj, Mb) for Mb in Q.maximal_subgroups()) == sorted(
            M for M in G.maximal_subgroups() if N <= M)
ZD4 = D4.centre()
assert len(ZD4) == 2 and all(ZD4 <= M for M in D4.maximal_subgroups()) and len(D4.maximal_subgroups()) == 3
assert all(len(M) == 4 for M in D4.maximal_subgroups())
# C_p x C_p: a central z lies outside some maximal subgroup
done("tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group",
     f"every maximal subgroup normal of index p in {len(PGROUPS)} p-groups; maximality lifts; D4")

# eg-maximal-subgroups-of-a-solvable-group: S4 with N = V4
maxs = S4.maximal_subgroups()
assert sorted(len(M) for M in maxs) == [6, 6, 6, 6, 8, 8, 8, 12]
for M in maxs:
    if V <= M:
        Q, proj = S4.quotient(V)
        Mb = image(proj, M)
        assert Mb in Q.maximal_subgroups() and Q.n // len(Mb) == S4.n // len(M)
    else:
        assert len(M) == 6 and len(M & V) == 1 and len(S4.product_set(M, V)) == 24
        assert S4.n // len(M) == len(V)
# the theorem in other solvable groups, and the case split with a minimal normal N
for G in [S4, A4, D6, Dic3, direct(S3, S3), affine(5), affine(7), direct(C2, A4)]:
    mins = [N for N in G.normal_subgroups() if len(N) > 1 and not any(1 < len(K) < len(N) and K < N for K in G.normal_subgroups())]
    for M in G.maximal_subgroups():
        idx = G.n // len(M)
        q = next(p for p in range(2, idx + 1) if idx % p == 0)
        x = idx
        while x % q == 0:
            x //= q
        assert x == 1
        for N in mins:
            if not N <= M:
                assert len(M & N) == 1 and idx == len(N)
done("tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group",
     "S4: indices 2,3,4 with the case split at V4; prime power indices in 8 solvable groups")

# =========================================================================================
# Where it fails
# false-lift-an-element-of-the-same-order
N = C4.gen([2])
Q, proj = C4.quotient(N)
coset = [g for g in range(4) if proj[g] == proj[1]]
assert Q.ord[proj[1]] == 2 and sorted(C4.ord[g] for g in coset) == [4, 4]
witnesses = []
for G in SMALL:
    if G.n > 4:
        continue
    for N in G.normal_subgroups():
        Q, proj = G.quotient(N)
        for g in range(G.n):
            k = Q.ord[proj[g]]
            if not any(G.ord[h] == k for h in range(G.n) if proj[h] == proj[g]):
                witnesses.append(G.name)
assert set(witnesses) == {"C4"}
Zq = Q8.centre()
Q, proj = Q8.quotient(Zq)
for g in range(8):
    if Q.ord[proj[g]] == 2:
        assert all(Q8.ord[h] == 4 for h in range(8) if proj[h] == proj[g])
done("tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order",
     "C4 is the only witness of order at most 4; Q8 cosets of order 2 hold only elements of order 4")

# false-a-subgroup-of-the-quotient-has-a-copy-upstairs
assert len(Zq) == 2 and Q8.order_stats() == {1: 1, 2: 1, 4: 6}
Q, proj = Q8.quotient(Zq)
assert isomorphic(Q, V4)
assert not any(isomorphic(Q8.sub(H), V4) for H in Q8.subgroups() if len(H) == 4)
nontriv = [H for H in Q8.subgroups() if len(H) > 1]
assert all(Zq <= H for H in nontriv)
# not an internal direct product of two non-trivial subgroups
assert not any(len(H & K) == 1 for H in nontriv for K in nontriv)
# <i> has no complement, though its image has one
i_sub = [H for H in Q8.subgroups() if len(H) == 4][0]
assert not any(len(K) == 2 and len(K & i_sub) == 1 for K in Q8.subgroups())
ib = image(proj, i_sub)
assert any(len(Kb) == 2 and len(Kb & ib) == 1 for Kb in Q.subgroups())
# smallest witness: no group of order at most 8 other than Q8
bad = []
for G in SMALL:
    for N in G.normal_subgroups():
        Q, proj = G.quotient(N)
        for Hb in Q.subgroups():
            QH = Q.sub(Hb)
            if not any(len(H) == len(Hb) and isomorphic(G.sub(H), QH) for H in G.subgroups()):
                bad.append(G.name)
assert set(bad) == {"Dic2"}
done("tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs",
     "Q8: no V4, not a direct product, <i> uncomplemented; no other group of order <= 8 is a witness")

# false-lift-over-a-subgroup-that-is-not-normal
H123 = A4.gen([A4.idx[cyc(4, (1, 2, 3))]])
assert len(H123) == 3 and not A4.is_normal(H123)
assert not any(len(K) == 6 for K in A4.subgroups())
bad = []
for G in [C4, V4] + ORDER_8 + ORDER_12:
    for H in G.subgroups():
        if G.n == 4 * len(H) and not any(H <= K and G.n == 2 * len(K) for K in G.subgroups()):
            bad.append(G.name)
            assert not G.is_normal(H)
assert set(bad) == {"A4"}
# the core of <(1 2 3)> in A4 is trivial
core = A4.whole()
for g in range(A4.n):
    core &= A4.conj(g, H123)
assert core == frozenset([A4.e])
done("tech.lift-from-a-quotient.false-lift-over-a-subgroup-that-is-not-normal",
     "A4 and <(1 2 3)>; no group of order 4, 8 or 12 other than A4 is a witness; core trivial")

# =========================================================================================
# Near techniques (not units)
for G in [S4, D4, Q8, A4, D6, Dic3, direct(S3, C3)]:
    for N in G.normal_subgroups():
        Q, _ = G.quotient(N)
        if Q.is_abelian():
            assert all(G.is_normal(H) for H in subs_above(G, N))
# follow a Sylow: P Sylow in the preimage H of a Sylow subgroup Qbar of G/N has PN/N = Qbar
for G in [S4, D6, A4, Dic3, affine(5), direct(S3, S3)]:
    for N in G.normal_subgroups():
        Q, proj = G.quotient(N)
        for p in (2, 3, 5):
            if Q.n % p:
                continue
            qa = 1
            while Q.n % (qa * p) == 0:
                qa *= p
            ga = 1
            while G.n % (ga * p) == 0:
                ga *= p
            for Qb in Q.subgroups():
                if len(Qb) == qa:
                    Hp = preimage(proj, Qb)
                    assert (G.n // len(Hp)) % p != 0
                    Ps = [P for P in G.subgroups() if P <= Hp and len(P) == ga]
                    assert Ps and all(image(proj, P) == Qb for P in Ps)
# S4 has trivial centre; orders 4, 8, 12, 24 above V4
assert len(S4.centre()) == 1
assert sorted({len(H) for H in subs_above(S4, V)}) == [4, 8, 12, 24]
done("Near techniques", "abelian quotient; Sylow subgroups inside preimages; S4 above V4")

# =========================================================================================
# Exercises
# 01: |N| = 5, G/N = D4, example C5 x D4
G = direct(C5, D4)
N = G.gen([G.idx[(1, D4.e)]])
Q, proj = G.quotient(N)
assert isomorphic(Q, D4)
ab = subs_above(G, N)
assert len(ab) == 10 and len(D4.subgroups()) == 10
cnt = {}
for H in ab:
    cnt[len(H)] = cnt.get(len(H), 0) + 1
assert cnt == {5: 1, 10: 5, 20: 3, 40: 1}
assert sorted(len(H) for H in ab if G.is_normal(H)) == [5, 10, 20, 20, 20, 40]
assert len(D4.normal_subgroups()) == 6
assert sorted(len(H) for H in D4.normal_subgroups()) == [1, 2, 4, 4, 4, 8]
done("x.tech.lift-from-a-quotient.01", "10 subgroups above N, orders 5, 10 (x5), 20 (x3), 40; 6 normal")

# 02: groups of order 24 have a subgroup of order 6; the ones built: C3 x| H (H of order 8
#     acting through +-1), S4, SL(2,3), C2 x A4
SL = sl23()
built24 = []
for H in ORDER_8:
    for K in [None] + [K for K in H.subgroups() if 2 * len(K) == 8]:
        built24.append(semidirect_cm(3, H, lambda h, K=K: 1 if (K is None or h in K) else -1))
built24 += [S4, SL, direct(C2, A4)]
assert len(built24) == 25
for G in built24:
    assert G.n == 24
    assert any(len(H) == 6 for H in G.subgroups())
    P3s = [P for P in G.subgroups() if len(P) == 3]
    assert len(P3s) in (1, 4)
    if len(P3s) == 4:
        P = P3s[0]
        assert len([g for g in range(24) if G.conj(g, P) == P]) == 6
hyp = [G for G in built24 if any(len(N) == 4 and isomorphic(G.quotient(N)[0], S3) for N in G.normal_subgroups())]
assert S4 in hyp and len(hyp) >= 2
P = S4.gen([S4.idx[cyc(4, (1, 2, 3))]])
NP = frozenset(g for g in range(24) if S4.conj(g, P) == P)
assert NP == frozenset(g for g in range(24) if S4.els[g][3] == 3)
done("x.tech.lift-from-a-quotient.02", f"a subgroup of order 6 in all {len(built24)} groups of order 24 built; S4 normaliser")

# 03: intermediate subgroups in finite abelian groups; the example in C4 x C6
for G in [direct(C4, C6), direct(C2, C12), C4xC4, direct(C2, direct(C2, C6))]:
    subs = G.subgroups()
    for H in subs:
        for K in subs:
            if H <= K:
                idx = len(K) // len(H)
                for d in range(1, idx + 1):
                    if idx % d == 0:
                        assert any(H <= L <= K and len(L) == d * len(H) for L in subs)
G = direct(C4, C6)
H = G.gen([G.idx[(2, 0)]])
L = G.gen([G.idx[(1, 0)], G.idx[(0, 3)]])
assert len(H) == 2 and len(L) == 8 and H <= L
done("x.tech.lift-from-a-quotient.03", "every divisor of [K:H] occurs, in 4 abelian groups; the example")

# 04: |N| = 4, gN of order 3: |g| in {3, 6, 12}, and g^4 has order 3 and lies in gN
seen4 = set()
for G in [C12, C6xC2, A4, S4, direct(C3, C4), direct(C3, V4), direct(C3, Q8), direct(C3, D4), affine(5), direct(C4, S3), SL]:
    for N in G.normal_subgroups():
        if len(N) != 4:
            continue
        Q, proj = G.quotient(N)
        for g in range(G.n):
            if Q.ord[proj[g]] == 3:
                seen4.add(G.ord[g])
                g4 = G.power(g, 4)
                assert proj[g4] == proj[g] and G.ord[g4] == 3
assert seen4 == {3, 6, 12}
N = C12.gen([3])
assert sorted(N) == [0, 3, 6, 9]
Q, proj = C12.quotient(N)
for g, o in ((4, 3), (10, 6), (1, 12)):
    assert Q.ord[proj[g]] == 3 and C12.ord[g] == o
assert C12.power(1, 4) == 4
done("x.tech.lift-from-a-quotient.04", "orders {3, 6, 12} all occur; g^4 has order 3 in gN; C12 examples")

# 05: groups of order 56 with a normal Sylow 7-subgroup are C7 x| H with H of order 8 acting by +-1;
#     the group (C2)^3 x| C7 has no subgroup of order 14 or 28
count56 = 0
for H in ORDER_8:
    for K in [None] + [K for K in H.subgroups() if 2 * len(K) == 8]:
        G = semidirect_cm(7, H, lambda h, K=K: 1 if (K is None or h in K) else -1)
        assert G.n == 56
        Ps = [P for P in G.subgroups() if len(P) == 7]
        assert len(Ps) == 1
        assert {len(X) for X in G.subgroups()} == {1, 2, 4, 7, 8, 14, 28, 56}
        assert {len(X) for X in subs_above(G, Ps[0])} == {7, 14, 28, 56}
        count56 += 1
assert count56 == 22


def f8_by_c7():
    # F_8 = F_2[x]/(x^3 + x + 1), as bit vectors; C7 acts by multiplication by x
    def mulx(v, k):
        for _ in range(k % 7):
            v = ((v << 1) & 7) ^ (0b011 if v & 4 else 0)
        return v
    els = [(v, k) for v in range(8) for k in range(7)]
    return Group(els, lambda a, b: (a[0] ^ mulx(b[0], a[1]), (a[1] + b[1]) % 7), (0, 0), "C2^3x|C7")


F56 = f8_by_c7()
assert F56.n == 56 and len([P for P in F56.subgroups() if len(P) == 7]) == 8
assert not any(len(X) in (14, 28) for X in F56.subgroups())
assert len([g for g in range(56) if F56.ord[g] == 7]) == 48
done("x.tech.lift-from-a-quotient.05", f"all {count56} products C7 x| H have subgroups of the 8 orders; (C2)^3 x| C7 lacks 14 and 28")

# 06: S3 with N = A3, p = 2
N = [H for H in S3.normal_subgroups() if len(H) == 3][0]
Q, proj = S3.quotient(N)
assert Q.n == 2 and len([P for P in S3.subgroups() if len(P) == 2]) == 3
assert not any(S3.is_normal(P) for P in S3.subgroups() if len(P) == 2)
for G in SMALL:
    if G.n < 6:
        assert G.is_abelian()
# the variant with N a p-group is true (instances)
for G in [S4, D4, D6, Dic3, A4, direct(C3, S3), affine(5), SL]:
    for N in G.normal_subgroups():
        for p in (2, 3, 5):
            pk = len(N)
            while pk % p == 0:
                pk //= p
            if pk != 1 or len(N) == 1:
                continue
            Q, proj = G.quotient(N)
            qa = 1
            while Q.n % (qa * p) == 0:
                qa *= p
            normal_syl = [X for X in Q.normal_subgroups() if len(X) == qa]
            if normal_syl:
                ga = 1
                while G.n % (ga * p) == 0:
                    ga *= p
                assert any(len(X) == ga for X in G.normal_subgroups())
done("x.tech.lift-from-a-quotient.06", "S3/A3 has a normal Sylow 2-subgroup, S3 none; the p-group variant in 8 groups")

# 07: normal maximal subgroups have prime index; S3 has a non-normal maximal subgroup of index 3
groups07 = PGROUPS + [C12, C6xC2, Dic3, D6, A4, S4, F20, S3, SL, direct(C3, S3)]
for G in groups07:
    for M in G.maximal_subgroups():
        if G.is_normal(M):
            idx = G.n // len(M)
            assert all(idx % k for k in range(2, idx))
assert any(not S3.is_normal(M) and S3.n // len(M) == 3 for M in S3.maximal_subgroups())
assert all(D4.is_normal(M) and len(M) == 4 for M in D4.maximal_subgroups())
done("x.tech.lift-from-a-quotient.07", f"normal maximal subgroups have prime index in {len(groups07)} groups; S3; D4")

# 08: C6 and S3 above a subgroup of order 3; the statement in several groups
N = [H for H in S3.normal_subgroups() if len(H) == 3][0]
assert S3.quotient(N)[0].n == 2 and not S3.is_abelian() and not N <= S3.centre()
N6 = C6.gen([2])
assert len(N6) == 3 and N6 <= C6.centre()
assert len(subs_above(C6, N6)) == 2 and len(subs_above(S3, N)) == 2
for G in [D4, Q8, C4xC2, D6, Dic3, direct(C3, S3), C12, S4, A4]:
    Zg = G.centre()
    for N in G.subgroups():
        if N <= Zg:
            Q, _ = G.quotient(N)
            if any(Q.ord[q] == Q.n for q in range(Q.n)):
                assert G.is_abelian()
done("x.tech.lift-from-a-quotient.08", "C6 and S3 compared; central N with cyclic quotient only in abelian groups, 9 groups")

# 09: K normal of index 6
for G in [S3, S4, direct(S3, C2), direct(C3, S3), C12, D6, direct(C5, S3), Dic3]:
    for K in G.normal_subgroups():
        if G.n != 6 * len(K):
            continue
        assert any(K <= H and G.n == 2 * len(H) and G.is_normal(H) for H in G.subgroups())
        assert any(K <= H and G.n == 3 * len(H) for H in G.subgroups())
assert not any(len(H) == 2 and S3.is_normal(H) for H in S3.subgroups())
assert sorted(S4.n // len(N) for N in S4.normal_subgroups()) == [1, 2, 6, 24]
done("x.tech.lift-from-a-quotient.09", "(a), (b) for every normal K of index 6 in 8 groups; (c) fails in S3 and S4")

# 10: C12 with a = 4, N = <4>, b = 2: bN has order 2, b has order 6
N = C12.gen([4])
Q, proj = C12.quotient(N)
assert sorted(N) == [0, 4, 8] and Q.n == 4 and Q.ord[proj[2]] == 2 and C12.ord[2] == 6
assert sorted(C12.ord[h] for h in range(12) if proj[h] == proj[2]) == [2, 6, 6]
assert C12.ord[4] == 3 and C12.power(2, 3) == 6 and C12.ord[6] == 2
done("x.tech.lift-from-a-quotient.10", "C12, N = <4>: the coset 2 + N has elements of orders 6, 2, 6; repair gives 6")

# 11: Phi(G)N/N <= Phi(G/N); equality fails in AGL(1,5) with N of order 5; the valid orders
assert F20.n == 20 and len(F20.frattini()) == 1
N5 = [N for N in F20.normal_subgroups() if len(N) == 5][0]
assert N5 == frozenset(F20.idx[(1, b)] for b in range(5))
Q, proj = F20.quotient(N5)
assert isomorphic(Q, C4) and len(Q.frattini()) == 2
stabs = [frozenset(g for g in range(20) if (F20.els[g][0] * x + F20.els[g][1]) % 5 == x) for x in range(5)]
assert all(len(S) == 4 and S in F20.maximal_subgroups() and not N5 <= S for S in stabs)
for G in [F20, S4, D4, Q8, D6, Dic3, A4, direct(C2, D4), C8, C12, affine(7), D8, Q16]:
    PhiG = G.frattini()
    for N in G.normal_subgroups():
        if len(N) == G.n:
            continue
        Q, proj = G.quotient(N)
        assert image(proj, PhiG) <= Q.frattini()
        assert G.gen(PhiG | N) == G.product_set(PhiG, N)
        assert sorted(preimage(proj, Mb) for Mb in Q.maximal_subgroups()) == sorted(
            M for M in G.maximal_subgroups() if N <= M)
        if N <= PhiG:
            assert image(proj, PhiG) == Q.frattini()
# lines: 3 = take Mbar and M; 8 = M maximal, contains N; 6 = Phi(G) <= M; 4 = Phi(G)N a subgroup;
# 1 = Phi(G)N/N <= Mbar; 5 = conclude. Lines 2 and 7 are false.
needs = {3: set(), 8: {3}, 6: {3, 8}, 4: set(), 1: {3, 8, 6, 4}, 5: {1, 3}}
valid = [o for o in permutations(needs) if all(o.index(d) < o.index(x) for x in o for d in needs[x])]
assert sorted(valid) == sorted([(4, 3, 8, 6, 1, 5), (3, 4, 8, 6, 1, 5), (3, 8, 4, 6, 1, 5), (3, 8, 6, 4, 1, 5)])
done("x.tech.lift-from-a-quotient.11", "inclusion in 13 groups, equality when N <= Phi(G); F20 against lines 2 and 7; 4 orders")

# 12: (a) orders; (b) S3; (c) V4
N = [H for H in S3.normal_subgroups() if len(H) == 3][0]
assert S3.sub(N).is_abelian() and S3.quotient(N)[0].is_abelian() and not S3.is_abelian()
N = V4.gen([V4.idx[(1, 0)]])
assert len(N) == 2 and V4.quotient(N)[0].n == 2 and not any(V4.ord[g] == 4 for g in range(4))
done("x.tech.lift-from-a-quotient.12", "S3 and V4 witnesses")

# 13: a finite solvable group has a normal subgroup of prime index, containing G'
assert len(S4.derived()) == 12 and A4.derived() == [N for N in A4.normal_subgroups() if len(N) == 4][0]
for G in [S4, A4, D6, Dic3, F20, affine(7), direct(S3, S3), D4, Q8, S3, SL]:
    Gd = G.derived()
    assert len(Gd) < G.n
    assert any(Gd <= H and len(H) < G.n and all((G.n // len(H)) % k for k in range(2, G.n // len(H)))
               for H in G.normal_subgroups())
A5 = alt(5)
assert len(A5.derived()) == 60 and sorted(len(N) for N in A5.normal_subgroups()) == [1, 60]
done("x.tech.lift-from-a-quotient.13", "G' proper, normal subgroup of prime index above it, in 11 solvable groups; A5 simple")

# 14: SL(2,3)
assert SL.n == 24 and SL.order_stats() == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}
Qs = frozenset(g for g in range(24) if SL.ord[g] in (1, 2, 4))
assert Qs in SL.subgroups() and SL.is_normal(Qs) and isomorphic(SL.sub(Qs), Q8)
assert not any(len(H) == 12 for H in SL.subgroups())
assert not any(SL.t[x][y] == SL.t[y][x] for x in range(24) for y in range(24) if SL.ord[x] == 4 and SL.ord[y] == 3)
assert sorted({len(H) for H in subs_above(SL, Qs)}) == [8, 24]
done("x.tech.lift-from-a-quotient.14", "SL(2,3): element orders, Q normal and = Q8, no subgroup of order 12")


# 15: a_d >= b_d, with the values for S4/V4 and D4/Z; equality for normal Hall subgroups
def counts(G, N):
    Q, proj = G.quotient(N)
    out = {}
    for d in range(1, Q.n + 1):
        if Q.n % d == 0:
            a = len([H for H in G.subgroups() if len(H) == d * len(N)])
            b = len([H for H in Q.subgroups() if len(H) == d])
            assert a >= b
            assert b == len([H for H in G.subgroups() if len(H) == d * len(N) and N <= H])
            out[d] = (a, b)
    return out


assert counts(S4, V) == {1: (7, 1), 2: (3, 3), 3: (1, 1), 6: (1, 1)}
assert counts(D4, D4.centre()) == {1: (5, 1), 2: (3, 3), 4: (1, 1)}
assert D4.frattini() == D4.centre()
fours = [H for H in S4.subgroups() if len(H) == 4]
assert len([H for H in fours if len(set(S4.ord[h] for h in H)) == 3]) == 3  # cyclic: orders 1, 2, 4
groups15 = [S4, D4, Q8, A4, D6, Dic3, F20, direct(S3, S3), direct(C3, S3), C12, affine(7)]
for G in groups15:
    for N in G.normal_subgroups():
        c = counts(G, N)
        if gcd(len(N), G.n // len(N)) == 1:
            assert all(a == b for a, b in c.values())
done("x.tech.lift-from-a-quotient.15", f"a_d >= b_d for every normal N in {len(groups15)} groups; S4/V4 and D4/Z tables; equality for normal Hall N")
