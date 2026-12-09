"""Checks of the concrete claims in 10-semidirect-families.md.

Run from the cluster directory: python3 checks/semidirect_families.py
Plain Python, standard library only. Each block names the unit whose claims it asserts.
Where the unit's claim is general (all n, all q, all abelian A) the block checks instances
only, and the lesson's Check record says so. Points are numbered from 0 here and, for
permutations of 1..n, from 1 in the lesson. Permutations compose right to left, as in
the lesson: pmul(s, t) is s after t.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd


def done(unit, note=""):
    print("ok", unit, note)


# --- finite groups given by generators and a multiplication ---------------------------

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
    def __init__(self, gens, mul, e, elts=None):
        self.mul, self.e = mul, e
        self.elts = sorted(elts) if elts is not None else sorted(closure(list(gens), mul, e))
        self.set = frozenset(self.elts)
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

    def comm(self, x, y):
        return self.mul(self.mul(x, y), self.mul(self.inv(x), self.inv(y)))

    def gen(self, *gs):
        return closure(list(gs), self.mul, self.e)

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def centre(self):
        return frozenset(z for z in self.elts if all(self.mul(z, g) == self.mul(g, z) for g in self.elts))

    def is_abelian(self):
        return len(self.centre()) == len(self)

    def classes(self):
        seen, out = set(), []
        for x in self.elts:
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in self.elts)
                seen |= c
                out.append(c)
        return out

    def is_normal(self, N):
        return all(self.conj(g, n) in N for g in self.elts for n in N)

    def subgroups(self):
        if self._subs is None:
            cyc = {self.gen(g) for g in self.elts}
            subs, frontier = set(cyc), set(cyc)
            while frontier:
                new = set()
                for A in frontier:
                    for C in cyc:
                        if not C <= A:
                            B = closure(list(A | C), self.mul, self.e)
                            if B not in subs:
                                new.add(B)
                subs |= new
                frontier = new
            subs.add(frozenset([self.e]))
            self._subs = subs
        return self._subs

    def normal_subgroups(self):
        return [N for N in self.subgroups() if self.is_normal(N)]

    def derived(self):
        return closure([self.comm(x, y) for x in self.elts for y in self.elts], self.mul, self.e)

    def order_stats(self):
        out = {}
        for g in self.elts:
            k = self.order(g)
            out[k] = out.get(k, 0) + 1
        return out

    def class_sizes(self):
        return sorted(len(c) for c in self.classes())


def pmul(s, t):
    return tuple(s[t[i]] for i in range(len(t)))


def P(n, *cycles):
    """Permutation of 0..n-1 from cycles written with points 1..n."""
    img = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            img[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def ident(n):
    return tuple(range(n))


def sign(p):
    n, seen, s = len(p), set(), 1
    for i in range(n):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            if length % 2 == 0:
                s = -s
    return s


def sym(n):
    return Group(None, pmul, ident(n), elts=list(permutations(range(n))))


def is_iso_by_invariants(G, H):
    return len(G) == len(H) and G.order_stats() == H.order_stats() and G.class_sizes() == H.class_sizes()


# --- the dihedral group D_n as permutations of Z/n ------------------------------------

def dihedral(n):
    r = tuple((x + 1) % n for x in range(n))
    s = tuple((-x) % n for x in range(n))
    G = Group([r, s], pmul, ident(n))
    return G, r, s


def power(G, g, k):
    x = G.e
    if k < 0:
        g, k = G.inv(g), -k
    for _ in range(k):
        x = G.mul(x, g)
    return x


def rs(G, r, s, i, j):
    return G.mul(power(G, r, i), power(G, s, j))


# --- semidirect product A x| C_2 with inversion, A = Z/m1 x ... x Z/mk ------------------

def gen_dihedral(mods):
    A = list(product(*[range(m) for m in mods]))

    def add(a, b):
        return tuple((x + y) % m for x, y, m in zip(a, b, mods))

    def neg(a):
        return tuple((-x) % m for x, m in zip(a, mods))

    def mul(x, y):
        (a, j), (b, k) = x, y
        return (add(a, b if j == 0 else neg(b)), (j + k) % 2)

    zero = tuple(0 for _ in mods)
    G = Group(None, mul, (zero, 0), elts=[(a, j) for a in A for j in (0, 1)])
    return G, A, add, neg, zero


# --- finite fields F_q for small q --------------------------------------------------------

class Field:
    """F_q with q = p^k, elements 0..q-1 read as base-p digit vectors (polynomials in a root)."""

    def __init__(self, p, k, modulus):
        # modulus: coefficients of the monic irreducible, low degree first, length k + 1
        self.p, self.k, self.q = p, k, p ** k
        self.modulus = modulus
        self.elts = list(range(self.q))

    def vec(self, a):
        return [(a // self.p ** i) % self.p for i in range(self.k)]

    def num(self, v):
        return sum(c * self.p ** i for i, c in enumerate(v))

    def add(self, a, b):
        return self.num([(x + y) % self.p for x, y in zip(self.vec(a), self.vec(b))])

    def neg(self, a):
        return self.num([(-x) % self.p for x in self.vec(a)])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        u, v = self.vec(a), self.vec(b)
        prod = [0] * (2 * self.k - 1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                prod[i + j] = (prod[i + j] + x * y) % self.p
        for d in range(len(prod) - 1, self.k - 1, -1):
            c = prod[d]
            if c:
                for i in range(self.k + 1):
                    prod[d - self.k + i] = (prod[d - self.k + i] - c * self.modulus[i]) % self.p
        return self.num(prod[: self.k])

    def inv(self, a):
        for b in self.elts:
            if self.mul(a, b) == 1:
                return b
        raise ZeroDivisionError

    def mult_order(self, a):
        k, x = 1, a
        while x != 1:
            x, k = self.mul(x, a), k + 1
        return k


FIELDS = {
    2: Field(2, 1, [0, 1]),
    3: Field(3, 1, [0, 1]),
    4: Field(2, 2, [1, 1, 1]),      # x^2 + x + 1
    5: Field(5, 1, [0, 1]),
    7: Field(7, 1, [0, 1]),
    8: Field(2, 3, [1, 1, 0, 1]),   # x^3 + x + 1
    9: Field(3, 2, [1, 0, 1]),      # x^2 + 1
    11: Field(11, 1, [0, 1]),
}
for q, F in FIELDS.items():
    # sanity: a field (every non-zero element invertible)
    for a in F.elts[1:]:
        F.inv(a)


def affine(F):
    """Aff(F) as pairs (a, b) meaning x -> a x + b, product = composition."""

    def mul(f, g):
        (a, b), (c, d) = f, g
        return (F.mul(a, c), F.add(F.mul(a, d), b))

    elts = [(a, b) for a in F.elts[1:] for b in F.elts]
    return Group(None, mul, (1, 0), elts=elts)


def apply_aff(F, f, x):
    a, b = f
    return F.add(F.mul(a, x), b)


def aff_perm(F, f):
    return tuple(apply_aff(F, f, x) for x in F.elts)


# =====================================================================================
# grp.products.pair-pentagon-and-affine-maps-of-z5
# =====================================================================================
F5 = FIELDS[5]
A5ff = affine(F5)
assert len(A5ff) == 20
D5_in = [f for f in A5ff.elts if f[0] in (1, 4)]
assert len(D5_in) == 10
# D_5 as symmetries of the pentagon with corners Z/5: rotation x -> x + 1, reflection x -> -x
D5, r5, s5 = dihedral(5)
assert set(D5.elts) == {aff_perm(F5, f) for f in D5_in}
# composition rule (a x + b) o (c x + d) = a c x + (a d + b)
for f in A5ff.elts:
    for g in A5ff.elts:
        assert aff_perm(F5, A5ff.mul(f, g)) == pmul(aff_perm(F5, f), aff_perm(F5, g))
# fixed points: translations other than e fix nothing; every other map fixes exactly one point
for f in A5ff.elts:
    fixed = [x for x in F5.elts if apply_aff(F5, f, x) == x]
    if f == (1, 0):
        assert len(fixed) == 5
    elif f[0] == 1:
        assert fixed == []
    else:
        assert len(fixed) == 1
        assert fixed[0] == F5.mul(f[1], F5.inv(F5.sub(1, f[0])))
# x -> 2x + 1 fixes 4 and has order 4
assert [x for x in range(5) if (2 * x + 1) % 5 == x] == [4] and A5ff.order((2, 1)) == 4
# the reflection x -> -x + b fixes the corner 3b
for b in range(5):
    assert [x for x in range(5) if (-x + b) % 5 == x] == [(3 * b) % 5]
# conjugating x -> x + 1 by x -> a x + b gives x -> x + a
for f in A5ff.elts:
    assert A5ff.conj(f, (1, 1)) == (1, f[0])
# the translations are normal in both; the orders
T5 = frozenset((1, b) for b in range(5))
assert A5ff.is_normal(T5) and A5ff.is_normal(T5) and D5.is_normal(D5.gen(r5))
assert D5.order_stats() == {1: 1, 5: 4, 2: 5}
assert A5ff.order_stats() == {1: 1, 5: 4, 2: 5, 4: 10}
assert sorted(f for f in A5ff.elts if A5ff.order(f) == 2) == [(4, b) for b in range(5)]
# D_5 has index 2, so it is normal; the quotients by the translations have orders 2 and 4
assert len(A5ff) // len(D5_in) == 2 and A5ff.is_normal(frozenset(D5_in))
done("grp.products.pair-pentagon-and-affine-maps-of-z5")

# =====================================================================================
# grp.products.dihedral-as-semidirect (instances n = 3..12) and its two proofs
# =====================================================================================
for n in range(3, 13):
    G, r, s = dihedral(n)
    assert len(G) == 2 * n
    assert G.order(r) == n and G.order(s) == 2 and G.conj(s, r) == G.inv(r)
    forms = {rs(G, r, s, i, j): (i, j) for i in range(n) for j in range(2)}
    assert len(forms) == 2 * n and set(forms) == set(G.elts)
    for (i, j), (k, l) in product(product(range(n), range(2)), repeat=2):
        lhs = G.mul(rs(G, r, s, i, j), rs(G, r, s, k, l))
        assert lhs == rs(G, r, s, (i + (-1) ** j * k) % n, (j + l) % 2)
    for i in range(n):
        assert G.order(rs(G, r, s, i, 0)) == n // gcd(i, n)
        assert G.order(rs(G, r, s, i, 1)) == 2
    # s is not a power of r
    assert s not in G.gen(r)
done("grp.products.dihedral-as-semidirect", "(n = 3..12)")

# small n: C_1 x| C_2 = C_2 and C_2 x| C_2 = V_4, inversion being the identity there
for m, size in ((1, 2), (2, 4)):
    G, *_ = gen_dihedral([m])
    assert len(G) == size and G.is_abelian() and all(G.order(g) <= 2 for g in G.elts)
done("grp.products.dihedral-as-semidirect", "(n = 1, 2)")

# =====================================================================================
# grp.products.generalised-dihedral (instances)
# =====================================================================================
for mods in ([2], [3], [4], [5], [6], [2, 2], [2, 4], [3, 3], [2, 2, 2], [4, 4], [2, 6]):
    G, A, add, neg, zero = gen_dihedral(mods)
    outside = [(a, 1) for a in A]
    assert all(G.order(x) == 2 for x in outside)
    exp2 = all(add(a, a) == zero for a in A)
    assert G.is_abelian() == exp2
    if not exp2:
        assert G.centre() == frozenset((a, 0) for a in A if add(a, a) == zero)
    # (0,1) conjugates (a,0) to (-a,0)
    assert all(G.conj((zero, 1), (a, 0)) == (neg(a), 0) for a in A)
    # the involutions outside A form [A : 2A] classes, the class of (a,1) being (a + 2A) x {1}
    twoA = {add(a, a) for a in A}
    for a in A:
        cls = {G.conj(g, (a, 1)) for g in G.elts}
        assert cls == {(add(a, t), 1) for t in twoA}
done("grp.products.generalised-dihedral", "(eleven groups A)")

# =====================================================================================
# grp.products.affine-group: composition, matrices, AGL_n
# =====================================================================================
for q in (5, 7):
    F = FIELDS[q]
    G = affine(F)
    assert len(G) == q * (q - 1)
    for (a, b), (c, d) in product(G.elts, repeat=2):
        M = [[a, b], [0, 1]]
        N = [[c, d], [0, 1]]
        MN = [[sum(M[i][k] * N[k][j] for k in range(2)) % q for j in range(2)] for i in range(2)]
        e, f = G.mul((a, b), (c, d))
        assert MN == [[e, f], [0, 1]]
done("grp.products.affine-group", "(composition and matrices, q = 5, 7)")

# =====================================================================================
# grp.products.affine-group-classes (q = 2, 3, 4, 5, 7, 8, 9, 11) and its proofs
# =====================================================================================
for q, F in FIELDS.items():
    G = affine(F)
    assert len(G) == q * (q - 1)
    for f in G.elts:
        a, b = f
        fixed = [x for x in F.elts if apply_aff(F, f, x) == x]
        if a != 1:
            assert fixed == [F.mul(b, F.inv(F.sub(1, a)))]
        elif b != 0:
            assert fixed == []
    # conjugation formula f_{c,d} f_{a,b} f_{c,d}^{-1} = f_{a, c b + d (1 - a)}
    for (c, d) in G.elts:
        for (a, b) in G.elts:
            assert G.conj((c, d), (a, b)) == (a, F.add(F.mul(c, b), F.mul(d, F.sub(1, a))))
    cls = G.classes()
    assert len(cls) == q
    expected = {frozenset([(1, 0)])}
    if q > 1:
        expected.add(frozenset((1, b) for b in F.elts[1:]))
    for a in F.elts[2:]:
        expected.add(frozenset((a, b) for b in F.elts))
    assert set(cls) == expected
    # an element with multiplier a != 1 has the order of a; a non-identity translation has order p
    for (a, b) in G.elts:
        if a != 1:
            assert G.order((a, b)) == F.mult_order(a)
        elif b != 0:
            assert G.order((a, b)) == F.p
    # Proof B: the centraliser of a map with multiplier a != 1 is the stabiliser of its fixed point,
    # of order q - 1 and abelian; the centraliser of a non-identity translation is T
    T = frozenset((1, b) for b in F.elts)
    for f in G.elts:
        a, b = f
        cent = frozenset(g for g in G.elts if G.mul(g, f) == G.mul(f, g))
        if a != 1:
            x0 = F.mul(b, F.inv(F.sub(1, a)))
            stab = frozenset(g for g in G.elts if apply_aff(F, g, x0) == x0)
            assert cent == stab and len(stab) == q - 1
            assert all(G.mul(g, h) == G.mul(h, g) for g in stab for h in stab)
        elif b != 0:
            assert cent == T
    # the composition rule gives f_{a,0} t_b f_{a,0}^{-1} = t_{ab} and f_{a,b} = t_b f_{a,0}
    for (a, b) in G.elts:
        assert G.mul((1, b), (a, 0)) == (a, b)
        assert G.conj((a, 0), (1, b)) == (1, F.mul(a, b))
        assert G.inv((a, b)) == (F.inv(a), F.neg(F.mul(F.inv(a), b)))
done("grp.products.affine-group-classes", "(both proofs; q = 2, 3, 4, 5, 7, 8, 9, 11)")

# =====================================================================================
# grp.products.sn-as-semidirect and its proofs
# =====================================================================================
for n in range(2, 7):
    S = sym(n) if n <= 5 else None
    elts = list(permutations(range(n)))
    An = frozenset(p for p in elts if sign(p) == 1)
    assert len(An) * 2 == len(elts)
    odd_invol = [p for p in elts if sign(p) == -1 and pmul(p, p) == ident(n)]
    assert odd_invol and all(p not in An for p in odd_invol)
    if n >= 3:
        # Z(S_n) trivial: for each non-identity sigma some transposition fails to commute
        for sg in elts:
            if sg != ident(n):
                assert any(pmul(sg, t) != pmul(t, sg) for t in elts if sum(1 for i in range(n) if t[i] != i) == 2)
        # an odd involution is not central, so <t> is not normal
        for t in odd_invol:
            assert any(pmul(pmul(g, t), tuple(sorted(range(n), key=lambda i: g[i]))) != t for g in elts)
done("grp.products.sn-as-semidirect", "(part 1, n = 2..6)")

S4 = sym(4)
V = frozenset([ident(4), P(4, (1, 2), (3, 4)), P(4, (1, 3), (2, 4)), P(4, (1, 4), (2, 3))])
Pst = frozenset(p for p in S4.elts if p[3] == 3)
assert S4.is_normal(V) and len(Pst) == 6 and V & Pst == {ident(4)}
assert all(p[i] != i for p in V - {ident(4)} for i in range(4))
assert {S4.mul(v, h) for v in V for h in Pst} == S4.set
A4 = frozenset(p for p in S4.elts if sign(p) == 1)
c = P(4, (1, 2, 3))
C3 = S4.gen(c)
assert V <= A4 and {S4.mul(v, h) for v in V for h in C3} == A4 and V & C3 == {ident(4)}
assert A4 & Pst == C3
# the three pairings; pairing j pairs 4 with j
pairings = {1: frozenset([frozenset([0, 3]), frozenset([1, 2])]),
            2: frozenset([frozenset([0, 2]), frozenset([1, 3])]),
            3: frozenset([frozenset([0, 1]), frozenset([2, 3])])}
inv_pair = {v: k for k, v in pairings.items()}


def act_on_pairings(g):
    return tuple(inv_pair[frozenset(frozenset(g[i] for i in pr) for pr in pairings[j])] for j in (1, 2, 3))


images = {act_on_pairings(g) for g in S4.elts}
assert len(images) == 6
kernel = frozenset(g for g in S4.elts if act_on_pairings(g) == (1, 2, 3))
assert kernel == V
for g in Pst:
    assert act_on_pairings(g) == tuple(g[j - 1] + 1 for j in (1, 2, 3))
assert len({act_on_pairings(g) for g in Pst}) == 6
assert {act_on_pairings(g) for g in A4} == {(1, 2, 3), (2, 3, 1), (3, 1, 2)}
done("grp.products.sn-as-semidirect", "(parts 2 and 3; both proofs)")

# =====================================================================================
# grp.products.point-stabiliser-normal-complement
# =====================================================================================
for n in range(1, 7):
    elts = list(permutations(range(n)))
    stab = [p for p in elts if p[n - 1] == n - 1]
    if n <= 4:
        comp = {1: [ident(1)], 2: elts, 3: [p for p in elts if sign(p) == 1], 4: list(V)}[n]
        Sn = Group(None, pmul, ident(n), elts=elts)
        assert Sn.is_normal(frozenset(comp)) and len(comp) == n
        assert set(comp) & set(stab) == {ident(n)}
        assert len({pmul(k, h) for k in comp for h in stab}) == len(elts)
    # normal subgroups of S_n: unions of classes closed under products; their orders
    Sn = Group(None, pmul, ident(n), elts=elts)
    cls = Sn.classes()
    orders = set()
    others = [C for C in cls if ident(n) not in C]
    for k in range(len(others) + 1):
        for pick in combinations(others, k):
            Nset = frozenset([ident(n)]).union(*pick)
            if len(elts) % len(Nset):
                continue
            if all(pmul(x, y) in Nset for x in Nset for y in Nset):
                orders.add(len(Nset))
    if n >= 5:
        assert orders == {1, len(elts) // 2, len(elts)} and n not in orders
    else:
        assert n in orders
# Proof B, the steps that make sense for n = 3, 4: beta(k) = k(n) is a bijection K -> points,
# conjugation by sigma in P_n corresponds to sigma on points, and every permutation of K - {e}
# coming from P_n is an automorphism of K
for n, K in ((3, [p for p in permutations(range(3)) if sign(p) == 1]), (4, list(V))):
    stab = [p for p in permutations(range(n)) if p[n - 1] == n - 1]
    beta = {k: k[n - 1] for k in K}
    assert sorted(beta.values()) == list(range(n)) and beta[ident(n)] == n - 1
    pinv = lambda g: tuple(sorted(range(n), key=lambda i: g[i]))
    for sg in stab:
        for k in K:
            ck = pmul(pmul(sg, k), pinv(sg))
            assert ck in beta and beta[ck] == sg[beta[k]]
    assert len({tuple(pmul(pmul(sg, k), pinv(sg)) for k in K) for sg in stab}) == len(stab)
done("grp.products.point-stabiliser-normal-complement", "(n = 1..6; Proof B steps for n = 3, 4)")

# =====================================================================================
# examples
# =====================================================================================
# grp.products.eg-dihedral-element-orders
for n in range(3, 13):
    G, r, s = dihedral(n)
    stats = G.order_stats()
    for d in range(1, n + 1):
        if n % d == 0:
            phi = sum(1 for i in range(1, d + 1) if gcd(i, d) == 1)
            assert stats.get(d, 0) == phi + (n if d == 2 else 0)
    assert stats[2] == n + (1 if n % 2 == 0 else 0)
assert dihedral(4)[0].order_stats() == {1: 1, 2: 5, 4: 2}
assert dihedral(5)[0].order_stats() == {1: 1, 2: 5, 5: 4}
assert dihedral(6)[0].order_stats() == {1: 1, 2: 7, 3: 2, 6: 2}
G, r, s = dihedral(4)
assert sorted(g for g in G.elts if G.order(g) == 4) == sorted([r, power(G, r, 3)])
G, r, s = dihedral(6)
assert {g for g in G.elts if G.order(g) == 3} == {power(G, r, 2), power(G, r, 4)}
assert {g for g in G.elts if G.order(g) == 6} == {r, power(G, r, 5)}
# the square: s and r^2 s fix two corners each, r s and r^3 s fix none
G, r, s = dihedral(4)
fixed_corners = lambda g: [x for x in range(4) if g[x] == x]
assert [len(fixed_corners(rs(G, r, s, i, 1))) for i in range(4)] == [2, 0, 2, 0]
done("grp.products.eg-dihedral-element-orders")

# grp.products.eg-generalised-dihedral-small
G, *_ = gen_dihedral([2])
assert len(G) == 4 and G.is_abelian()
G, *_ = gen_dihedral([2, 2])
assert len(G) == 8 and G.is_abelian() and all(G.order(g) <= 2 for g in G.elts)
assert is_iso_by_invariants(gen_dihedral([3])[0], sym(3))
assert is_iso_by_invariants(gen_dihedral([4])[0], dihedral(4)[0])
G4x2, A, add, neg, zero = gen_dihedral([4, 2])
assert len(G4x2) == 16 and len(G4x2.centre()) == 4
# Dih(C_4 x C_2) is D_4 x C_2: explicit isomorphism ((a, e), j) -> ((a, j) in Dih(C_4), e)
D4g, *_ = gen_dihedral([4])
for x in G4x2.elts:
    for y in G4x2.elts:
        (a, j), (b, k) = x, y
        z = G4x2.mul(x, y)
        lhs = (D4g.mul(((a[0],), j), ((b[0],), k)), (a[1] + b[1]) % 2)
        assert lhs == (((z[0][0],), z[1]), z[0][1])
done("grp.products.eg-generalised-dihedral-small")

# grp.products.eg-affine-group-of-f5
G = affine(FIELDS[5])
assert G.class_sizes() == [1, 4, 5, 5, 5]
assert G.centre() == {(1, 0)}
assert len(G.derived()) == 5 and G.derived() == frozenset((1, b) for b in range(5))
assert all(G.order((4, b)) == 2 and G.order((2, b)) == 4 and G.order((3, b)) == 4 for b in range(5))
assert len(affine(FIELDS[2])) == 2 and len(affine(FIELDS[7])) == 42
done("grp.products.eg-affine-group-of-f5")

# grp.products.eg-affine-maps-of-z4: maps x -> a x + b of Z/4 with a = 1, 3 form D_4
maps = [(a, b) for a in (1, 3) for b in range(4)]
perms = {tuple((a * x + b) % 4 for x in range(4)) for a, b in maps}
assert perms == set(dihedral(4)[0].elts)
assert [x for x in range(4) if (3 * x + 1) % 4 == x] == []
assert [x for x in range(4) if (3 * x) % 4 == x] == [0, 2]
# over Z/8: 3x fixes 0 and 4; 3x + 1 fixes nothing; the group of all x -> a x + b has 32 elements
assert [x for x in range(8) if (3 * x) % 8 == x] == [0, 4]
assert [x for x in range(8) if (3 * x + 1) % 8 == x] == []
assert len({tuple((a * x + b) % 8 for x in range(8)) for a in (1, 3, 5, 7) for b in range(8)}) == 32
done("grp.products.eg-affine-maps-of-z4")
done("grp.products.false-affine-fixed-point-over-rings")

# =====================================================================================
# false statements
# =====================================================================================
D3 = dihedral(3)[0]
assert not D3.is_abelian()
for n in range(3, 9):
    G, r, s = dihedral(n)
    assert G.conj(r, s) == rs(G, r, s, 2, 1) and G.conj(r, s) not in (G.e, s)
    assert G.mul(s, r) == rs(G, r, s, n - 1, 1) != G.mul(r, s)
done("grp.products.false-dihedral-is-direct")
D4 = dihedral(4)[0]
C2cube, *_ = gen_dihedral([2, 2])  # = C_2^3, abelian of exponent 2
assert not D4.is_abelian() and C2cube.is_abelian()
for n in range(1, 9):
    # D_2 is Dih(C_2) = V_4; for 2n >= 3 use the permutation model
    D2n = dihedral(2 * n)[0] if n > 1 else gen_dihedral([2])[0]
    # D_n x C_2 realised as Dih(C_n x C_2), since inversion on C_2 is trivial
    DnC2 = gen_dihedral([n, 2])[0]
    iso = is_iso_by_invariants(D2n, DnC2)
    assert iso == (n % 2 == 1)
    if n % 2 == 0:
        assert len(D2n.centre()) == 2 and len(DnC2.centre()) == (8 if n == 2 else 4)
done("grp.products.false-d2n-is-dn-times-c2", "(n = 1..8)")
S3 = sym(3)
assert S3.centre() == {ident(3)}
assert S3.conj(P(3, (1, 3)), P(3, (1, 2))) == P(3, (2, 3))
assert S3.conj(P(3, (1, 2)), P(3, (1, 2, 3))) == P(3, (1, 3, 2))
done("grp.products.false-sn-is-an-times-c2")
G, *_ = gen_dihedral([2])
assert G.is_abelian()
done("grp.products.false-generalised-dihedral-nonabelian")

# grp.products.false-inverting-element-gives-dihedral: Q_8 as 2x2 matrices over Z/3? use units of quaternions
def qmul(x, y):
    # quaternions with coefficients in {-1,0,1} on basis 1, i, j, k, as tuples
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


one, qi, qj = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)
Q8 = Group([qi, qj], qmul, one)
assert len(Q8) == 8 and Q8.order(qi) == 4 and Q8.order(qj) == 4
assert Q8.conj(qj, qi) == Q8.inv(qi) and qj not in Q8.gen(qi)
assert Q8.order_stats() == {1: 1, 2: 1, 4: 6}
assert dihedral(4)[0].order_stats() == {1: 1, 2: 5, 4: 2}
done("grp.products.false-inverting-element-gives-dihedral")

# grp.products.false-isometry-with-nontrivial-linear-part-has-fixed-point: the glide (x, y) -> (x + 1, -y)
glide = lambda v: (v[0] + 1, -v[1])
for x in range(-5, 6):
    for y in range(-5, 6):
        assert glide((Fraction(x, 2), Fraction(y, 3))) != (Fraction(x, 2), Fraction(y, 3))
assert glide(glide((Fraction(3, 7), Fraction(2, 5)))) == (Fraction(3, 7) + 2, Fraction(2, 5))
# the linear part diag(1, -1) has eigenvalue 1; image of I - A is the second axis, (1, 0) is not in it
done("grp.products.false-isometry-with-nontrivial-linear-part-has-fixed-point")

# =====================================================================================
# exercises
# =====================================================================================
# 01: D_8
G, r, s = dihedral(8)
R = lambda i, j=0: rs(G, r, s, i, j)
assert G.mul(R(3, 1), R(5, 1)) == R(6)
assert G.mul(R(5, 1), R(3, 1)) == R(2)
assert G.conj(s, R(3)) == R(5)
assert G.inv(R(3, 1)) == R(3, 1)
assert G.mul(R(1, 1), R(2)) == R(7, 1)
assert G.order(R(6)) == 4 and G.order(R(3, 1)) == 2 and G.order(R(3)) == 8
assert G.conj(R(2, 1), R(3)) == R(5)
assert G.conj(R(2), R(1, 1)) == R(5, 1)
for k in range(8):
    for i in range(8):
        assert G.conj(R(k), R(i, 1)) == R((i + 2 * k) % 8, 1)
        assert G.conj(R(k, 1), R(i, 1)) == R((2 * k - i) % 8, 1)
done("x.grp.products.semidirect-families.01")

# 02: Aff(F_7)
F7 = FIELDS[7]
G = affine(F7)
assert G.mul((3, 2), (5, 1)) == (1, 5)
assert G.mul((5, 1), (3, 2)) == (1, 4)
assert G.inv((3, 2)) == (5, 4)
for f, fx, o in (((3, 2), 6, 6), ((6, 4), 2, 2), ((2, 5), 2, 3)):
    assert [x for x in range(7) if apply_aff(F7, f, x) == x] == [fx]
    assert G.order(f) == o
assert [x for x in range(7) if apply_aff(F7, (1, 3), x) == x] == [] and G.order((1, 3)) == 7
assert G.class_sizes() == [1, 6, 7, 7, 7, 7, 7]
assert G.order_stats() == {1: 1, 7: 6, 2: 7, 3: 14, 6: 14}
done("x.grp.products.semidirect-families.02")

# 03: symmetry groups of figures, as subgroups of D_n preserving a labelling of vertices or edges
D4, r4, s4 = dihedral(4)
# rectangle: edges {i, i+1} long for i even, short for i odd
def edge_label_ok(g, n, label):
    return all(label(min(g[i], g[(i + 1) % n]) if abs(g[i] - g[(i + 1) % n]) == 1 else max(g[i], g[(i + 1) % n])) == label(i)
               for i in range(n))


rect = [g for g in D4.elts if edge_label_ok(g, 4, lambda i: i % 2)]
assert len(rect) == 4 and all(D4.order(g) <= 2 for g in rect)
rhombus = [g for g in D4.elts if all((g[i] - g[(i + 2) % 4]) % 2 == 0 and g[i] % 2 == i % 2 for i in range(4))]
assert len(rhombus) == 4 and all(D4.order(g) <= 2 for g in rhombus)
D6, r6, s6 = dihedral(6)
coloured = [g for g in D6.elts if all(g[i] % 2 == i % 2 for i in range(6))]
assert len(coloured) == 6 and is_iso_by_invariants(Group(None, pmul, ident(6), elts=coloured), sym(3))
assert set(coloured) == D6.gen(power(D6, r6, 2), s6)
done("x.grp.products.semidirect-families.03")

# 04: classes and centre of D_n
for n in range(3, 13):
    G, r, s = dihedral(n)
    cls = G.classes()
    if n % 2:
        assert len(G.centre()) == 1 and len(cls) == (n + 3) // 2
        assert frozenset(rs(G, r, s, i, 1) for i in range(n)) in cls
    else:
        m = n // 2
        assert G.centre() == {G.e, power(G, r, m)} and len(cls) == m + 3
        assert frozenset(rs(G, r, s, 2 * i, 1) for i in range(m)) in cls
        assert frozenset(rs(G, r, s, 2 * i + 1, 1) for i in range(m)) in cls
    for i in range(1, n):
        assert frozenset([power(G, r, i), power(G, r, -i)]) in cls
assert dihedral(5)[0].class_sizes() == [1, 2, 2, 5]
assert dihedral(6)[0].class_sizes() == [1, 1, 2, 2, 3, 3]
done("x.grp.products.semidirect-families.04")

# 05: subgroups of D_n
def tau(n):
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def sigma(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


for n in range(3, 13):
    G, r, s = dihedral(n)
    subs = G.subgroups()
    assert len(subs) == tau(n) + sigma(n)
    normal = [N for N in subs if G.is_normal(N)]
    assert len(normal) == tau(n) + (3 if n % 2 == 0 else 1)
    expected = set()
    for d in range(1, n + 1):
        if n % d == 0:
            expected.add(G.gen(power(G, r, d)))
            for i in range(d):
                expected.add(G.gen(power(G, r, d), rs(G, r, s, i, 1)))
    assert expected == subs
assert [len(dihedral(n)[0].subgroups()) for n in (4, 5, 6)] == [10, 8, 16]
assert [len(dihedral(n)[0].normal_subgroups()) for n in (4, 5, 6)] == [6, 3, 7]
for n in range(3, 13):
    orders = {len(H) for H in dihedral(n)[0].subgroups()}
    assert orders == {d for d in range(1, 2 * n + 1) if (2 * n) % d == 0}
done("x.grp.products.semidirect-families.05")

# 06: true-false
D15 = dihedral(15)[0]
D5 = dihedral(5)[0]
D5xC3 = Group(None, lambda x, y: (pmul(x[0], y[0]), (x[1] + y[1]) % 3), (ident(5), 0),
              elts=[(g, k) for g in D5.elts for k in range(3)])
assert len(D15.centre()) == 1 and len(D5xC3.centre()) == 3
for m in (1, 3, 5, 7):
    D2m = dihedral(2 * m)[0] if 2 * m >= 3 else gen_dihedral([2])[0]
    DmC2 = gen_dihedral([m, 2])[0]
    assert is_iso_by_invariants(D2m, DmC2)
assert affine(FIELDS[2]).is_abelian() and all(not affine(FIELDS[q]).is_abelian() for q in (3, 4, 5, 7, 8, 9))
for q, F in FIELDS.items():
    if q >= 3:
        G = affine(F)
        a = 2  # an element other than 0 and 1 in every field of the table with q >= 3
        assert G.mul((a, 0), (1, 1)) == (a, a) and G.mul((1, 1), (a, 0)) == (a, 1)
G, r, s = dihedral(4)
assert rs(G, r, s, 1, 1) not in {G.conj(g, s) for g in G.elts}
for n in range(3, 13):
    G, r, s = dihedral(n)
    one_class = {G.conj(g, s) for g in G.elts} == {rs(G, r, s, i, 1) for i in range(n)}
    assert one_class == (n % 2 == 1)
done("x.grp.products.semidirect-families.06")

# 07 (b): C_4 x C_2 has the abelian subgroup C_4 x 0 of index 2 and the element (0, 1) of order 2
# outside it, but is abelian, while Dih(C_4) is not; (1, 1) is outside and has order 4
C4C2 = Group(None, lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2), (0, 0),
             elts=[(a, b) for a in range(4) for b in range(2)])
assert C4C2.is_abelian() and C4C2.order((0, 1)) == 2 and C4C2.order((1, 1)) == 4
assert not gen_dihedral([4])[0].is_abelian()
done("x.grp.products.semidirect-families.07", "(the witness of part (b))")

# 08: Dih(C_3^2) and D_9
G18, A, add, neg, zero = gen_dihedral([3, 3])
assert len(G18) == 18 and G18.order_stats() == {1: 1, 3: 8, 2: 9} and len(G18.centre()) == 1
assert G18.class_sizes() == [1, 2, 2, 2, 2, 9]
D9 = dihedral(9)[0]
assert D9.class_sizes() == [1, 2, 2, 2, 2, 9] and D9.order_stats() == {1: 1, 3: 2, 9: 6, 2: 9}
done("x.grp.products.semidirect-families.08")

# 09: example hunt: D_p, Aff(F_p), subgroups of Aff(F_7) containing translations, two groups of order 18
for p in (3, 5, 7, 11):
    assert not dihedral(p)[0].is_abelian() and len(dihedral(p)[0]) == 2 * p
    G = affine(FIELDS[p])
    sub = frozenset(f for f in G.elts if f[0] in (1, p - 1))
    assert len(sub) == 2 * p and all(G.mul(x, y) in sub for x in sub for y in sub)
    assert is_iso_by_invariants(Group(None, G.mul, (1, 0), elts=sub), dihedral(p)[0])
G = affine(F7)
T7 = frozenset((1, b) for b in range(7))
over = sorted(len(K) for K in G.subgroups() if T7 <= K)
assert over == [7, 14, 21, 42]
H21 = frozenset(f for f in G.elts if f[0] in (1, 2, 4))
assert len(H21) == 21 and all(G.mul(x, y) in H21 for x in H21 for y in H21)
assert G.conj((2, 0), (1, 1)) == (1, 2)
assert len(gen_dihedral([3, 3])[0].centre()) == 1 and len(dihedral(9)[0].centre()) == 1
assert G18.order_stats() != D9.order_stats()
done("x.grp.products.semidirect-families.09")

# 10: Aff(F_3) = S_3, Aff(F_4) = A_4, AGL_2(F_2) = S_4
G = affine(FIELDS[3])
assert len({aff_perm(FIELDS[3], f) for f in G.elts}) == 6
F4 = FIELDS[4]
G = affine(F4)
imgs = {aff_perm(F4, f) for f in G.elts}
assert len(imgs) == 12 and all(sign(p) == 1 for p in imgs)
assert all(sign(aff_perm(F4, (1, b))) == 1 and (b == 0 or all(aff_perm(F4, (1, b))[x] != x for x in range(4))) for b in range(4))
w = 2  # the root omega, as the polynomial x
assert aff_perm(F4, (w, 0))[0] == 0 and F4.mul(w, w) == F4.add(w, 1)
vecs = list(product(range(2), repeat=2))
agl = set()
for M in product(range(2), repeat=4):
    a, b, c, d = M
    if (a * d - b * c) % 2:
        for t in vecs:
            agl.add(tuple(vecs.index((((a * x + b * y) + t[0]) % 2, ((c * x + d * y) + t[1]) % 2)) for x, y in vecs))
assert len(agl) == 24
transl = {tuple(vecs.index(((x + t[0]) % 2, (y + t[1]) % 2)) for x, y in vecs) for t in vecs}
assert len(transl) == 4 and all(sign(p) == 1 and (p == ident(4) or all(p[i] != i for i in range(4))) for p in transl)
done("x.grp.products.semidirect-families.10")

# 11: sharply 2-transitive (q = 2..11 as in FIELDS)
for q, F in FIELDS.items():
    G = affine(F)
    pairs = [(x, y) for x in F.elts for y in F.elts if x != y]
    for (x, y) in pairs:
        for (u, v) in pairs:
            assert sum(1 for f in G.elts if apply_aff(F, f, x) == u and apply_aff(F, f, y) == v) == 1
    assert len(pairs) == q * (q - 1) == len(G)
done("x.grp.products.semidirect-families.11")

# 12: order-lines (the pairing map) -- the claims are those checked under sn-as-semidirect
assert P(4, (1, 2), (3, 4)) in V and act_on_pairings(P(4, (1, 2), (3, 4))) == (1, 2, 3)
assert all(act_on_pairings(P(4, t)) != (1, 2, 3) for t in [(1, 2), (1, 3), (2, 3)])
# the distractor: S_4 / V is not abelian although V is
assert not Group(None, pmul, ident(4), elts=list(Pst)).is_abelian()
done("x.grp.products.semidirect-families.12")

# 13: find-flaw: in D_4 (m = 2) r^2 lies in <r^2, s>; in D_6 (m = 3) r^3 does not lie in <r^2, s>
for m, inside in ((2, True), (3, False), (4, True), (5, False)):
    G, r, s = dihedral(2 * m)
    E = G.gen(power(G, r, 2), s)
    assert (power(G, r, m) in E) == inside
    assert G.centre() == {G.e, power(G, r, m)}
done("x.grp.products.semidirect-families.13")

# 14: S_n has no decomposition as a direct product of two proper non-trivial normal subgroups (n = 3, 4, 5)
for n in (3, 4, 5):
    Sn = sym(n)
    Ns = [N for N in Sn.normal_subgroups() if 1 < len(N) < len(Sn)]
    for N, K in combinations(Ns, 2):
        assert not (N & K == {Sn.e} and len(N) * len(K) == len(Sn))
    assert sorted(len(N) for N in Ns) == {3: [3], 4: [4, 12], 5: [60]}[n]
done("x.grp.products.semidirect-families.14")

# 15: isometries of the line; composites; the set Z u (Z + 1/4)
Fr = Fraction
for b in (Fr(0), Fr(1, 3), Fr(5, 2)):
    for c in (Fr(0), Fr(1, 4), Fr(-2)):
        x = Fr(7, 11)
        assert -(-x + c) + b == x + (b - c)
for b in (Fr(0), Fr(1, 3), Fr(5, 2)):
    assert -(b / 2) + b == b / 2
    for d in (Fr(1), Fr(-3, 7)):
        x = Fr(7, 11)
        assert -((x - d)) + b + d == -x + (b + 2 * d)
for k in range(-3, 4):
    x = Fr(7, 11)
    assert -((-x + Fr(1, 4)) + k) + Fr(1, 4) == x - k      # rho t_k rho^{-1} = t_{-k}
    assert -x + Fr(1, 4) + k == -x + (k + Fr(1, 4))        # t_k rho = rho_{k + 1/4}
X = {Fr(k) for k in range(-20, 21)} | {Fr(k) + Fr(1, 4) for k in range(-20, 21)}
inner = {x for x in X if abs(x) <= 10}
for k in range(-3, 4):
    assert all(x + k in X for x in inner)
    for off in (Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4)):
        b = k + off
        maps_in = all(-x + b in X for x in inner)
        assert maps_in == (off == Fr(1, 4))
        if off == Fr(1, 4):
            assert b / 2 not in X
for t in (Fr(1, 4), Fr(1, 2), Fr(3, 4)):
    assert not all(x + t in X for x in inner)
done("x.grp.products.semidirect-families.15")

# 16: det(I - A) = 2 - 2 cos(theta) for a rotation A; checked in floating point at sample angles
import math
for th in (0.3, 1.0, 2.0, math.pi, 5.0):
    c_, s_ = math.cos(th), math.sin(th)
    det = (1 - c_) * (1 - c_) - (s_) * (-s_)
    assert abs(det - (2 - 2 * c_)) < 1e-12
done("x.grp.products.semidirect-families.16", "(identity checked at sample angles)")

# 17: two involutions generate a dihedral group: instances in S_5 and S_6
for n in (4, 5, 6):
    Sn = sym(n) if n <= 5 else None
    elts = list(permutations(range(n)))
    invols = [p for p in elts if p != ident(n) and pmul(p, p) == ident(n)]
    seen = set()
    for a in invols[:: max(1, len(invols) // 12)]:
        for b in invols:
            if a == b:
                continue
            H = Group([a, b], pmul, ident(n))
            rr = pmul(a, b)
            k = H.order(rr)
            assert len(H) == 2 * k and a not in H.gen(rr)
            seen.add(len(H))
done("x.grp.products.semidirect-families.17", "(instances in S_4, S_5, S_6)")

# 18: derived subgroups
for n in range(3, 11):
    G, r, s = dihedral(n)
    Dd = G.derived()
    assert Dd == G.gen(power(G, r, 2))
    assert len(G) // len(Dd) == (2 if n % 2 else 4)
    assert G.comm(s, r) == power(G, r, -2)
for q, F in FIELDS.items():
    G = affine(F)
    Dd = G.derived()
    T = frozenset((1, b) for b in F.elts)
    assert Dd == (T if q > 2 else frozenset([(1, 0)]))
    for a in F.elts[2:]:
        for b in F.elts:
            assert G.comm((a, 0), (1, b)) == (1, F.mul(F.sub(a, 1), b))
for n in range(2, 6):
    Sn = sym(n)
    assert Sn.derived() == frozenset(p for p in Sn.elts if sign(p) == 1)
S3 = sym(3)
assert S3.comm(P(3, (1, 2)), P(3, (1, 3))) == P(3, (1, 2, 3))
done("x.grp.products.semidirect-families.18")

# 19: normaliser of a p-cycle in S_p is Aff(F_p) (p = 5, 7)
for p in (5, 7):
    cyc = tuple((x + 1) % p for x in range(p))
    elts = permutations(range(p))
    C = closure([cyc], pmul, ident(p))
    inv = lambda g: tuple(sorted(range(p), key=lambda i: g[i]))
    N = {g for g in elts if all(pmul(pmul(g, c_), inv(g)) in C for c_ in C)}
    Aff = {aff_perm(FIELDS[p], f) for f in affine(FIELDS[p]).elts}
    assert N == Aff and len(N) == p * (p - 1)
    for a in range(1, p):
        for b in range(p):
            f = tuple((a * x + b) % p for x in range(p))
            assert pmul(pmul(f, cyc), inv(f)) == tuple((x + a) % p for x in range(p))
    # (p - 1)! p-cycles; (p - 2)! subgroups of order p
    ncyc = sum(1 for g in permutations(range(p)) if closure([g], pmul, ident(p)).__len__() == p)
    assert ncyc == math.factorial(p - 1)
done("x.grp.products.semidirect-families.19")

# 20: explore: regular normal subgroups and normal complements of point stabilisers
for n in range(3, 7):
    elts = list(permutations(range(n)))
    An = [p for p in elts if sign(p) == 1]
    for grp_elts, name in ((elts, "S"), (An, "A")):
        G = Group(None, pmul, ident(n), elts=grp_elts)
        stab = frozenset(p for p in grp_elts if p[n - 1] == n - 1)
        has_complement = False
        # search normal subgroups of order n by unions of classes
        cls = [Cc for Cc in G.classes() if G.e not in Cc]
        found = []
        for k in range(len(cls) + 1):
            for pick in combinations(cls, k):
                Nset = frozenset([G.e]).union(*pick)
                if len(Nset) == n and all(pmul(x, y) in Nset for x in Nset for y in Nset):
                    found.append(Nset)
        for K in found:
            if K & stab == {G.e}:
                has_complement = True
                # K is regular: transitive and free
                assert {k[n - 1] for k in K} == set(range(n))
        assert has_complement == (n <= 4)
for n in range(3, 10):
    G, r, s = dihedral(n)
    R_ = G.gen(r)
    assert {g[0] for g in R_} == set(range(n)) and all(g[0] != 0 for g in R_ if g != G.e)
done("x.grp.products.semidirect-families.20")

# 21: instances. In Aff(F_q) the stabiliser of 0 carries any non-zero point to any other, T is a
# normal complement of it, and T is abelian with every non-identity element of order p
for q, F in FIELDS.items():
    G = affine(F)
    T = frozenset((1, b) for b in F.elts)
    M = frozenset((a, 0) for a in F.elts[1:])
    assert G.is_normal(T) and T & M == {(1, 0)} and len(T) * len(M) == len(G)
    assert all(any(apply_aff(F, m, x) == y for m in M) for x in F.elts[1:] for y in F.elts[1:])
    assert all(G.mul(x, y) == G.mul(y, x) for x in T for y in T)
    assert all(G.order(x) == F.p for x in T if x != (1, 0))
    assert q == F.p ** F.k
done("x.grp.products.semidirect-families.21", "(instances: the affine groups)")

print("all checks passed")
