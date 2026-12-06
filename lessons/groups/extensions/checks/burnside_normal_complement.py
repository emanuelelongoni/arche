"""Checks of the concrete claims in 08-burnside-normal-complement.md.

Run from the cluster directory: python3 checks/burnside_normal_complement.py
Plain Python, no libraries beyond the standard one. Groups are explicit sets of elements
with a multiplication. Permutations are tuples p with p[i] the image of i (points numbered
from 0 here, from 1 in the lesson; the helper P reads cycle notation with points from 1)
and compose right to left: (p q)(i) = p(q(i)).
Commutators follow grp.solvable.commutator: [a, b] = a b a^-1 b^-1.
Transfer convention of the cluster: LEFT transversal t_1..t_n of H, g t_i = t_g(i) h_i,
V(g) = h_1 ... h_n H'.
"""
from math import gcd


def done(unit):
    print("ok", unit)


# ---------- groups ----------

class Group:
    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        index = {g: i for i, g in enumerate(self.elements)}
        self._inv = {}
        for g in self.elements:
            if g in self._inv:
                continue
            h = next(h for h in self.elements if mul(g, h) == e)
            self._inv[g], self._inv[h] = h, g
        assert len(index) == len(self.elements)

    def __len__(self):
        return len(self.elements)

    def inv(self, g):
        return self._inv[g]

    def conj(self, g, x):
        """g x g^-1."""
        return self.mul(self.mul(g, x), self._inv[g])

    def comm(self, a, b):
        return self.mul(self.mul(self.mul(a, b), self.inv(a)), self.inv(b))

    def power(self, g, k):
        x = self.e
        for _ in range(k):
            x = self.mul(x, g)
        return x

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def closure(self, gens):
        out = {self.e}
        frontier = [self.e]
        gens = list(gens)
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = self.mul(x, g)
                if y not in out:
                    out.add(y)
                    frontier.append(y)
        return frozenset(out)

    def centraliser(self, S):
        return frozenset(g for g in self.elements if all(self.mul(g, s) == self.mul(s, g) for s in S))

    def centre(self):
        return self.centraliser(self.elements)

    def normaliser(self, H):
        return frozenset(g for g in self.elements if all(self.conj(g, h) in H for h in H))

    def derived(self, sub=None):
        sub = self.elements if sub is None else list(sub)
        return self.closure([self.comm(a, b) for a in sub for b in sub])

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.elements for h in H)

    def is_subgroup(self, S):
        return self.e in S and all(self.mul(a, b) in S for a in S for b in S)

    def is_abelian(self, S=None):
        S = self.elements if S is None else list(S)
        return all(self.mul(a, b) == self.mul(b, a) for a in S for b in S)

    def conjugate(self, x, y):
        return any(self.conj(g, x) == y for g in self.elements)

    def classes(self):
        seen, out = set(), []
        for x in self.elements:
            if x in seen:
                continue
            c = frozenset(self.conj(g, x) for g in self.elements)
            seen |= c
            out.append(c)
        return out

    def subgroups(self):
        cyclic = {self.closure([g]) for g in self.elements}
        subs = set(cyclic)
        frontier = list(cyclic)
        while frontier:
            a = frontier.pop()
            for c in cyclic:
                if not c <= a:
                    j = self.closure(list(a | c))
                    if j not in subs:
                        subs.add(j)
                        frontier.append(j)
        return subs

    def normal_subgroups(self):
        return [H for H in self.subgroups() if self.is_normal(H)]

    def is_simple(self):
        if len(self) == 1:
            return False
        return all(self.closure(c) == frozenset(self.elements) for c in self.classes() if self.e not in c)


def p_part(n, p):
    q = 1
    while n % (q * p) == 0:
        q *= p
    return q


def is_p_power(n, p):
    while n % p == 0:
        n //= p
    return n == 1


def sylow(G, p):
    """A Sylow p-subgroup, grown greedily: a maximal p-subgroup has full order."""
    target = p_part(len(G), p)
    H = frozenset([G.e])
    pel = [x for x in G.elements if is_p_power(G.order(x), p)]
    grew = True
    while grew and len(H) < target:
        grew = False
        for x in pel:
            if x in H:
                continue
            K = G.closure(list(H) + [x])
            if is_p_power(len(K), p):
                H, grew = K, True
    assert len(H) == target
    return H


def sylows(G, p):
    S = sylow(G, p)
    return {frozenset(G.conj(g, s) for s in S) for g in G.elements}


def p_prime_elements(G, p):
    return frozenset(g for g in G.elements if G.order(g) % p != 0)


def normal_p_complement(G, p):
    """The normal p-complement if there is one (it must be the set of p'-elements), else None."""
    K = p_prime_elements(G, p)
    if G.is_subgroup(K) and len(K) * p_part(len(G), p) == len(G) and G.is_normal(K):
        return K
    return None


def normal_p_complement_by_search(G, p):
    """Independent check for small groups: all normal subgroups of the right order."""
    m = len(G) // p_part(len(G), p)
    return [K for K in G.normal_subgroups() if len(K) == m]


def central_in_normaliser(G, S):
    N = G.normaliser(S)
    return all(G.mul(u, x) == G.mul(x, u) for u in N for x in S)


def focal(G, S):
    return G.closure([G.mul(G.inv(x), y) for x in S for y in S if G.conjugate(x, y)])


def left_transversal(G, H):
    T, covered = [], set()
    for g in G.elements:
        if g not in covered:
            T.append(g)
            covered |= {G.mul(g, h) for h in H}
    return T


def transfer_data(G, H, T, g):
    """For a left transversal T of H: the permutation i -> g(i) and the factors h_i."""
    n = len(T)
    perm, hs = [], []
    for i in range(n):
        x = G.mul(g, T[i])
        js = [j for j in range(n) if G.mul(G.inv(T[j]), x) in H]
        assert len(js) == 1
        perm.append(js[0])
        hs.append(G.mul(G.inv(T[js[0]]), x))
    assert sorted(perm) == list(range(n))
    return perm, hs


def prod(G, xs):
    out = G.e
    for x in xs:
        out = G.mul(out, x)
    return out


def transfer_abelian(G, H, T, g):
    """The transfer into an abelian subgroup H, as an element of H."""
    assert G.is_abelian(H)
    return prod(G, transfer_data(G, H, T, g)[1])


def cycles(perm):
    seen, out = set(), []
    for i in range(len(perm)):
        if i in seen:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = perm[j]
        out.append(c)
    return out


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(q)))


def P(text, n):
    """Cycle notation with points 1..n, e.g. P('(1 2 3)(4 5)', 5)."""
    img = list(range(n))
    for part in text.replace(")", "").split("(")[1:]:
        pts = [int(x) - 1 for x in part.split()]
        for a, b in zip(pts, pts[1:] + pts[:1]):
            img[a] = b
    return tuple(img)


def perm_group(gens, n):
    e = tuple(range(n))
    elems = {e}
    frontier = [e]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = compose(x, g)
            if y not in elems:
                elems.add(y)
                frontier.append(y)
    return Group(elems, compose, e)


def sign(p):
    s = 1
    for c in cycles(list(p)):
        if len(c) % 2 == 0:
            s = -s
    return s


def semidirect_cyclic(m, k, r):
    """C_m x| C_k with the generator of C_k acting as multiplication by r."""
    assert pow(r, k, m) == 1
    return Group([(a, b) for a in range(m) for b in range(k)],
                 lambda x, y: ((x[0] + pow(r, x[1], m) * y[0]) % m, (x[1] + y[1]) % k), (0, 0))


def sl2(q):
    els = [(a, b, c, d) for a in range(q) for b in range(q) for c in range(q) for d in range(q)
           if (a * d - b * c) % q == 1]

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % q, (a * f + b * h) % q, (c * e + d * g) % q, (c * f + d * h) % q)
    return Group(els, mul, (1, 0, 0, 1))


def S(n):
    return perm_group([P("(1 2)", n), tuple((i + 1) % n for i in range(n))], n)


def A(n):
    return perm_group([P(f"(1 2 {k})", n) for k in range(3, n + 1)], n)


def factorint(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def primes(n):
    return sorted(factorint(n))


def is_prime(n):
    return n > 1 and factorint(n) == {n: 1}


S3, A4, S4, A5 = S(3), A(4), S(4), A(5)
assert (len(S3), len(A4), len(S4), len(A5)) == (6, 12, 24, 60)
V4 = frozenset([P("", 4), P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4), P("(1 4)(2 3)", 4)])
assert V4 <= set(A4.elements) and A4.is_normal(V4)


def dihedral(n):
    return perm_group([tuple((i + 1) % n for i in range(n)), tuple((-i) % n for i in range(n))], n)


# ---------- the pair ----------

u = "grp.extensions.pair-s3-at-2-and-a4-at-3"
P2 = frozenset([P("", 3), P("(1 2)", 3)])
assert P2 in sylows(S3, 2) and len(sylows(S3, 2)) == 3
assert S3.normaliser(P2) == P2
A3 = frozenset([P("", 3), P("(1 2 3)", 3), P("(1 3 2)", 3)])
assert p_prime_elements(S3, 2) == A3 and S3.is_normal(A3)
assert normal_p_complement(S3, 2) == A3 == normal_p_complement_by_search(S3, 2)[0]
P3 = A4.closure([P("(1 2 3)", 4)])
assert len(sylows(A4, 3)) == 4 and A4.normaliser(P3) == P3
assert p_prime_elements(A4, 3) == V4 and normal_p_complement(A4, 3) == V4
assert normal_p_complement_by_search(A4, 3) == [V4]
# A4 at p = 2: P = V4 is normal, conjugation by (1 2 3) moves (1 2)(3 4) to (1 4)(2 3)
assert A4.normaliser(V4) == frozenset(A4.elements)
assert A4.conj(P("(1 2 3)", 4), P("(1 2)(3 4)", 4)) == P("(1 4)(2 3)", 4)
odd = p_prime_elements(A4, 2)
assert len(odd) == 9 and not A4.is_subgroup(odd)
assert normal_p_complement(A4, 2) is None and normal_p_complement_by_search(A4, 2) == []
done(u)


# ---------- the definition ----------

u = "grp.extensions.normal-p-complement"
for G, p in [(S3, 2), (A4, 3), (dihedral(5), 2), (S4, 3)]:
    K = normal_p_complement(G, p)
    if K is None:
        continue
    for Sy in sylows(G, p):
        assert K & Sy == frozenset([G.e])
        assert {G.mul(k, s) for k in K for s in Sy} == set(G.elements)
done(u + " (instances: S3 and D5 at 2, A4 at 3)")


# ---------- the fusion lemma, the focal subgroup, Burnside: instances ----------

def check_fusion(G, p):
    """For abelian Sylow P: G-conjugate elements of P are N_G(P)-conjugate."""
    S = sylow(G, p)
    if not G.is_abelian(S):
        return False
    N = G.normaliser(S)
    for x in S:
        for y in S:
            if G.conjugate(x, y):
                assert any(G.conj(u, x) == y for u in N)
    return True


def check_focal(G, p):
    S = sylow(G, p)
    F = focal(G, S)
    D = G.derived()
    assert F == S & D
    assert G.derived(S) <= F
    if G.is_abelian(S):
        T = left_transversal(G, S)
        n = len(T)
        ker = frozenset(x for x in S if transfer_abelian(G, S, T, x) == G.e)
        assert ker == F
        for x in S:   # V(x) = x^n modulo F
            v = transfer_abelian(G, S, T, x)
            assert G.mul(G.inv(G.power(x, n)), v) in F
        image = {transfer_abelian(G, S, T, g) for g in G.elements}
        image_P = {transfer_abelian(G, S, T, x) for x in S}
        assert image == image_P and len(image) * len(F) == len(S)
    return F


def check_burnside(G, p):
    S = sylow(G, p)
    if not central_in_normaliser(G, S):
        return False
    T = left_transversal(G, S)
    n = len(T)
    for x in S:
        assert transfer_abelian(G, S, T, x) == G.power(x, n)
    K = frozenset(g for g in G.elements if transfer_abelian(G, S, T, g) == G.e)
    assert K == normal_p_complement(G, p)
    return True


F21 = semidirect_cyclic(7, 3, 2)
DIC3 = semidirect_cyclic(3, 4, 2)
F20 = semidirect_cyclic(5, 4, 2)
SL23 = sl2(3)
G168 = perm_group([P("(1 2 3 4 5 6 7)", 7), P("(1 2)(3 6)", 7)], 7)
assert len(F21) == 21 and len(DIC3) == 12 and len(F20) == 20 and len(SL23) == 24 and len(G168) == 168

test_groups = [("S3", S3), ("A4", A4), ("S4", S4), ("A5", A5), ("D5", dihedral(5)), ("D6", dihedral(6)),
               ("F21", F21), ("Dic3", DIC3), ("F20", F20), ("SL(2,3)", SL23)]
fused = burn = 0
for name, G in test_groups:
    for p in primes(len(G)):
        fused += check_fusion(G, p)
        check_focal(G, p)
        burn += check_burnside(G, p)
assert fused >= 10 and burn >= 6
for p in (3, 7):
    check_fusion(G168, p)
done("grp.extensions.burnside-fusion (instances: %d groups and primes)" % fused)
done("grp.extensions.focal-subgroup (instances)")
done("grp.extensions.burnside-normal-complement (instances: %d groups and primes)" % burn)

# the two substitutes for the hypothesis: S4 at 2 has N = P but P not central; C6 at 2 has N = C but N != P
D8 = S4.closure([P("(1 2 3 4)", 4), P("(2 4)", 4)])
assert S4.normaliser(D8) == D8 and not central_in_normaliser(S4, D8)
C6 = semidirect_cyclic(3, 2, 1)
S2 = sylow(C6, 2)
assert len(C6) == 6 and C6.normaliser(S2) == C6.centraliser(S2) == frozenset(C6.elements) != S2
done("grp.extensions.burnside-normal-complement (the two substitutes)")

# comparing the proofs: V is the power map on P but need not be on G (S3, p = 2, P = <(1 2)>, n = 3)
u = "grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial"
P2 = frozenset([P("", 3), P("(1 2)", 3)])
for T in (left_transversal(S3, P2), [P("", 3), P("(1 3)", 3), P("(2 3)", 3)]):
    assert len(T) == 3
    assert transfer_abelian(S3, P2, T, P("(1 3)", 3)) == P("(1 2)", 3)
    assert all(transfer_abelian(S3, P2, T, x) == S3.power(x, 3) for x in P2)
    # round 2: V can agree with x -> x^3 outside P, e.g. at (1 2 3)
    assert transfer_abelian(S3, P2, T, P("(1 2 3)", 3)) == P("", 3) == S3.power(P("(1 2 3)", 3), 3)
assert S3.power(P("(1 3)", 3), 3) == P("(1 3)", 3) and P("(1 3)", 3) not in P2
done(u + " (comparison paragraph)")

# smallest prime and cyclic Sylow: instances
for name, G in test_groups + [("C3 x| C8", semidirect_cyclic(3, 8, 2))]:
    p = primes(len(G))[0]
    S = sylow(G, p)
    if len(G.closure([max(S, key=G.order)])) == len(S):     # S cyclic
        assert G.normaliser(S) == G.centraliser(S)
        assert normal_p_complement(G, p) is not None
done("grp.extensions.cyclic-sylow-smallest-prime (instances)")


# ---------- proof B of the cyclic theorem: the sign of the regular representation ----------

u = "grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation"
for G in (S3, DIC3, F20, semidirect_cyclic(3, 8, 2), semidirect_cyclic(7, 4, 6)):
    S = sylow(G, 2)
    x = max(S, key=G.order)
    assert G.order(x) == len(S)                      # cyclic Sylow 2-subgroup
    idx = {g: i for i, g in enumerate(G.elements)}
    lam = tuple(idx[G.mul(x, g)] for g in G.elements)
    cyc = cycles(list(lam))
    assert all(len(c) == len(S) for c in cyc) and len(cyc) == len(G) // len(S)
    assert len(cyc) % 2 == 1 and sign(lam) == -1
    assert G.normaliser(S) == G.centraliser(S)      # the first conclusion, N_G(P) = C_G(P)
done(u)


# ---------- the order restriction ----------

u = "grp.extensions.simple-group-order-restriction.proof-normaliser-in-gl2"
# a prime q > p dividing (p-1)^2 (p+1) forces p = 2 and q = 3
for p in [q for q in range(2, 2000) if is_prime(q)]:
    bad = [q for q in primes((p - 1) ** 2 * (p + 1)) if q > p]
    assert bad == ([3] if p == 2 else [])
    assert (p ** 2 - 1) * (p ** 2 - p) == p * (p - 1) ** 2 * (p + 1)
# |GL_2(F_p)| for small p by brute force
for p in (2, 3, 5):
    n = sum(1 for a in range(p) for b in range(p) for c in range(p) for d in range(p) if (a * d - b * c) % p)
    assert n == (p ** 2 - 1) * (p ** 2 - p)
done(u)


# ---------- examples ----------

u = "grp.extensions.eg-transfer-in-a4-at-3"
x = P("(1 2 3)", 4)
P3 = A4.closure([x])
T = [P("", 4), P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4), P("(1 4)(2 3)", 4)]
assert {frozenset(A4.mul(t, h) for h in P3) for t in T} == {frozenset(A4.mul(g, h) for h in P3) for g in A4.elements}
perm, hs = transfer_data(A4, P3, T, x)
assert [len(c) for c in cycles(perm)] == [1, 3]
assert perm[0] == 0 and hs[0] == x
assert prod(A4, hs) == x == A4.power(x, 4)
for g in A4.elements:
    v = transfer_abelian(A4, P3, T, g)
    assert (v == A4.e) == (g in V4)
    if g in P3:
        assert v == A4.power(g, 4) == g
# the factor along the 3-cycle: x_j^{-1} x^3 x_j with x_j = (1 2)(3 4)
assert A4.power(x, 3) == A4.e
assert [H for H in A4.subgroups() if len(H) == 4] == [V4]
done(u)

u = "grp.extensions.eg-two-simple-groups-against-the-bound"
assert A5.is_simple() and G168.is_simple()
assert factorint(60) == {2: 2, 3: 1, 5: 1} and factorint(168) == {2: 3, 3: 1, 7: 1}
S2 = sylow(A5, 2)
assert len(S2) == 4 and A5.is_abelian(S2)
assert all(A5.order(s) in (1, 2) for s in S2)
N, C = A5.normaliser(S2), A5.centraliser(S2)
assert len(N) == 12 and C == S2 and len(N) // len(C) == 3
assert len(sylow(G168, 2)) == 8 and not G168.is_abelian(sylow(G168, 2))
assert all(normal_p_complement(G, p) is None for G in (A5, G168) for p in primes(len(G)))
e5 = P("", 5)
V4_5 = frozenset([e5, P("(1 2)(3 4)", 5), P("(1 3)(2 4)", 5), P("(1 4)(2 3)", 5)])
assert V4_5 in sylows(A5, 2)
assert A5.normaliser(V4_5) == frozenset(g for g in A5.elements if g[4] == 4)
assert len(A5.normaliser(V4_5)) == 12 and A5.centraliser(V4_5) == V4_5
c3 = P("(1 2 3)", 5)
assert [A5.conj(c3, P(t, 5)) for t in ["(1 2)(3 4)", "(1 4)(2 3)", "(1 3)(2 4)"]] == \
    [P(t, 5) for t in ["(1 4)(2 3)", "(1 3)(2 4)", "(1 2)(3 4)"]]
assert (4 - 1) * (4 - 2) == 6
done(u)


# ---------- false statements ----------

u = "grp.extensions.false-abelian-sylow-suffices"
P3s = sylow(S3, 3)
assert S3.is_abelian(P3s) and normal_p_complement(S3, 3) is None
assert normal_p_complement_by_search(S3, 3) == []
assert len(sylows(S3, 2)) == 3
assert S3.normaliser(P3s) == frozenset(S3.elements) and S3.centraliser(P3s) == P3s
# every group of order below 6 is abelian: orders 1, 2, 3, 5 are prime or 1, and 4 = p^2
assert all(n == 1 or is_prime(n) or n == 4 for n in range(1, 6))
x3 = P("(1 2 3)", 3)
T = [P("", 3), P("(1 2)", 3)]
perm, hs = transfer_data(S3, A3, T, x3)
assert perm == [0, 1] and hs == [x3, S3.inv(x3)]
assert all(transfer_abelian(S3, A3, T, g) == S3.e for g in S3.elements)
done(u)

u = "grp.extensions.false-smallest-prime-abelian-sylow"
assert A4.is_abelian(V4) and primes(12)[0] == 2
assert len(sylows(A4, 3)) == 4
assert not any(len(K) == 3 and A4.is_normal(K) for K in A4.subgroups())
# least order: p = 2 needs 2^a m with a >= 2, m odd > 1; p odd needs p^2 q with q > p
assert min(2 ** a * m for a in range(2, 8) for m in range(3, 50, 2)) == 12 and 9 * 5 > 12
done(u)

u = "grp.extensions.false-self-normalising-sylow-suffices"
D4s = S4.closure([P("(1 2 3 4)", 4), P("(2 4)", 4)])
assert len(D4s) == 8 and D4s in sylows(S4, 2) and S4.normaliser(D4s) == D4s
assert not S4.is_abelian(D4s)
assert S4.mul(P("(2 4)", 4), P("(1 2 3 4)", 4)) != S4.mul(P("(1 2 3 4)", 4), P("(2 4)", 4))
assert not any(len(K) == 3 and S4.is_normal(K) for K in S4.subgroups())
assert normal_p_complement(S4, 2) is None
assert min(8 * m for m in range(3, 50, 2)) == 24 and 27 * 4 > 24
done(u)

u = "grp.extensions.false-fusion-in-the-centraliser"
assert A4.centraliser(V4) == V4
invs = [P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4), P("(1 4)(2 3)", 4)]
assert all(A4.conjugate(invs[0], y) for y in invs)
assert all(A4.conj(c, invs[0]) == invs[0] for c in V4)
done(u)

u = "grp.extensions.false-subgroup-not-sylow"
C4 = Group(range(4), lambda a, b: (a + b) % 4, 0)
Q = frozenset([0, 2])
assert C4.normaliser(Q) == frozenset(range(4)) and central_in_normaliser(C4, Q)
assert [H for H in C4.subgroups() if len(H) == 2] == [Q]          # no complement of order 2
T = left_transversal(C4, Q)
assert transfer_abelian(C4, Q, T, 2) == 0                           # V(2) = 2 + 2 = 0
done(u)


# ---------- exercises ----------

u = "x.grp.extensions.burnside-normal-complement.01"
C12 = Group(range(12), lambda a, b: (a + b) % 12, 0)
C2C6 = Group([(a, b) for a in range(2) for b in range(6)],
             lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 6), (0, 0))
D6 = dihedral(6)
expected = {   # (group, p): (|N_G(P)|, central in N?, order of normal p-complement or None)
    ("C12", 2): (12, True, 3), ("C12", 3): (12, True, 4),
    ("C2xC6", 2): (12, True, 3), ("C2xC6", 3): (12, True, 4),
    ("A4", 2): (12, False, None), ("A4", 3): (3, True, 4),
    ("D6", 2): (4, True, 3), ("D6", 3): (12, False, None),
    ("Dic3", 2): (4, True, 3), ("Dic3", 3): (12, False, None),
}
twelve = {"C12": C12, "C2xC6": C2C6, "A4": A4, "D6": D6, "Dic3": DIC3}
for (name, p), (nN, cen, k) in expected.items():
    G = twelve[name]
    S = sylow(G, p)
    assert len(G.normaliser(S)) == nN
    assert central_in_normaliser(G, S) == cen
    K = normal_p_complement(G, p)
    found = normal_p_complement_by_search(G, p)
    assert (K is None) == (k is None) == (found == [])
    if k is not None:
        assert len(K) == k and found == [K]
# the types of the Sylow subgroups named in the table
assert D6.is_abelian(sylow(D6, 2)) and all(D6.order(s) <= 2 for s in sylow(D6, 2))
assert any(DIC3.order(s) == 4 for s in sylow(DIC3, 2))
assert all(C2C6.order(s) <= 2 for s in sylow(C2C6, 2))
# reflections of D6 invert the rotation of order 3
r2 = tuple((i + 2) % 6 for i in range(6))
assert D6.conj(tuple((-i) % 6 for i in range(6)), r2) == D6.inv(r2)
done(u)

u = "x.grp.extensions.burnside-normal-complement.02"
# instances of the claim: abelian Sylow and a normal p-complement give P central in N_G(P)
for name, G in test_groups + [("C2xC6", C2C6), ("C12", C12)]:
    for p in primes(len(G)):
        S = sylow(G, p)
        if G.is_abelian(S) and normal_p_complement(G, p) is not None:
            assert central_in_normaliser(G, S)
done(u + " (instances)")

u = "x.grp.extensions.burnside-normal-complement.03"
D4 = perm_group([P("(1 2 3 4)", 4), P("(2 4)", 4)], 4)
assert normal_p_complement(D4, 2) == frozenset([D4.e]) and not central_in_normaliser(D4, frozenset(D4.elements))
D4C3 = Group([(a, b) for a in D4.elements for b in range(3)],
             lambda x, y: (compose(x[0], y[0]), (x[1] + y[1]) % 3), (D4.e, 0))
S = sylow(D4C3, 2)
assert normal_p_complement(D4C3, 2) == frozenset((D4.e, k) for k in range(3))
assert not central_in_normaliser(D4C3, S)
# (b) instances: P central in N_G(P) passes to every subgroup containing P
for G, p in [(S3, 2), (A4, 3), (F21, 3), (dihedral(5), 2)]:
    S = sylow(G, p)
    assert central_in_normaliser(G, S)
    for H in G.subgroups():
        if S <= H:
            Hg = Group(sorted(H), G.mul, G.e)
            assert normal_p_complement(Hg, p) is not None
done(u)

u = "x.grp.extensions.burnside-normal-complement.04"
D4s = S4.closure([P("(1 2 3 4)", 4), P("(2 4)", 4)])
assert set(D4s) == {P(t, 4) for t in ["", "(1 2 3 4)", "(1 3)(2 4)", "(1 4 3 2)", "(2 4)", "(1 2)(3 4)",
                                       "(1 3)", "(1 4)(2 3)"]}
F = focal(S4, D4s)
assert F == V4 == D4s & S4.derived()
assert S4.derived(D4s) == frozenset([P("", 4), P("(1 3)(2 4)", 4)])
P3s = S4.closure([P("(1 2 3)", 4)])
assert focal(S4, P3s) == P3s == P3s & S4.derived()
assert S4.derived() == frozenset(A4.elements)
# the image of the transfer S4 -> D4/D4' has order |P/Foc| = 2; for p = 3 it is trivial
Dd = S4.derived(D4s)
T = left_transversal(S4, D4s)
image = {frozenset(S4.mul(prod(S4, transfer_data(S4, D4s, T, g)[1]), d) for d in Dd) for g in S4.elements}
assert len(image) == 2 and len(D4s) // len(Dd) == 4
T3 = left_transversal(S4, P3s)
assert all(transfer_abelian(S4, P3s, T3, g) == S4.e for g in S4.elements)
done(u)

u = "x.grp.extensions.burnside-normal-complement.05"
orders = [30, 105, 140, 200, 220, 300, 1001]


def excluded(n):
    p = primes(n)[0]
    return not (n % p ** 3 == 0 or (p == 2 and n % 12 == 0))


assert [n for n in orders if excluded(n)] == [30, 105, 140, 220, 1001]
assert factorint(200) == {2: 3, 5: 2} and factorint(300) == {2: 2, 3: 1, 5: 2}
# the remark: 200 and 300 fall to Sylow arguments
assert [d for d in range(1, 9) if 8 % d == 0 and d % 5 == 1] == [1]
assert [d for d in range(1, 13) if 12 % d == 0 and d % 5 == 1] == [1, 6]
assert 360 % 300 != 0
done(u)

u = "x.grp.extensions.burnside-normal-complement.06"
for G in (DIC3, F20):
    S = sylow(G, 2)
    assert len(S) == 4 and any(G.order(s) == 4 for s in S)
    K = normal_p_complement(G, 2)
    assert K is not None and len(G) // len(K) == 4
assert not any(len(K) == 3 and A4.is_normal(K) for K in A4.subgroups())
done(u)

u = "x.grp.extensions.burnside-normal-complement.07"
T = left_transversal(A4, V4)
for g in A4.elements:
    assert transfer_abelian(A4, V4, T, g) == A4.e
for x in V4:
    perm, hs = transfer_data(A4, V4, T, x)
    assert perm == list(range(3))
assert any(A4.conj(u, invs[0]) != invs[0] for u in A4.normaliser(V4))
done(u)

u = "x.grp.extensions.burnside-normal-complement.08"
for G in (F21,):
    S = sylow(G, 3)
    N, C = G.normaliser(S), G.centraliser(S)
    assert len(N) == len(C) == 3 and len(sylows(G, 3)) == 7
    assert normal_p_complement(G, 3) is not None
done(u + " (instance: the group of order 21)")

u = "x.grp.extensions.burnside-normal-complement.09"
assert factorint(396) == {2: 2, 3: 2, 11: 1}
assert [d for d in range(1, 37) if 36 % d == 0 and d % 11 == 1] == [1, 12]
assert 396 // 12 == 33 and 10 % 3 != 0
assert not excluded(396)
done(u)

u = "x.grp.extensions.burnside-normal-complement.10"
a, b = P("(1 3)(2 4)", 4), P("(1 2)(3 4)", 4)
assert a in D4s and b in D4s and S4.conjugate(a, b)
assert not any(S4.conj(w, a) == b for w in S4.normaliser(D4s))
assert all(D4.mul(a, w) == D4.mul(w, a) for w in D4s)
# the arithmetic of minimality
assert min(8 * m for m in range(3, 99, 2)) == 24
assert min(p ** 3 * (p + 1) for p in (3, 5, 7)) == 108
done(u)

u = "x.grp.extensions.burnside-normal-complement.11"
Z, D = SL23.centre(), SL23.derived()
S = sylow(SL23, 2)
minus = (2, 0, 0, 2)
assert Z == frozenset([SL23.e, minus]) and D == S and len(S) == 8
assert SL23.derived(S) == Z and minus in (Z & D & S)
assert sorted(SL23.order(q) for q in S) == [1, 2, 4, 4, 4, 4, 4, 4]      # quaternion
for name, G in test_groups + [("S3xC2", Group([(a, b) for a in S3.elements for b in range(2)],
                                              lambda x, y: (compose(x[0], y[0]), (x[1] + y[1]) % 2),
                                              (S3.e, 0)))]:
    for p in primes(len(G)):
        S = sylow(G, p)
        assert G.centre() & G.derived() & S <= G.derived(S)
done(u)

u = "x.grp.extensions.burnside-normal-complement.12"
for name, G in [("C12", C12), ("C2xC6", C2C6), ("D4xC3", D4C3), ("S3", S3), ("A4", A4)]:
    every = all(normal_p_complement(G, p) is not None for p in primes(len(G)))
    all_normal = all(len(sylows(G, p)) == 1 for p in primes(len(G)))
    assert every == all_normal
done(u + " (instances)")

u = "x.grp.extensions.burnside-normal-complement.13"
S3C2 = Group([(a, b) for a in S3.elements for b in range(2)],
             lambda x, y: (compose(x[0], y[0]), (x[1] + y[1]) % 2), (S3.e, 0))
for name, G, has in [("A4", A4, False), ("A5", A5, False), ("D6", D6, True), ("C2xC6", C2C6, True),
                     ("S3xC2", S3C2, True)]:
    S = sylow(G, 2)
    assert len(S) == 4 and G.is_abelian(S) and all(G.order(s) <= 2 for s in S)
    K = normal_p_complement(G, 2)
    index2 = any(2 * len(H) == len(G) for H in G.subgroups())
    assert (K is not None) == has == index2
    ratio = len(G.normaliser(S)) // len(G.centraliser(S))
    assert ratio == (1 if has else 3)
# |GL_2(F_2)| = 6 and an automorphism of order 3 of V4 has no fixed involution
assert (4 - 1) * (4 - 2) == 6
done(u)

u = "x.grp.extensions.burnside-normal-complement.14"
S3C3 = Group([(a, b) for a in S3.elements for b in range(3)],
             lambda x, y: (compose(x[0], y[0]), (x[1] + y[1]) % 3), (S3.e, 0))
S = sylow(S3C3, 3)
assert len(S) == 9 and S3C3.is_abelian(S) and S3C3.is_normal(S)
assert S3C3.normaliser(S) == frozenset(S3C3.elements) and S3C3.centraliser(S) == S
assert not central_in_normaliser(S3C3, S)
K = frozenset((a, 0) for a in S3.elements)
assert S3C3.is_normal(K) and 3 * len(K) == len(S3C3)
assert normal_p_complement(S3C3, 3) is None
assert focal(S3C3, S) == frozenset((a, 0) for a in A3)
done(u)

u = "x.grp.extensions.burnside-normal-complement.15"
facts = {2: (12, 4), 3: (6, 3), 5: (10, 5)}
for p, (nN, nC) in facts.items():
    S = sylow(A5, p)
    assert len(A5.normaliser(S)) == nN and len(A5.centraliser(S)) == nC
    assert not central_in_normaliser(A5, S)
    assert len(sylows(A5, p)) == 60 // nN
S2 = sylow(A5, 2)
assert A5.is_abelian(S2) and len(S2) == 4
assert A5.normaliser(V4_5) == frozenset(g for g in A5.elements if g[4] == 4)
assert A5.centraliser(V4_5) == V4_5
P3_5 = A5.closure([c3])
assert A5.normaliser(P3_5) == frozenset([e5, c3, P("(1 3 2)", 5), P("(1 2)(4 5)", 5), P("(1 3)(4 5)", 5),
                                         P("(2 3)(4 5)", 5)])
assert A5.conj(P("(1 2)(4 5)", 5), c3) == A5.inv(c3)
c5 = P("(1 2 3 4 5)", 5)
assert A5.conj(P("(2 5)(3 4)", 5), c5) == A5.inv(c5)
assert A5.centraliser(A5.closure([c5])) == A5.closure([c5])
# (b), after round 2: P abelian in every case, [N:C] = 3, 2, 2, and how N acts on P
for p, idx in {2: 3, 3: 2, 5: 2}.items():
    S = sylow(A5, p)
    assert A5.is_abelian(S)
    assert len(A5.normaliser(S)) // len(A5.centraliser(S)) == idx
invs = [P("(1 2)(3 4)", 5), P("(1 3)(2 4)", 5), P("(1 4)(2 3)", 5)]
img = [A5.conj(c3, t) for t in invs]
assert sorted(img) == sorted(invs) and all(img[i] != invs[i] for i in range(3))
for S, gen in ((P3_5, c3), (A5.closure([c5]), c5)):
    assert all(A5.conj(g, gen) == A5.inv(gen) for g in A5.normaliser(S) - S)
done(u)

u = "x.grp.extensions.burnside-normal-complement.16"
for name, G in test_groups + [("G168", G168)]:
    for p in primes(len(G)):
        S = sylow(G, p)
        if not G.is_abelian(S):
            continue
        Nn = G.normaliser(S)
        NG = Group(sorted(Nn), G.mul, G.e)
        assert S & G.derived() == S & NG.derived()
        assert p_part(len(G) // len(G.derived()), p) == p_part(len(NG) // len(NG.derived()), p)
done(u + " (instances)")
