"""Checks of the concrete claims in 06-transfer.md.

Run from the cluster directory: python3 checks/transfer.py
Plain Python, no libraries beyond the standard one. Groups are explicit sets of elements
with a multiplication. Permutations are tuples p with p[i] the image of i (points numbered
from 0 here, from 1 in the lesson; the helper P reads cycle notation with points from 1)
and compose right to left: (p q)(i) = p(q(i)).
Commutators follow grp.solvable.commutator: [a, b] = a b a^-1 b^-1.
Transfer convention of the cluster: LEFT transversal t_1..t_n of H, g t_i = t_g(i) h_i,
V(g) = h_1 ... h_n H'.
"""
import random
from itertools import product


def done(unit):
    print("ok", unit)


class Group:
    def __init__(self, elements, mul, e):
        self.elements = list(elements)
        self.mul = mul
        self.e = e
        assert e in self.elements
        self._inv = {}
        for g in self.elements:
            self._inv[g] = next(h for h in self.elements if mul(g, h) == e)

    def __len__(self):
        return len(self.elements)

    def inv(self, g):
        return self._inv[g]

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
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = self.mul(x, g)
                if y not in out:
                    out.add(y)
                    frontier.append(y)
        return frozenset(out)

    def centre(self):
        return frozenset(z for z in self.elements
                         if all(self.mul(z, g) == self.mul(g, z) for g in self.elements))

    def derived(self, sub):
        sub = list(sub)
        return self.closure([self.comm(a, b) for a in sub for b in sub])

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

    def is_normal(self, h):
        return all(self.mul(self.mul(g, x), self.inv(g)) in h for g in self.elements for x in h)

    def left_cosets(self, H):
        return {frozenset(self.mul(g, h) for h in H) for g in self.elements}

    def right_cosets(self, H):
        return {frozenset(self.mul(h, g) for h in H) for g in self.elements}

    def left_transversals(self, H, limit=600):
        """Left transversals of H: all of them when there are at most `limit`, otherwise
        `limit` of them drawn at random (fixed seed), the first being the sorted one."""
        return _transversals(self.left_cosets(H), limit)

    def right_transversals(self, H, limit=600):
        return _transversals(self.right_cosets(H), limit)


def _transversals(cosets, limit):
    cosets = [sorted(c, key=repr) for c in sorted(cosets, key=lambda c: sorted(map(repr, c)))]
    total = 1
    for c in cosets:
        total *= len(c)
    if total <= limit:
        return [list(t) for t in product(*cosets)]
    rng = random.Random(6)
    return [[c[0] for c in cosets]] + [[rng.choice(c) for c in cosets] for _ in range(limit - 1)]


def transfer_data(G, H, T, g):
    """For a left transversal T of H: the permutation i -> g(i) and the factors h_i."""
    n = len(T)
    perm, hs = [], []
    for i in range(n):
        x = G.mul(g, T[i])
        js = [j for j in range(n) if G.mul(G.inv(T[j]), x) in H]
        assert len(js) == 1
        j = js[0]
        perm.append(j)
        hs.append(G.mul(G.inv(T[j]), x))
    assert sorted(perm) == list(range(n))           # g permutes the cosets
    return perm, hs


def prod(G, xs):
    out = G.e
    for x in xs:
        out = G.mul(out, x)
    return out


def coset(G, x, D):
    return frozenset(G.mul(x, d) for d in D)


def V(G, H, T, g, D=None):
    """The transfer of g, as the coset of H' (or of D) containing h_1 ... h_n."""
    if D is None:
        D = G.derived(H)
    return coset(G, prod(G, transfer_data(G, H, T, g)[1]), D)


def V_right(G, H, R, g, D=None):
    """The same recipe with a right transversal: r_i g = h_i r_s(i)."""
    if D is None:
        D = G.derived(H)
    n = len(R)
    hs = []
    for i in range(n):
        x = G.mul(R[i], g)
        js = [j for j in range(n) if G.mul(x, G.inv(R[j])) in H]
        assert len(js) == 1
        hs.append(G.mul(x, G.inv(R[js[0]])))
    return coset(G, prod(G, hs), D)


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


def check_well_defined_and_hom(G, H, transversals=None):
    """Every left transversal gives the same V, and V is a homomorphism."""
    D = G.derived(H)
    Ts = transversals if transversals is not None else G.left_transversals(H)
    base = {g: V(G, H, Ts[0], g, D) for g in G.elements}
    for T in Ts:
        for g in G.elements:
            assert V(G, H, T, g, D) == base[g]
    for g in G.elements:
        for k in G.elements:
            # the coset of V(gk) equals V(g) V(k)
            a = next(iter(base[g]))
            b = next(iter(base[k]))
            assert base[G.mul(g, k)] == coset(G, G.mul(a, b), D)
    return base


def check_cycle_formula(G, H, T, D=None):
    """V(g) is the product of t_j^-1 g^(n_j) t_j over the cycles, and each cycle's
    factors, multiplied in the order of the cycle read backwards, give exactly that element."""
    if D is None:
        D = G.derived(H)
    for g in G.elements:
        perm, hs = transfer_data(G, H, T, g)
        cyc = cycles(perm)
        assert sum(len(c) for c in cyc) == len(T)
        factors = []
        for c in cyc:
            j = c[0]
            y = G.mul(G.mul(G.inv(T[j]), G.power(g, len(c))), T[j])
            assert y in H
            # telescoping: h at the last place of the cycle, ..., h at the first place
            exact = prod(G, [hs[i] for i in reversed(c)])
            assert exact == y
            factors.append(y)
        assert coset(G, prod(G, factors), D) == V(G, H, T, g, D)


# ---------- concrete groups ----------

S3 = perm_group([P("(1 2)", 3), P("(1 2 3)", 3)], 3)
assert len(S3) == 6
S4 = perm_group([P("(1 2)", 4), P("(1 2 3 4)", 4)], 4)
assert len(S4) == 24
A4 = perm_group([P("(1 2 3)", 4), P("(1 2)(3 4)", 4)], 4)
assert len(A4) == 12
A5 = perm_group([P("(1 2 3)", 5), P("(1 2 3 4 5)", 5)], 5)
assert len(A5) == 60


def quat_mul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, I, J, K = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
NEG = lambda q: tuple(-t for t in q)
Q8 = Group([ONE, NEG(ONE), I, NEG(I), J, NEG(J), K, NEG(K)], quat_mul, ONE)
assert quat_mul(I, J) == K and quat_mul(J, I) == NEG(K) and quat_mul(I, I) == NEG(ONE)


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def units_mod(p):
    return Group(range(1, p), lambda a, b: a * b % p, 1)


def direct(G1, G2):
    return Group([(a, b) for a in G1.elements for b in G2.elements],
                 lambda x, y: (G1.mul(x[0], y[0]), G2.mul(x[1], y[1])), (G1.e, G2.e))


r4, s4 = P("(1 2 3 4)", 4), P("(2 4)", 4)
D4 = perm_group([r4, s4], 4)
assert len(D4) == 8
e4 = tuple(range(4))


# ---------- the pair ----------

u = "grp.extensions.pair-gauss-lemma-and-sign-of-s3"
U7 = units_mod(7)
Hpm = frozenset([1, 6])
T7 = [1, 2, 3]
perm, hs = transfer_data(U7, Hpm, T7, 3)
assert [3 * t % 7 for t in T7] == [3, 6, 2]
assert hs == [1, 6, 1] and perm == [2, 0, 1]         # 3 -> t_3, 6 = 1*(-1), 9 = 2 = t_2
perm, hs = transfer_data(U7, Hpm, T7, 2)
assert [2 * t % 7 for t in T7] == [2, 4, 6] and hs == [1, 6, 6]
squares7 = {x * x % 7 for x in range(1, 7)}
assert squares7 == {1, 2, 4}
for g in range(1, 7):
    v = prod(U7, transfer_data(U7, Hpm, T7, g)[1])
    assert v == (1 if g in squares7 else 6)
    assert v == pow(g, 3, 7)
check_well_defined_and_hom(U7, Hpm)
# S3, H = <(1 2)>, transversal e, (1 3), (2 3)
H12 = frozenset([P("", 3), P("(1 2)", 3)])
T3 = [P("", 3), P("(1 3)", 3), P("(2 3)", 3)]
assert {frozenset(compose(t, h) for h in H12) for t in T3} == S3.left_cosets(H12)
assert compose(P("(1 3)", 3), P("(1 2)", 3)) == P("(1 2 3)", 3)
assert compose(P("(2 3)", 3), P("(1 2)", 3)) == P("(1 3 2)", 3)
perm, hs = transfer_data(S3, H12, T3, P("(1 2)", 3))
assert hs == [P("(1 2)", 3)] * 3
perm, hs = transfer_data(S3, H12, T3, P("(1 2 3)", 3))
assert hs == [P("(1 2)", 3), P("", 3), P("(1 2)", 3)] and perm == [1, 2, 0]
for g in S3.elements:
    v = prod(S3, transfer_data(S3, H12, T3, g)[1])
    assert v == (P("", 3) if sign(g) == 1 else P("(1 2)", 3))
check_well_defined_and_hom(S3, H12)
done(u)

# ---------- statements ----------

u = "grp.extensions.transfer"
cases = [(S3, H12), (U7, Hpm), (Q8, Q8.closure([I])), (Q8, Q8.centre()), (D4, D4.centre()),
         (A4, A4.closure([P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)])),
         (S4, S4.closure([r4, P("(1 3)", 4)])), (S3, frozenset(S3.elements)),
         (S3, S3.closure([P("(1 2 3)", 3)]))]
for G, H in cases:
    check_well_defined_and_hom(G, H)
# a non-abelian subgroup, where H' matters: S4 over D4 (index 3)
done(u)

u = "grp.extensions.transfer-cycle-formula"
for G, H in cases:
    for T in G.left_transversals(H)[:40]:
        check_cycle_formula(G, H, T)
done(u)

u = "grp.extensions.transfer-into-central-subgroup"
C2S3 = direct(cyclic(2), S3)
for G, H in [(Q8, Q8.centre()), (D4, D4.centre()), (U7, Hpm), (cyclic(12), frozenset([0, 3, 6, 9]))]:
    assert H <= G.centre()
    n = len(G) // len(H)
    T = G.left_transversals(H)[0]
    for g in G.elements:
        assert V(G, H, T, g) == frozenset([G.power(g, n)])
# z in Z(G) cap H with H non-abelian: G = C2 x S3, H = C2 x <(1 2)> is abelian; use H = C2 x S3? index 1.
# H = 1 x S3 contains no central element but e; use G = C2 x S3 and H = C2 x <(1 2)>, z = (1, e).
H = frozenset([(a, b) for a in (0, 1) for b in H12])
z = (1, P("", 3))
assert z in C2S3.centre() and z in H
T = C2S3.left_transversals(H)[0]
assert V(C2S3, H, T, z) == coset(C2S3, C2S3.power(z, 3), C2S3.derived(H)) and C2S3.power(z, 3) == z
# a non-abelian H containing a central element: G = C2 x S4, H = C2 x D4, z = (1, e), index 3
C2S4 = direct(cyclic(2), S4)
HD = frozenset([(a, b) for a in (0, 1) for b in D4.elements])   # D4 as a subgroup of S4
Dd = C2S4.derived(HD)
assert len(Dd) == 2
z = (1, e4)
T = C2S4.left_transversals(HD)[0]
assert V(C2S4, HD, T, z, Dd) == coset(C2S4, C2S4.power(z, 3), Dd) and C2S4.power(z, 3) == z
done(u)

# ---------- proofs ----------

u = "grp.extensions.transfer.proof-monomial-matrices"
# M(g) has entry h_i at (g(i), i); M(g) M(g') = M(g g'), and changing the transversal by
# t'_i = t_i k_i conjugates M(g) by diag(k_i).
G, H = S4, S4.closure([r4, P("(1 3)", 4)])
Ts = G.left_transversals(H)
T = Ts[0]


def mono(G, H, T, g):
    perm, hs = transfer_data(G, H, T, g)
    return {(perm[i], i): hs[i] for i in range(len(T))}


def mono_mul(G, A, B, n):
    out = {}
    for (i, k), a in A.items():
        for (k2, j), b in B.items():
            if k == k2:
                out[(i, j)] = G.mul(a, b)
    return out


for g in G.elements:
    for k in G.elements:
        assert mono_mul(G, mono(G, H, T, g), mono(G, H, T, k), 3) == mono(G, H, T, G.mul(g, k))
for T2 in Ts[:50]:
    # match T2 to T coset by coset: t2_i = t_i k_i
    ks = []
    for t in T:
        t2 = next(x for x in T2 if G.mul(G.inv(t), x) in H)
        ks.append(G.mul(G.inv(t), t2))
    Tm = [G.mul(T[i], ks[i]) for i in range(3)]
    Dk = {(i, i): ks[i] for i in range(3)}
    Dki = {(i, i): G.inv(ks[i]) for i in range(3)}
    for g in G.elements:
        assert mono(G, H, Tm, g) == mono_mul(G, mono_mul(G, Dki, mono(G, H, T, g), 3), Dk, 3)
done(u)

# ---------- examples ----------

u = "grp.extensions.eg-transfer-from-the-integers"
for n in range(1, 8):
    for a in range(-20, 21):
        hs = []
        for i in range(n):
            x = a + i
            j = x % n               # the representative t_j = j of the coset x + nZ
            hs.append(x - j)
        assert sum(hs) == n * a
done(u)

u = "grp.extensions.eg-transfer-from-s4-to-d4"
HD4 = S4.closure([r4, P("(1 3)", 4)])
assert HD4 == frozenset(D4.elements) and len(HD4) == 8
DD4 = S4.derived(HD4)
assert DD4 == frozenset([e4, P("(1 3)(2 4)", 4)])
classes = {coset(S4, x, DD4) for x in HD4}
assert len(classes) == 4
assert frozenset([P("(1 3)", 4), P("(2 4)", 4)]) in classes
assert frozenset([P("(1 2 3 4)", 4), P("(1 4 3 2)", 4)]) in classes
assert frozenset([P("(1 2)(3 4)", 4), P("(1 4)(2 3)", 4)]) in classes
base = check_well_defined_and_hom(S4, HD4)
for g in S4.elements:
    assert base[g] == (DD4 if sign(g) == 1 else frozenset([P("(1 3)", 4), P("(2 4)", 4)]))
# the cycle computation for (1 2): (2 3) carries the pairing 13|24 to 12|34
t = P("(2 3)", 4)
assert compose(compose(S4.inv(t), P("(1 2)", 4)), t) == P("(1 3)", 4)
g = P("(1 2)", 4)
T = [e4, t, P("(3 4)", 4)]
assert {coset(S4, x, HD4) for x in T} == S4.left_cosets(HD4)
perm, hs = transfer_data(S4, HD4, T, g)
assert sorted(len(c) for c in cycles(perm)) == [1, 2] and perm[1] == 1
done(u)

# ---------- false statements ----------

u = "grp.extensions.false-transfer-without-abelianising"
g = P("(1 2)", 3)
for t, expect in [(P("", 3), P("(1 2)", 3)), (P("(1 3)", 3), P("(2 3)", 3))]:
    perm, hs = transfer_data(S3, frozenset(S3.elements), [t], g)
    assert hs == [expect]
# with n > 1 the order of the factors matters too: S4 over D4, some g and T
found = False
for T in S4.left_transversals(HD4):
    for g in S4.elements:
        hs = transfer_data(S4, HD4, T, g)[1]
        if prod(S4, hs) != prod(S4, list(reversed(hs))):
            found = True
            break
    if found:
        break
assert found
done(u)

u = "grp.extensions.false-transfer-restricts-to-projection"
C4 = cyclic(4)
H = frozenset([0, 2])
for T in C4.left_transversals(H):
    assert V(C4, H, T, 2) == frozenset([0])          # V(2) = 2 + 2 = 0, not the class of 2
V4g = direct(cyclic(2), cyclic(2))
H = frozenset([(0, 0), (1, 0)])
for T in V4g.left_transversals(H):
    assert V(V4g, H, T, (1, 0)) == frozenset([(0, 0)])
# least order 4: groups of order 1, 2 and 3 have no subgroup other than 1 and G
for n in (1, 2, 3):
    assert {len(S) for S in cyclic(n).subgroups()} == {1, n}
done(u)

u = "grp.extensions.false-power-map-with-abelian-subgroup"
a, b = P("(1 2)", 3), P("(1 3)", 3)
assert S3.power(a, 2) == S3.e and S3.power(b, 2) == S3.e
ab = compose(a, b)
assert ab == P("(1 3 2)", 3) and S3.power(ab, 2) == P("(1 2 3)", 3) != S3.e
A3 = S3.closure([P("(1 2 3)", 3)])
base = check_well_defined_and_hom(S3, A3)
assert all(base[g] == frozenset([S3.e]) for g in S3.elements)   # the transfer S3 -> A3 is trivial
# cycle formula for g = (1 2 3) in A3: two fixed cosets, factors (1 2 3) and its conjugate (1 3 2)
T = [S3.e, P("(1 2)", 3)]
perm, hs = transfer_data(S3, A3, T, P("(1 2 3)", 3))
assert perm == [0, 1] and hs == [P("(1 2 3)", 3), P("(1 3 2)", 3)]
done(u)

# ---------- exercises ----------

u = "x.grp.extensions.transfer.01"
Hi = Q8.closure([I])
assert Hi == frozenset([ONE, I, NEG(ONE), NEG(I)])
T = [ONE, J]
perm, hs = transfer_data(Q8, Hi, T, I)
assert hs == [I, NEG(I)]
perm, hs = transfer_data(Q8, Hi, T, J)
assert perm == [1, 0] and hs == [ONE, NEG(ONE)]
base = check_well_defined_and_hom(Q8, Hi)
expect = {ONE: ONE, NEG(ONE): ONE, I: ONE, NEG(I): ONE,
          J: NEG(ONE), NEG(J): NEG(ONE), K: NEG(ONE), NEG(K): NEG(ONE)}
for g in Q8.elements:
    assert base[g] == frozenset([expect[g]])
base = check_well_defined_and_hom(Q8, Q8.centre())
assert all(base[g] == frozenset([ONE]) for g in Q8.elements)
assert all(Q8.power(g, 4) == ONE for g in Q8.elements)
done(u)

u = "x.grp.extensions.transfer.02"
C12 = cyclic(12)
H = frozenset([0, 3, 6, 9])
base = check_well_defined_and_hom(C12, H)
for x in range(12):
    assert base[x] == frozenset([3 * x % 12])
assert {3 * x % 12 for x in range(12)} == H
assert [x for x in range(12) if 3 * x % 12 == 0] == [0, 4, 8]
assert base[1] == frozenset([3]) and base[5] == frozenset([3])
done(u)

u = "x.grp.extensions.transfer.03"
r, s = r4, s4
r2 = compose(r, r)
Kv = frozenset([e4, r2, s, compose(r2, s)])
assert Kv == frozenset([e4, P("(1 3)(2 4)", 4), P("(2 4)", 4), P("(1 3)", 4)])
assert D4.is_normal(Kv) and D4.derived(Kv) == frozenset([e4])
base = check_well_defined_and_hom(D4, Kv)
assert base[r] == frozenset([r2])
assert base[s] == frozenset([r2])
assert base[compose(r, s)] == frozenset([e4])
kernel = frozenset(g for g in D4.elements if base[g] == frozenset([e4]))
assert kernel == frozenset([e4, r2, compose(r, s), compose(compose(r, r2), s)])
assert compose(r, s) == P("(1 2)(3 4)", 4) and compose(compose(r, r2), s) == P("(1 4)(2 3)", 4)
done(u)

u = "x.grp.extensions.transfer.04"
DA5 = A5.derived(A5.elements)
assert DA5 == frozenset(A5.elements)                  # A5 is perfect
for gens in ([P("(1 2 3)", 5), P("(1 2)(3 4)", 5)],      # A4 inside A5
             [P("(1 2 3 4 5)", 5), P("(2 5)(3 4)", 5)],   # D5
             [P("(1 2 3)", 5)], [P("(1 2)(3 4)", 5), P("(1 3)(2 4)", 5)]):
    H = A5.closure(gens)
    T = A5.left_transversals(H)[0]
    DH = A5.derived(H)
    for g in A5.elements:
        assert V(A5, H, T, g, DH) == DH
done(u)

u = "x.grp.extensions.transfer.05"
c = P("(1 2 3)", 3)
T = [S3.e, P("(1 2)", 3)]
assert transfer_data(S3, A3, T, c)[1] == [c, compose(P("(1 2)", 3), compose(c, P("(1 2)", 3)))]
assert V(S3, A3, T, c) == frozenset([S3.e]) and S3.power(c, 2) != S3.e
# the true part: V(g) = g^2 H' for g outside a subgroup of index 2
for G, H in [(S3, A3), (D4, Kv), (D4, D4.closure([r4])), (S4, S4.closure([P("(1 2 3)", 4), P("(1 2)(3 4)", 4)])),
             (Q8, Hi)]:
    assert 2 * len(H) == len(G)
    T = G.left_transversals(H)[0]
    DH = G.derived(H)
    for g in G.elements:
        if g not in H:
            assert V(G, H, T, g, DH) == coset(G, G.power(g, 2), DH)
done(u)

u = "x.grp.extensions.transfer.06"
for G, H in [(S3, H12), (S4, HD4), (A4, A4.closure([P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)])), (Q8, Hi), (D4, Kv)]:
    DH = G.derived(H)
    T = G.left_transversals(H)[0]
    for R in G.right_transversals(H)[:60]:
        for g in G.elements:
            assert V_right(G, H, R, g, DH) == V(G, H, T, g, DH)
done(u)

u = "x.grp.extensions.transfer.07"
# finite: a proper subgroup never has an injective transfer (instances: every subgroup of S4, Q8, D4)
for G in (S4, Q8, D4, A4):
    for H in G.subgroups():
        if len(H) == len(G):
            continue
        T = G.left_transversals(H)[0]
        DH = G.derived(H)
        vals = {V(G, H, T, g, DH) for g in G.elements}
        assert len(vals) < len(G)
# Z -> 2Z: V(a) = 2a, a bijection Z -> 2Z
for a in range(-10, 11):
    hs = [(a + i) - ((a + i) % 2) for i in range(2)]
    assert sum(hs) == 2 * a
done(u)

u = "x.grp.extensions.transfer.10"
VA = A4.closure([P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)])
a = P("(1 2)(3 4)", 4)
t = P("(1 2 3)", 4)
t2 = compose(t, t)
T = [e4, t, t2]
perm, hs = transfer_data(A4, VA, T, a)
assert perm == [0, 1, 2]
assert hs == [a, compose(compose(A4.inv(t), a), t), compose(compose(A4.inv(t2), a), t2)]
assert prod(A4, hs) == e4
# the flawed step (3) claims a t = (t a t^-1) t; that is false: (t a t^-1) t = t a != a t
tat = compose(compose(t, a), A4.inv(t))
assert compose(a, t) == P("(2 4 3)", 4) and compose(t, a) == P("(1 3 4)", 4)
assert compose(tat, t) == compose(t, a) != compose(a, t)
assert tat in VA
# the correct rewriting a t = t (t^-1 a t)
assert compose(t, compose(compose(A4.inv(t), a), t)) == compose(a, t)
# t a t^-1 is the factor the right-coset recipe r_i g = h_i r_sigma(i) attaches to r = t:
# e, t, t^2 is also a right transversal (V4 is normal), and t a = (t a t^-1) t with sigma fixing t
R = [e4, t, t2]
assert {frozenset(compose(h, r) for h in VA) for r in R} == {coset(A4, x, VA) for x in R}
right_factors = []
for r in R:
    x = compose(r, a)
    js = [j for j in range(3) if compose(x, A4.inv(R[j])) in VA]
    assert len(js) == 1
    right_factors.append(compose(x, A4.inv(R[js[0]])))
assert right_factors[1] == tat
# step (4) is correct: a t^2 = t^2 (t^-2 a t^2), and t^-2 a t^2 = t a t^-1
assert compose(t2, compose(compose(A4.inv(t2), a), t2)) == compose(a, t2)
assert A4.inv(t2) == t and t2 == A4.inv(t)
# step (1): a is in V4 and V4 is normal in A4, so a fixes every left coset of V4
assert a in VA and A4.is_normal(VA)
assert all(coset(A4, compose(a, x), VA) == coset(A4, x, VA) for x in T)
flawed = [a, tat, compose(compose(A4.inv(t2), a), t2)]
assert compose(compose(A4.inv(t2), a), t2) == compose(compose(t, a), A4.inv(t))
assert prod(A4, flawed) == a != e4
assert set(hs) == {a, P("(1 3)(2 4)", 4), P("(1 4)(2 3)", 4)}
assert compose(compose(t, a), A4.inv(t)) == P("(1 4)(2 3)", 4)
assert compose(compose(A4.inv(t), a), t) == P("(1 3)(2 4)", 4)
# A4' = V4, so every homomorphism A4 -> V4 is trivial
assert A4.derived(A4.elements) == VA
base = check_well_defined_and_hom(A4, VA)
assert all(base[g] == frozenset([e4]) for g in A4.elements)
done(u)

u = "x.grp.extensions.transfer.11"
# H normal: V(h) = prod t_i^-1 h t_i  (mod H')
for G, H in [(A4, VA), (S4, S4.closure([P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)])),
             (D4, D4.closure([r4])), (S3, A3), (Q8, Hi), (S4, frozenset(A4.elements))]:
    assert G.is_normal(H)
    DH = G.derived(H)
    for T in G.left_transversals(H)[:20]:
        for h in H:
            val = prod(G, [G.mul(G.mul(G.inv(t), h), t) for t in T])
            assert V(G, H, T, h, DH) == coset(G, val, DH)
# part (b): the transfer from S4 to V4 is trivial on V4; the six permutations fixing 4 are a transversal
V4s = S4.closure([P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)])
T = [x for x in S4.elements if x[3] == 3]
assert len(T) == 6 and {coset(S4, x, V4s) for x in T} == S4.left_cosets(V4s)
for h in V4s:
    assert V(S4, V4s, T, h) == frozenset([e4])
    if h != e4:
        conj = [compose(compose(S4.inv(t), h), t) for t in T]
        assert sorted(conj) == sorted([x for x in V4s if x != e4] * 2)
done(u)

u = "x.grp.extensions.transfer.12"


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))


for p in [q for q in range(3, 80) if is_prime(q)]:
    n = (p - 1) // 2
    squares = {x * x % p for x in range(1, p)}
    assert len(squares) == n
    for g in range(1, p):
        mu = sum(1 for i in range(1, n + 1) if g * i % p > n)
        euler = pow(g, n, p)
        assert euler in (1, p - 1)
        assert (euler == 1) == (g in squares)
        assert (1 if mu % 2 == 0 else p - 1) == euler
        if p <= 23:
            Up = units_mod(p)
            v = prod(Up, transfer_data(Up, frozenset([1, p - 1]), list(range(1, n + 1)), g)[1])
            assert v == euler
# the worked case p = 7 in the solution: mu(3) = 1, mu(2) = 2
assert sum(1 for i in (1, 2, 3) if 3 * i % 7 > 3) == 1
assert sum(1 for i in (1, 2, 3) if 2 * i % 7 > 3) == 2
done(u)

u = "x.grp.extensions.transfer.13"


def check_transitivity(G, H, Kk):
    DH, DK = G.derived(H), G.derived(Kk)
    TG = G.left_transversals(H)[0]
    TH = [x for x in G.left_transversals(Kk)[0]]
    # a left transversal of K in H
    cos = []
    for x in sorted(H, key=repr):
        if not any(G.mul(G.inv(y), x) in Kk for y in cos):
            cos.append(x)
    TH = cos
    assert len(TH) * len(Kk) == len(H)
    TGK = [G.mul(t, u_) for t in TG for u_ in TH]
    assert {coset(G, x, Kk) for x in TGK} == G.left_cosets(Kk)
    for g in G.elements:
        hs = transfer_data(G, H, TG, g)[1]
        lhs = V(G, Kk, TGK, g, DK)
        rhs = coset(G, prod(G, [prod(G, transfer_data(G, Kk, TH, h)[1]) for h in hs]), DK)
        assert lhs == rhs
        # and it only depends on V_{G->H}(g): H' maps into K' under the transfer H -> K/K'
    for x in DH:
        assert coset(G, prod(G, transfer_data(G, Kk, TH, x)[1]), DK) == DK


check_transitivity(S4, HD4, S4.closure([P("(1 3)", 4), P("(2 4)", 4)]))
check_transitivity(S4, frozenset(A4.elements), S4.closure([P("(1 2)(3 4)", 4), P("(1 3)(2 4)", 4)]))
check_transitivity(S4, HD4, S4.closure([r4]))
done(u)

u = "x.grp.extensions.transfer.14"
C5 = cyclic(5)
G = direct(S3, C5)
Pp = frozenset([(S3.e, c) for c in range(5)])
assert Pp <= G.centre()
T = G.left_transversals(Pp)[0]
base = check_well_defined_and_hom(G, Pp)
for g in G.elements:
    assert base[g] == frozenset([G.power(g, 6)])
kernel = frozenset(g for g in G.elements if base[g] == frozenset([G.e]))
assert kernel == frozenset([(x, 0) for x in S3.elements])
assert {G.power(x, 6) for x in Pp} == Pp
done(u)

u = "x.grp.extensions.transfer.15"


def dihedral(n):
    return perm_group([tuple((i + 1) % n for i in range(n)), tuple((-i) % n for i in range(n))], n)


for G in (S3, dihedral(5), dihedral(7), direct(S3, cyclic(3))):
    assert len(G) % 2 == 0 and (len(G) // 2) % 2 == 1
    t = next(x for x in G.elements if G.order(x) == 2)
    H = frozenset([G.e, t])
    T = G.left_transversals(H)[0]
    perm, hs = transfer_data(G, H, T, t)
    fixed = sum(1 for c in cycles(perm) if len(c) == 1)
    assert fixed % 2 == 1
    assert prod(G, hs) == t
    base = check_well_defined_and_hom(G, H)
    kernel = [g for g in G.elements if base[g] == frozenset([G.e])]
    assert 2 * len(kernel) == len(G)
done(u)

u = "x.grp.extensions.transfer.16"
for n in (3, 4, 5):
    Sn = perm_group([P("(1 2)", n), tuple((i + 1) % n for i in range(n))], n)
    last = n - 1
    H = frozenset(g for g in Sn.elements if g[last] == last)
    DH = Sn.derived(H)
    assert all(sign(x) == 1 for x in DH) and 2 * len(DH) == len(H)
    T = Sn.left_transversals(H)[0]
    g = P("(1 2)", n)
    perm, hs = transfer_data(Sn, H, T, g)
    assert sorted(len(c) for c in cycles(perm)) == [1] * (n - 2) + [2]
    for x in Sn.elements:
        v = prod(Sn, transfer_data(Sn, H, T, x)[1])
        assert sign(v) == sign(x) ** n
done(u)

u = "x.grp.extensions.transfer.17"


def semidirect_cyclic(m, k, r):
    """C_m x| C_k with the generator of C_k acting as multiplication by r."""
    assert pow(r, k, m) == 1
    return Group([(a, b) for a in range(m) for b in range(k)],
                 lambda x, y: ((x[0] + pow(r, x[1], m) * y[0]) % m, (x[1] + y[1]) % k), (0, 0))


for G, x in [(semidirect_cyclic(3, 4, 2), (0, 1)), (semidirect_cyclic(5, 4, 2), (0, 1)),
             (semidirect_cyclic(5, 4, 4), (0, 1)), (semidirect_cyclic(7, 4, 6), (0, 1)),
             (semidirect_cyclic(3, 8, 2), (0, 1))]:
    Pp = G.closure([x])
    m = len(G) // len(Pp)
    assert m % 2 == 1 and len(Pp) in (4, 8)
    P2 = G.closure([G.power(x, 2)])
    T = G.left_transversals(Pp)[0]
    perm, hs = transfer_data(G, Pp, T, x)
    assert all(len(c) == 1 or len(c) % 2 == 0 for c in cycles(perm))
    fixed = sum(1 for c in cycles(perm) if len(c) == 1)
    assert fixed % 2 == 1
    for c in cycles(perm):
        y = G.mul(G.mul(G.inv(T[c[0]]), G.power(x, len(c))), T[c[0]])
        assert (y not in P2) == (len(c) == 1)
    assert prod(G, hs) not in P2
    base = check_well_defined_and_hom(G, Pp)
    kernel = [g for g in G.elements if next(iter(base[g])) in P2]
    assert 2 * len(kernel) == len(G)
done(u)
