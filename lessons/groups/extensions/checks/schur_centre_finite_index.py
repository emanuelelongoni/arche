"""Checks of the concrete claims in 07-schur-centre-finite-index.md.

Run from the cluster directory: python3 checks/schur_centre_finite_index.py
Plain Python. Groups are built as sets of hashable elements with a product function `mul(g, h)`
that means "g h" in the lesson's sense: permutations compose right to left, (g h)(i) = g(h(i)).
Commutators follow grp.solvable.commutator: [a, b] = a b a^-1 b^-1.
Infinite groups (Z x S_3, the Heisenberg groups H_m, D_infinity, Z^2 x| C_2) are checked on windows of
elements; the window is named beside each check. Points of permutations are numbered from 0 here.
"""
from itertools import permutations, product


def done(unit):
    print("ok", unit)


# --- finite groups as explicit products ----------------------------------------------------------

class Group:
    def __init__(self, elements, mul, e):
        self.els = list(elements)
        self.mul = mul
        self.e = e
        index = {g: i for i, g in enumerate(self.els)}
        assert len(index) == len(self.els)
        self.inv = {}
        for g in self.els:
            for h in self.els:
                if mul(g, h) == e:
                    self.inv[g] = h
                    break
        assert len(self.inv) == len(self.els)

    def comm(self, a, b):
        m = self.mul
        return m(m(a, b), m(self.inv[a], self.inv[b]))

    def centre(self):
        m = self.mul
        return [z for z in self.els if all(m(z, g) == m(g, z) for g in self.els)]

    def commutators(self):
        return {self.comm(a, b) for a in self.els for b in self.els}

    def generated(self, gens):
        S, frontier = {self.e}, [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return S

    def derived(self):
        return self.generated(list(self.commutators()))

    def power(self, g, k):
        out = self.e
        for _ in range(k):
            out = self.mul(out, g)
        return out

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv[g])


def pmul(p, q):
    return tuple(p[q[i]] for i in range(len(q)))


def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return tuple(p)


def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


def perm_group(n, gens):
    e = tuple(range(n))
    tmp = Group([e], pmul, e)
    els = tmp.generated(gens)
    return Group(els, pmul, e)


S3 = Group(permutations(range(3)), pmul, (0, 1, 2))
A4 = Group([p for p in permutations(range(4)) if sign(p) == 1], pmul, (0, 1, 2, 3))
r4, s4 = cyc(4, (0, 1, 2, 3)), cyc(4, (1, 3))
D4 = perm_group(4, [r4, s4])


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


ONE, I_, J_, K_ = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
Q8 = Group([tuple(s * x for x in u) for u in (ONE, I_, J_, K_) for s in (1, -1)], qmul, ONE)


def mmul3(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)


ID2 = (1, 0, 0, 1)
SL23 = Group([m for m in product(range(3), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 3 == 1], mmul3, ID2)


def direct(G, H):
    els = [(g, h) for g in G.els for h in H.els]
    return Group(els, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])), (G.e, H.e))


def cyclic(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def metacyclic(m, n, t):
    """C_m x| C_n with b a b^-1 = a^t, elements (i, j) = a^i b^j."""
    def mul(x, y):
        return ((x[0] + pow(t, x[1], m) * y[0]) % m, (x[1] + y[1]) % n)
    return Group([(i, j) for i in range(m) for j in range(n)], mul, (0, 0))


def alt_form_group(d):
    """G_d: pairs (v, w), v in F_2^d, w in F_2^{pairs i<j}, product with the cocycle sum v_i v'_j e_ij."""
    pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]

    def mul(x, y):
        v, w = x
        v2, w2 = y
        return (tuple((a + b) % 2 for a, b in zip(v, v2)),
                tuple((w[k] + w2[k] + v[i] * v2[j]) % 2 for k, (i, j) in enumerate(pairs)))

    els = [(v, w) for v in product(range(2), repeat=d) for w in product(range(2), repeat=len(pairs))]
    e = ((0,) * d, (0,) * len(pairs))
    G = Group.__new__(Group)
    G.els, G.mul, G.e = els, mul, e
    # inverse: (v, w)^-1 = (v, w + beta(v, v)), since beta is bilinear and we are in characteristic 2
    G.inv = {(v, w): (v, tuple((w[k] + v[i] * v[j]) % 2 for k, (i, j) in enumerate(pairs))) for v, w in els}
    for g in els[:: max(1, len(els) // 64)]:
        assert mul(g, G.inv[g]) == e
    return G, pairs


def mul_many(G, *gs):
    out = G.e
    for g in gs:
        out = G.mul(out, g)
    return out


# --- Heisenberg groups H_m and Z x S_3, D_infinity, Z^2 x| C_2: explicit products ----------------

def hmul(m):
    def mul(g, h):
        a, b, c = g
        a2, b2, c2 = h
        return (a + a2, b + b2, (c + c2 + a * b2) % m)
    return mul


def hinv(m):
    return lambda g: (-g[0], -g[1], (-g[2] + g[0] * g[1]) % m)


def hcomm(m):
    mul, inv = hmul(m), hinv(m)
    return lambda g, h: mul(mul(g, h), mul(inv(g), inv(h)))


def hpow(m, g, k):
    mul, out = hmul(m), (0, 0, 0)
    for _ in range(k):
        out = mul(out, g)
    return out


def window_h(m, R=4):
    return [(a, b, c) for a in range(-R, R + 1) for b in range(-R, R + 1) for c in range(m)]


# --- grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares ----------------------------------
# Case 1: Z x S_3 on the window |k| <= 4.
assert S3.centre() == [S3.e]
comS3 = S3.commutators()
A3 = {p for p in S3.els if sign(p) == 1}
assert comS3 == A3 and len(comS3) == 3 and S3.derived() == A3
x12, y123 = cyc(3, (0, 1)), cyc(3, (0, 1, 2))
assert S3.comm(x12, y123) == y123 and S3.comm(y123, x12) == cyc(3, (0, 2, 1))
ZS3 = [(k, p) for k in range(-4, 5) for p in S3.els]
zs_mul = lambda g, h: (g[0] + h[0], pmul(g[1], h[1]))
zs_inv = lambda g: (-g[0], S3.inv[g[1]])
zs_comm = lambda g, h: zs_mul(zs_mul(g, h), zs_mul(zs_inv(g), zs_inv(h)))
for g in ZS3:
    for h in ZS3[::7]:
        assert zs_comm(g, h) == (0, S3.comm(g[1], h[1]))
central = [g for g in ZS3 if all(zs_mul(g, h) == zs_mul(h, g) for h in ZS3)]
assert central == [(k, S3.e) for k in range(-4, 5)]                 # Z(G) = Z x 1, index 6
assert {zs_comm(g, h) for g in ZS3 for h in ZS3} == {(0, p) for p in A3}   # three commutators, = 0 x A_3
# Case 2: H_2 on a window.
W2 = window_h(2)
mul2, comm2 = hmul(2), hcomm(2)
for g in W2[::3]:
    for h in W2[::5]:
        assert comm2(g, h) == (0, 0, (g[0] * h[1] - h[0] * g[1]) % 2)
        assert mul2(g, h) == mul2(comm2(g, h), mul2(h, g))
cent2 = [g for g in W2 if all(mul2(g, h) == mul2(h, g) for h in W2)]
assert cent2 == [g for g in W2 if g[0] % 2 == 0 and g[1] % 2 == 0]
assert len({(g[0] % 2, g[1] % 2) for g in W2}) == 4                   # four cosets of the centre
assert {comm2(g, h) for g in W2 for h in W2[::3]} == {(0, 0, 0), (0, 0, 1)}
assert 3 <= 36 and 2 <= 16
done("grp.extensions.pair-z-times-s3-and-heisenberg-mod-squares")
# x.grp.extensions.schur-centre-finite-index.14 (where else): Z x S_3 is generated by (1, e), (0, (1 2)),
# (0, (1 2 3)); its centre Z x 1 is infinite and G' = 0 x A_3 is finite (both asserted just above)
assert S3.generated([x12, y123]) == set(S3.els)
assert all(g == zs_mul((g[0], S3.e), (0, g[1])) for g in ZS3)
print("ok instances of x.grp.extensions.schur-centre-finite-index.14")

# --- the formulas of the introduction (power, generation), on windows ----------------------------
for m in (2, 3, 5, 0):
    M = m if m else 10 ** 9      # m = 0 stands for the integer group (third coordinate not reduced)
    for g in window_h(min(M, 3), 3):
        for k in range(0, 9):
            a, b, c = g
            assert hpow(M, g, k) == (k * a, k * b, (k * c + k * (k - 1) // 2 * a * b) % M)
        assert hinv(M)(g) == (-g[0], -g[1], (-g[2] + g[0] * g[1]) % M)
    for a, b, c in product(range(-3, 4), range(-3, 4), range(3)):
        xa = hpow(M, (1, 0, 0), a) if a >= 0 else hpow(M, hinv(M)((1, 0, 0)), -a)
        yb = hpow(M, (0, 1, 0), b) if b >= 0 else hpow(M, hinv(M)((0, 1, 0)), -b)
        zc = hpow(M, (0, 0, 1), c)
        assert hmul(M)(hmul(M)(xa, yb), zc) == (a, b, (a * b + c) % M)
    assert hcomm(M)((1, 0, 0), (0, 1, 0)) == (0, 0, 1)
print("ok formulas for the Heisenberg groups (introduction)")

# --- grp.extensions.eg-exponent-in-small-groups ------------------------------------------------


def exponent(G, S):
    from math import lcm
    out = 1
    for g in S:
        out = lcm(out, G.order(g))
    return out


table = {"S3": (S3, 6, 3, 3, 3), "D4": (D4, 4, 2, 2, 2), "Q8": (Q8, 4, 2, 2, 2),
         "A4": (A4, 12, 4, 4, 2), "SL23": (SL23, 12, 8, 8, 4)}
for name, (G, n, ncomm, nder, ex) in table.items():
    Zg = G.centre()
    assert len(G.els) // len(Zg) == n, name
    C, D = G.commutators(), G.derived()
    assert len(C) == ncomm and len(D) == nder and exponent(G, D) == ex, name
    assert n % ex == 0 and ncomm <= (n - 1) ** 2 + 1, name
assert D4.derived() == {D4.e, pmul(r4, r4)}
assert Q8.derived() == {ONE, (-1, 0, 0, 0)}
V4 = {(0, 1, 2, 3), cyc(4, (0, 1), (2, 3)), cyc(4, (0, 2), (1, 3)), cyc(4, (0, 3), (1, 2))}
assert A4.derived() == V4
DSL = SL23.derived()
assert sum(1 for g in DSL if SL23.order(g) == 2) == 1 and sum(1 for g in DSL if SL23.order(g) == 4) == 6  # Q_8
assert 8 % 12 != 0 and 12 % 8 != 0
done("grp.extensions.eg-exponent-in-small-groups")

# --- instances of the statements (not counted as `script` marks) ------------------------------
G3, _ = alt_form_group(3)
for name, G in (("S3", S3), ("D4", D4), ("Q8", Q8), ("A4", A4), ("SL23", SL23), ("G3", G3)):
    Zs = set(G.centre())
    n = len(G.els) // len(Zs)
    # commutators depend only on cosets of the centre
    for a in G.els[:: max(1, len(G.els) // 12)]:
        for b in G.els[:: max(1, len(G.els) // 12)]:
            for z in Zs:
                for w in list(Zs)[:4]:
                    assert G.comm(G.mul(a, z), G.mul(b, w)) == G.comm(a, b)
    # exponent theorem and the count of commutators
    assert all(G.power(g, n) == G.e for g in G.derived()), name
    assert len(G.commutators()) <= (n - 1) ** 2 + 1
    # the lemma: c^n central and c^(n+1) = [x, y^2] [y x y^-1, y]^(n-1)
    for x in G.els:
        for y in G.els[:: max(1, len(G.els) // 24)]:
            c = G.comm(x, y)
            assert G.power(c, n) in Zs
            rhs = G.mul(G.comm(x, G.mul(y, y)), G.power(G.comm(G.conj(y, x), y), n - 1))
            assert G.power(c, n + 1) == rhs, name
print("ok instances: commutators-depend-on-cosets, derived-exponent-divides-index, commutator-power-shortens")

# --- grp.extensions.schur-centre-finite-index, Proofs A and B: instances ------------------------
# Proof A: n^(n^3+1) <= n^(2 n^3) for n >= 1.
for n in range(1, 40):
    assert n ** 3 + 1 <= 2 * n ** 3 and n ** (n ** 3 + 1) <= n ** (2 * n ** 3)
# Proof B and clause 2: the commutator length of every element of G' is at most n m <= n^3,
# and |G'| <= m^(nm) <= n^(2 n^3); clause 4 (exponent divides n) in the same groups.
for name, G in (("S3", S3), ("D4", D4), ("Q8", Q8), ("A4", A4), ("SL23", SL23), ("G3", G3)):
    Zs = set(G.centre())
    n = len(G.els) // len(Zs)
    S = list(G.commutators())
    m = len(S)
    length, frontier, L = {G.e: 0}, [G.e], 0
    while frontier:                 # breadth-first search: products of commutators by length
        L += 1
        new = []
        for x in frontier:
            for c in S:
                y = G.mul(x, c)
                if y not in length:
                    length[y] = L
                    new.append(y)
        frontier = new
    D = G.derived()
    assert set(length) == D, name
    assert max(length.values()) <= n * m <= n ** 3, name
    assert len(D) <= m ** (n * m) and m ** (n * m) <= n ** (2 * n ** 3), name
    assert all(G.power(g, n) == G.e for g in D), name
print("ok instances: grp.extensions.schur-centre-finite-index (clauses 1 to 4, Proofs A and B)")

# --- grp.extensions.false-abelian-subgroup-of-finite-index-suffices ----------------------------
# D_infinity as pairs (eps, t) meaning k -> eps k + t; (f g)(k) = f(g(k)).
dmul = lambda f, g: (f[0] * g[0], f[0] * g[1] + f[1])
dinv = lambda f: (f[0], -f[0] * f[1])
dcomm = lambda f, g: dmul(dmul(f, g), dmul(dinv(f), dinv(g)))
E, r, s = (1, 0), (1, 1), (-1, 0)


def rpow(t):
    return (1, t)


assert dmul(dmul(s, r), dinv(s)) == dinv(r)
for t in range(-10, 11):
    assert dmul(dmul(s, rpow(t)), dinv(s)) == rpow(-t)
    assert dcomm(s, rpow(t)) == rpow(-2 * t)
assert dcomm(s, r) == rpow(-2) and dcomm(s, rpow(2)) == rpow(-4) and dcomm(s, r) != dcomm(s, rpow(2))
win = [(e_, t) for e_ in (1, -1) for t in range(-10, 11)]
assert [f for f in win if dmul(f, r) == dmul(r, f) and dmul(f, s) == dmul(s, f)] == [E]
# every element is r^t or r^t s
assert all(f == rpow(f[1]) or f == dmul(rpow(f[1]), s) for f in win)
done("grp.extensions.false-abelian-subgroup-of-finite-index-suffices")

# --- grp.extensions.false-converse-of-schur (truncations to k places) -------------------------


def central_product(k):
    def mul(g, h):
        a, b, c = g
        a2, b2, c2 = h
        return (tuple((u + v) % 2 for u, v in zip(a, a2)), tuple((u + v) % 2 for u, v in zip(b, b2)),
                (c + c2 + sum(u * v for u, v in zip(a, b2))) % 2)
    els = [(a, b, c) for a in product(range(2), repeat=k) for b in product(range(2), repeat=k) for c in range(2)]
    return Group(els, mul, ((0,) * k, (0,) * k, 0))


for k in (1, 2, 3):
    G = central_product(k)
    assert len(G.els) == 2 ** (2 * k + 1)
    # associativity on all triples for k = 1, 2 and a sample for k = 3
    step = 1 if k < 3 else 7
    for g in G.els[::step]:
        for h in G.els[::step]:
            for f in G.els[::step]:
                assert G.mul(G.mul(g, h), f) == G.mul(g, G.mul(h, f))
    z = ((0,) * k, (0,) * k, 1)
    assert set(G.centre()) == {G.e, z}
    assert G.derived() == {G.e, z} and G.commutators() == {G.e, z}
    for g in G.els:
        assert len({G.conj(h, g) for h in G.els}) <= 2
        assert G.inv[g] == (g[0], g[1], (g[2] + sum(u * v for u, v in zip(g[0], g[1]))) % 2)
    for i in range(k):
        ei = tuple(1 if j == i else 0 for j in range(k))
        xi, yi = (ei, (0,) * k, 0), ((0,) * k, ei, 0)
        assert G.comm(xi, yi) == z
        sub = G.generated([xi, yi])
        assert len(sub) == 8 and G.order(xi) == 2 and G.order(yi) == 2
        assert G.mul(xi, yi) == (ei, ei, 1) and G.power(G.mul(xi, yi), 2) == z and G.order(G.mul(xi, yi)) == 4
    assert len(G.els) // 2 == 4 ** k      # the index of the centre grows with k
    # x.grp.extensions.schur-centre-finite-index.15: every element has order dividing 4, G' = {e, z}
    assert all(G.power(g, 2) == ((0,) * k, (0,) * k, sum(u * v for u, v in zip(g[0], g[1])) % 2) for g in G.els)
    assert all(G.power(g, 4) == G.e for g in G.els)
done("grp.extensions.false-converse-of-schur")

# --- x.grp.extensions.schur-centre-finite-index.15: the restricted product of copies of S_3 ------
# truncations S_3^k, k = 1, 2, 3: trivial centre, every class of size at most 3^k, |G'| = 3^k,
# exponent dividing 6
Gk = S3
for k in (1, 2, 3):
    if k > 1:
        Gk = direct(Gk, S3)
    assert len(Gk.centre()) == 1
    for g in Gk.els[:: max(1, len(Gk.els) // 40)]:
        assert len({Gk.conj(h, g) for h in Gk.els}) <= 3 ** k
    assert len(Gk.derived()) == 3 ** k
    assert all(Gk.power(g, 6) == Gk.e for g in Gk.els)
print("ok instances of x.grp.extensions.schur-centre-finite-index.15")

# --- grp.extensions.false-central-by-finite-is-finite-times-abelian ---------------------------
W = window_h(2, 5)
assert [g for g in W if all(mul2(g, h) == mul2(h, g) for h in W)] == [g for g in W if g[0] % 2 == 0 and g[1] % 2 == 0]
for g in W:
    if (g[0], g[1]) != (0, 0):
        assert all(hpow(2, g, k) != (0, 0, 0) for k in range(1, 41))
assert hpow(2, (0, 0, 1), 2) == (0, 0, 0) and comm2((1, 0, 0), (0, 1, 0)) == (0, 0, 1)
for c, c2 in product(range(2), repeat=2):
    for a0, b0, a1, b1 in product(range(-2, 3), repeat=4):
        g, h = (1 + 2 * a0, 2 * b0, c), (2 * a1, 1 + 2 * b1, c2)    # lifts of (1, 0) and (0, 1) modulo centre
        assert comm2(g, h) == (0, 0, 1)
    assert comm2((1, 0, c), (0, 1, c2)) == (0, 0, 1)                  # the lifts of the generators of Z^2
done("grp.extensions.false-central-by-finite-is-finite-times-abelian")

# --- grp.extensions.false-commutators-fill-the-derived-subgroup --------------------------------
G4, pairs4 = alt_form_group(4)
assert len(G4.els) == 1024
Wsub = {g for g in G4.els if g[0] == (0, 0, 0, 0)}
gens = [(tuple(1 if j == i else 0 for j in range(4)), (0,) * 6) for i in range(4)]
# centre: (v, w) commutes with the four generators (and so with everything) iff v = 0
cent4 = {g for g in G4.els if all(G4.mul(g, h) == G4.mul(h, g) for h in gens)}
assert cent4 == Wsub and len(G4.els) // len(cent4) == 16
comms4 = set()
for v in product(range(2), repeat=4):
    for v2 in product(range(2), repeat=4):
        comms4.add(G4.comm((v, (0,) * 6), (v2, (0,) * 6)))
# commutators do not depend on w (w is central), so these are all of them
for g in G4.els[::37]:
    for h in G4.els[::41]:
        assert G4.comm(g, h) in comms4
assert len(comms4) == 36
D4G = G4.generated(list(comms4))
assert D4G == Wsub and len(D4G) == 64
target = ((0, 0, 0, 0), tuple(1 if p in ((0, 1), (2, 3)) else 0 for p in pairs4))
assert target in D4G and target not in comms4
assert G4.mul(G4.comm(gens[0], gens[1]), G4.comm(gens[2], gens[3])) == target
done("grp.extensions.false-commutators-fill-the-derived-subgroup")

# --- x.grp.extensions.schur-centre-finite-index.01 ----------------------------------------------
for K, zK, cK in ((Q8, {ONE, (-1, 0, 0, 0)}, {ONE, (-1, 0, 0, 0)}), (A4, {A4.e}, V4)):
    assert set(K.centre()) == zK and K.commutators() == cK and K.derived() == cK
    n = len(K.els) // len(zK)
    assert len(cK) <= n * n and n % exponent(K, cK) == 0 and (n - 1) ** 2 + 1 in (10, 122)
assert qmul(qmul(I_, J_), qmul(Q8.inv[I_], Q8.inv[J_])) == (-1, 0, 0, 0)
c0 = A4.comm(cyc(4, (0, 1, 2)), cyc(4, (0, 1, 3)))
assert c0 == cyc(4, (0, 1), (2, 3))
assert {A4.conj(g, c0) for g in (A4.e, cyc(4, (0, 1, 2)), cyc(4, (0, 2, 1)))} == V4 - {A4.e}
# the direct-product reduction, on a window of Z
for K in (Q8, A4):
    Zw = [(k, g) for k in range(-3, 4) for g in K.els]
    zmul = lambda g, h, K=K: (g[0] + h[0], K.mul(g[1], h[1]))
    cen = [g for g in Zw if all(zmul(g, h) == zmul(h, g) for h in Zw)]
    assert cen == [(k, g) for k in range(-3, 4) for g in K.els if g in set(K.centre())]
done("x.grp.extensions.schur-centre-finite-index.01")

# --- x.grp.extensions.schur-centre-finite-index.02 ----------------------------------------------
for m in (2, 3, 4, 5):
    Wm = window_h(m, 2 * m)
    mulm, commm = hmul(m), hcomm(m)
    test = [g for g in Wm if abs(g[0]) <= 2 and abs(g[1]) <= 2] + [(m, 0, 0), (0, m, 0), (m, m, 1)]
    cent = [g for g in Wm if all(mulm(g, h) == mulm(h, g) for h in test)]
    assert cent == [g for g in Wm if g[0] % m == 0 and g[1] % m == 0]
    assert len({(g[0] % m, g[1] % m) for g in Wm}) == m * m
    C = {commm(g, h) for g in test for h in test}
    assert C == {(0, 0, c) for c in range(m)}
    for d in range(m):
        assert commm((d, 0, 0), (0, 1, 0)) == (0, 0, d)
    assert all(hpow(m, (0, 0, c), m) == (0, 0, 0) for c in range(m)) and (m * m) % m == 0
done("x.grp.extensions.schur-centre-finite-index.02")

# --- x.grp.extensions.schur-centre-finite-index.03 and .04: instances ---------------------------
C2D4 = direct(cyclic(2), D4)
C4C4 = metacyclic(4, 4, 3)
for G in (D4, Q8, C2D4, C4C4):
    Zs = G.centre()
    assert len(G.els) // len(Zs) == 4 and len(G.derived()) == 2
print("ok instances of x.grp.extensions.schur-centre-finite-index.04")

# --- x.grp.extensions.schur-centre-finite-index.05 ----------------------------------------------
assert len(SL23.els) == 24 and set(SL23.centre()) == {ID2, (2, 0, 0, 2)}
assert len(SL23.derived()) == 8 and 12 % 8 != 0
a_, b_ = (0, 1, 2, 0), (1, 1, 1, 2)
assert all((m[0] * m[3] - m[1] * m[2]) % 3 == 1 for m in (a_, b_))
ab = mmul3(a_, b_)
assert ab == (1, 2, 2, 2) and mmul3(SL23.inv[a_], SL23.inv[b_]) == ab
assert SL23.comm(a_, b_) == (2, 0, 0, 2) == mmul3(ab, ab)
assert exponent(SL23, SL23.derived()) == 4
done("x.grp.extensions.schur-centre-finite-index.05")

# --- x.grp.extensions.schur-centre-finite-index.07 ----------------------------------------------
sw = lambda u: (u[1], u[0])
smul = lambda g, h: ((g[0][0] + (sw(h[0]) if g[1] else h[0])[0], g[0][1] + (sw(h[0]) if g[1] else h[0])[1]),
                     (g[1] + h[1]) % 2)
sinv = lambda g: ((-(sw(g[0]) if g[1] else g[0])[0], -(sw(g[0]) if g[1] else g[0])[1]), g[1])
scomm = lambda g, h: smul(smul(g, h), smul(sinv(g), sinv(h)))
Win = [((p, q), e_) for p in range(-4, 5) for q in range(-4, 5) for e_ in (0, 1)]
for g in Win[::5]:
    assert smul(g, sinv(g)) == ((0, 0), 0)
    for h in Win[::7]:
        for f in Win[::11]:
            assert smul(smul(g, h), f) == smul(g, smul(h, f))
S_ = ((0, 0), 1)
assert smul(smul(S_, ((1, 0), 0)), sinv(S_)) == ((0, 1), 0)
for p, q in product(range(-4, 5), repeat=2):
    assert scomm(S_, ((p, q), 0)) == ((q - p, p - q), 0)
# every commutator in the window lies on the anti-diagonal, and all of it is reached
C7 = {scomm(g, h) for g in Win for h in Win[::3]}
assert all(c[1] == 0 and c[0][0] == -c[0][1] for c in C7)
assert {c[0][0] for c in C7} >= set(range(-8, 9))
cent7 = [g for g in Win if all(smul(g, h) == smul(h, g) for h in Win)]
assert cent7 == [((t, t), 0) for t in range(-4, 5)]
# not D_infinity: D_infinity has trivial centre, this group has the central element (1, 1)
assert ((1, 1), 0) in cent7
done("x.grp.extensions.schur-centre-finite-index.07")

# --- x.grp.extensions.schur-centre-finite-index.08 ----------------------------------------------
sr = dmul(s, r)
assert sr == (-1, -1) and dmul(s, s) == E and dmul(sr, sr) == E and dmul(s, sr) == r
assert len({rpow(t) for t in range(-20, 21)}) == 41 and all(rpow(t)[1] == t for t in range(-20, 21))
powers, x = [], E
for t in range(30):
    powers.append(x)
    x = dmul(x, r)
assert len(set(powers)) == 30
done("x.grp.extensions.schur-centre-finite-index.08")

# --- x.grp.extensions.schur-centre-finite-index.11 ----------------------------------------------
Wk = window_h(2, 3)
for k in range(-12, 13):
    def kpow(g, k=k):
        return hpow(2, g, k) if k >= 0 else hpow(2, hinv(2)(g), -k)
    hom = all(kpow(mul2(g, h)) == mul2(kpow(g), kpow(h)) for g in Wk for h in Wk[::5])
    assert hom == (k % 4 in (0, 1)), k
    assert (k * (k - 1) // 2) % 2 == (0 if k % 4 in (0, 1) else 1)
assert mul2(hpow(2, (1, 0, 0), 2), hpow(2, (0, 1, 0), 2)) == (2, 2, 0)
assert mul2((1, 0, 0), (0, 1, 0)) == (1, 1, 1) and hpow(2, (1, 1, 1), 2) == (2, 2, 1)
assert comm2((0, 1, 0), (1, 0, 0)) == (0, 0, 1)
for m in (2, 3, 4, 5):            # the remark on H_m: k = m^2 always gives a homomorphism
    assert (m * m * (m * m - 1) // 2) % m == 0
done("x.grp.extensions.schur-centre-finite-index.11")

# --- x.grp.extensions.schur-centre-finite-index.13: instances -----------------------------------
for name, G in (("C2xS3", direct(cyclic(2), S3)), ("C3xS3", direct(cyclic(3), S3)),
                ("Dic3", metacyclic(3, 4, 2)), ("C3:C8", metacyclic(3, 8, 2))):
    Zs = set(G.centre())
    assert len(G.els) // len(Zs) == 6, name
    # G/Z is non-abelian of order 6, hence S_3: some commutator lies outside Z
    assert any(c not in Zs for c in G.commutators()), name
    D = G.derived()
    assert len(D) == 3, name
print("ok instances of x.grp.extensions.schur-centre-finite-index.13")

# --- x.grp.extensions.schur-centre-finite-index.16: instances -----------------------------------
for d, (ncom, nder) in {2: (2, 2), 3: (8, 8), 4: (36, 64)}.items():
    G, pr = alt_form_group(d) if d != 4 else (G4, pairs4)
    vs = list(product(range(2), repeat=d))
    zero = (0,) * len(pr)
    cs = {G.comm((v, zero), (v2, zero)) for v in vs for v2 in vs}
    assert len(cs) == ncom and len(G.generated(list(cs))) == nder == 2 ** (d * (d - 1) // 2)
    assert {g for g in G.els if all(G.mul(g, h) == G.mul(h, g) for h in [(v, zero) for v in vs])} \
        == {g for g in G.els if g[0] == (0,) * d}


def planes(d):
    vs = [v for v in product(range(2), repeat=d) if any(v)]
    P = set()
    for v in vs:
        for v2 in vs:
            if v != v2:
                P.add(frozenset([v, v2, tuple((a + b) % 2 for a, b in zip(v, v2))]))
    return len(P)


for d in range(2, 7):
    assert planes(d) == (2 ** d - 1) * (2 ** d - 2) // 6
assert [1 + planes(d) for d in (2, 3, 4, 5)] == [2, 8, 36, 156]
print("ok instances of x.grp.extensions.schur-centre-finite-index.16")
