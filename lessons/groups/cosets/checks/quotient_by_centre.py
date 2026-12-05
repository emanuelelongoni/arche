"""Checks of the concrete claims in 13-quotient-by-centre.md.

Run from anywhere: python3 checks/quotient_by_centre.py
Plain Python, self-contained. Permutations are tuples p with p[i] the image of i, on points
numbered from 0 here and from 1 in the lesson; they compose right to left, as in the
lesson: mul(p, q) applies q first. Quaternions are 4-tuples (a, b, c, d) = a + bi + cj + dk
with integer entries. A finite group is a list of its elements with its multiplication.
The commutator is [x, y] = x y x^{-1} y^{-1}, as in the lesson.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def done(unit):
    print("ok", unit)


# --- permutations ----------------------------------------------------------------
def mul(*ps):
    """The product p1 p2 ... pk, applying pk first."""
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = tuple(p[i] for i in out)
    return out


def P(text, n):
    """Parse a product of cycles written 1-based, e.g. '(1 2)(3 4)', multiplying right to left."""
    result = tuple(range(n))
    text = text.strip()
    if text in ("", "e"):
        return result
    for chunk in reversed(text.replace(")", ")|").split("|")):
        chunk = chunk.strip()
        if not chunk:
            continue
        pts = [int(x) - 1 for x in chunk.strip("()").split()]
        c = list(range(n))
        for i, x in enumerate(pts):
            c[x] = pts[(i + 1) % len(pts)]
        result = mul(tuple(c), result)
    return result


def closure(gens, op, e):
    elts, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = op(x, g)
                if y not in elts:
                    elts.add(y)
                    new.append(y)
        frontier = new
    return elts


# --- a finite group ------------------------------------------------------------------
class Grp:
    def __init__(self, elts, op, e, name=""):
        self.elts, self.op, self.e, self.name = list(elts), op, e, name
        self._inv = {}
        for x in self.elts:
            for y in self.elts:
                if op(x, y) == e:
                    self._inv[x] = y
                    break
        assert len(self._inv) == len(self.elts), name

    def __len__(self):
        return len(self.elts)

    def inv(self, x):
        return self._inv[x]

    def m(self, *xs):
        out = xs[0]
        for x in xs[1:]:
            out = self.op(out, x)
        return out

    def pw(self, x, k):
        if k < 0:
            x, k = self.inv(x), -k
        out = self.e
        for _ in range(k):
            out = self.op(out, x)
        return out

    def comm(self, x, y):
        return self.m(x, y, self.inv(x), self.inv(y))

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.op(y, x), k + 1
        return k

    def C(self, x):
        return {g for g in self.elts if self.op(g, x) == self.op(x, g)}

    def Z(self):
        return {z for z in self.elts if all(self.op(z, g) == self.op(g, z) for g in self.elts)}

    def abelian(self):
        return len(self.Z()) == len(self)

    def classes(self):
        out, seen = [], set()
        for x in self.elts:
            if x not in seen:
                c = {self.m(g, x, self.inv(g)) for g in self.elts}
                out.append(c)
                seen |= c
        return out

    def commuting_pairs(self):
        return sum(len(self.C(x)) for x in self.elts)

    def fraction(self):
        return Fraction(self.commuting_pairs(), len(self) ** 2)

    def gen(self, gens):
        return closure(list(gens), self.op, self.e)

    def normal(self, H):
        return all(self.m(g, h, self.inv(g)) in H for g in self.elts for h in H)

    def quotient(self, N):
        N = frozenset(N)
        assert self.normal(N)
        cos = {}
        for g in self.elts:
            cos.setdefault(frozenset(self.op(g, n) for n in N), g)
        reps = {c: g for c, g in cos.items()}

        def qop(a, b):
            return frozenset(self.op(self.op(reps[a], reps[b]), n) for n in N)
        return Grp(list(reps), qop, N, self.name + "/N")


def direct(G, H, name=""):
    elts = [(a, b) for a in G.elts for b in H.elts]
    return Grp(elts, lambda x, y: (G.op(x[0], y[0]), H.op(x[1], y[1])), (G.e, H.e), name)


def cyclic(n):
    return Grp(list(range(n)), lambda a, b: (a + b) % n, 0, f"C{n}")


def perm_group(gens, n, name):
    e = tuple(range(n))
    return Grp(sorted(closure(gens, mul, e)), mul, e, name)


def dihedral(n):
    r = tuple((i + 1) % n for i in range(n))
    s = tuple((-i) % n for i in range(n))
    return perm_group([r, s], n, f"D{n}"), r, s


def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


ONE, I_, J_, K_ = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
MINUS = (-1, 0, 0, 0)
Q8 = Grp(sorted(closure([I_, J_], qmul, ONE)), qmul, ONE, "Q8")
assert len(Q8) == 8


def heisenberg(p):
    """Upper unitriangular 3x3 matrices over F_p as triples (a, b, c) = [[1,a,b],[0,1,c],[0,0,1]]."""
    def op(x, y):
        a, b, c = x
        a2, b2, c2 = y
        return ((a + a2) % p, (b + b2 + a * c2) % p, (c + c2) % p)
    return Grp(list(product(range(p), repeat=3)), op, (0, 0, 0), f"U3({p})")


def matmul3(X, Y, p):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(3)) % p for j in range(3)) for i in range(3))


def as_matrix(t):
    a, b, c = t
    return ((1, a, b), (0, 1, c), (0, 0, 1))


def dic3():
    """C_3 x| C_4: pairs (i mod 3, j mod 4), (i, j)(i', j') = (i + (-1)^j i', j + j')."""
    def op(x, y):
        return ((x[0] + (-1) ** x[1] * y[0]) % 3, (x[1] + y[1]) % 4)
    return Grp([(i, j) for i in range(3) for j in range(4)], op, (0, 0), "Dic3")


def g64():
    """Pairs (u, w) of vectors in F_2^3, (u, w)(u', w') = (u + u', w + w' + beta(u, u')),
    beta(u, u') = (u1 u2', u1 u3', u2 u3'); a group of order 64 with G/Z elementary abelian of order 8."""
    def op(x, y):
        u, w = x
        u2, w2 = y
        beta = (u[0] * u2[1], u[0] * u2[2], u[1] * u2[2])
        return (tuple((a + b) % 2 for a, b in zip(u, u2)),
                tuple((a + b + c) % 2 for a, b, c in zip(w, w2, beta)))
    vecs = list(product(range(2), repeat=3))
    return Grp([(u, w) for u in vecs for w in vecs], op, ((0, 0, 0), (0, 0, 0)), "G64")


def assert_group(G):
    """Closure, associativity on all triples, and two-sided inverses, by brute force."""
    S = set(G.elts)
    for a in G.elts:
        assert G.op(a, G.e) == a == G.op(G.e, a)
        assert G.op(a, G.inv(a)) == G.e == G.op(G.inv(a), a)
        for b in G.elts:
            ab = G.op(a, b)
            assert ab in S
            for c in G.elts:
                assert G.op(ab, c) == G.op(a, G.op(b, c))


def element_orders(G):
    return sorted(G.order(x) for x in G.elts)


def is_v4(G):
    return len(G) == 4 and element_orders(G) == [1, 2, 2, 2]


def is_s3_like(G):
    """Non-abelian of order 6 (the only such group is S_3)."""
    return len(G) == 6 and not G.abelian()


def is_d4_like(G):
    """Non-abelian of order 8 with five elements of order 2 (D_4; Q_8 has one)."""
    return len(G) == 8 and not G.abelian() and element_orders(G).count(2) == 5


# --- the groups ------------------------------------------------------------------------
S3 = perm_group([P("(1 2)", 3), P("(1 2 3)", 3)], 3, "S3")
S4 = perm_group([P("(1 2)", 4), P("(1 2 3 4)", 4)], 4, "S4")
A4 = perm_group([P("(1 2 3)", 4), P("(1 2)(3 4)", 4)], 4, "A4")
r, s = P("(1 2 3 4)", 4), P("(2 4)", 4)
D4 = perm_group([r, s], 4, "D4")
e4 = tuple(range(4))
D5, _, _ = dihedral(5)
D6, r6, s6 = dihedral(6)
D8, r8, s8 = dihedral(8)
assert [len(G) for G in (S3, S4, A4, D4, D5, D6, D8)] == [6, 24, 12, 8, 10, 12, 16]
r2, r3 = mul(r, r), mul(r, r, r)
rs, r2s, r3s = mul(r, s), mul(r, r, s), mul(r, r, r, s)

# --- grp.cosets.pair-d4-and-q8-central-quotients -----------------------------------------
assert r2 == P("(1 3)(2 4)", 4) and r3 == P("(1 4 3 2)", 4)
assert rs == P("(1 2)(3 4)", 4) and r2s == P("(1 3)", 4) and r3s == P("(1 4)(2 3)", 4)
Z = {e4, r2}
assert D4.Z() == Z
cosets = [frozenset({e4, r2}), frozenset({r, r3}), frozenset({s, r2s}), frozenset({rs, r3s})]
assert {frozenset(D4.op(g, z) for z in Z) for g in D4.elts} == set(cosets)
for g in (r, s, rs):
    assert D4.pw(g, 2) in Z                          # every coset squares into Z
assert is_v4(D4.quotient(Z))
assert D4.gen([r] + list(Z)) == {e4, r, r2, r3} == D4.C(r)
assert D4.gen([s] + list(Z)) == {e4, r2, s, r2s} == D4.C(s)
assert D4.gen([rs] + list(Z)) == {e4, r2, rs, r3s} == D4.C(rs)
assert D4.gen([r3] + list(Z)) == D4.gen([r] + list(Z))
assert D4.gen([r2s] + list(Z)) == D4.gen([s] + list(Z))
assert D4.gen([r3s] + list(Z)) == D4.gen([rs] + list(Z))
ZQ = {ONE, MINUS}
assert Q8.Z() == ZQ
for u in (I_, J_, K_):
    assert Q8.pw(u, 2) == MINUS
    assert Q8.gen([u, MINUS]) == Q8.C(u) and len(Q8.C(u)) == 4
assert qmul(I_, J_) == K_ and qmul(J_, I_) == (0, 0, 0, -1)
assert is_v4(Q8.quotient(ZQ))
assert S3.Z() == {tuple(range(3))}
done("grp.cosets.pair-d4-and-q8-central-quotients")

# --- grp.cosets.commutator-powers (instances of the identities) -----------------------------
U3 = heisenberg(3)
for G in (D4, Q8, S3, U3, A4):
    for x in G.elts:
        for y in G.elts:
            c = G.comm(x, y)
            assert (c == G.e) == (G.op(x, y) == G.op(y, x))
            assert G.inv(c) == G.comm(y, x)
            assert G.m(x, y, G.inv(x)) == G.op(c, y)
            for k in range(-6, 7):
                if G.op(c, y) == G.op(y, c):
                    assert G.comm(x, G.pw(y, k)) == G.pw(c, k)
                if G.op(c, x) == G.op(x, c):
                    assert G.comm(G.pw(x, k), y) == G.pw(c, k)
# the S_3 instance in the text: x = (1 2), y = (1 2 3), [x, y] = (1 2 3) = y
x, y = P("(1 2)", 3), P("(1 2 3)", 3)
c = S3.comm(x, y)
assert c == P("(1 2 3)", 3)
assert S3.comm(x, S3.pw(y, 2)) == P("(1 3 2)", 3) == S3.pw(c, 2)   # c commutes with y here
assert S3.comm(S3.pw(x, 2), y) == S3.e != S3.pw(c, 2)               # c does not commute with x
done("grp.cosets.commutator-powers (instances only)")

# --- grp.cosets.periodic-outside-centre: the identity behind the proof, in finite groups --------
for G in (D4, Q8, U3, direct(D4, cyclic(3))):
    Zg = G.Z()
    for z in Zg:
        for y in G.elts:
            if y in Zg:
                continue
            assert G.op(z, y) not in Zg
            a, b = G.op(z, y), G.inv(y)
            assert G.op(a, b) == G.op(b, a) == z
            m_, n_ = G.order(a), G.order(b)
            assert G.pw(z, m_ * n_ // gcd(m_, n_)) == G.e
done("grp.cosets.periodic-outside-centre (instances only)")

# --- grp.cosets.false-periodic-outside-a-proper-subgroup: the infinite dihedral group -----------
# elements (eps, b) are the maps t -> eps t + b of Z; composition (f g)(t) = f(g(t))
def dmul(f, g):
    return (f[0] * g[0], f[0] * g[1] + f[1])


ID = (1, 0)
reflections = [(-1, b) for b in range(-20, 21)]
for f in reflections:
    assert dmul(f, f) == ID                                  # each reflection has order 2
t = dmul((-1, 1), (-1, 0))
assert t == (1, 1)                                           # a product of two reflections
p_ = ID
for k in range(1, 1001):
    p_ = dmul(p_, t)
    assert p_ == (1, k) != ID                                # the translation has infinite order
assert dmul((-1, 1), (-1, 0)) != dmul((-1, 0), (-1, 1))      # the two factors do not commute
# translations form a subgroup missing every reflection; the centre is trivial
for eps in (1, -1):
    for b in range(-20, 21):
        f = (eps, b)
        if dmul(f, (-1, 0)) == dmul((-1, 0), f) and dmul(f, (1, 1)) == dmul((1, 1), f):
            assert f == ID
done("grp.cosets.false-periodic-outside-a-proper-subgroup (on a finite window)")

# --- grp.cosets.eg-commuting-fractions ----------------------------------------------------------
assert len(S3.classes()) == 3 and S3.commuting_pairs() == 18 and S3.fraction() == Fraction(1, 2)
assert sorted(len(S3.C(x)) for x in S3.elts) == [2, 2, 2, 3, 3, 6]
for G in (D4, Q8):
    assert len(G.classes()) == 5 and G.commuting_pairs() == 40 and G.fraction() == Fraction(5, 8)
    assert sorted(len(G.C(x)) for x in G.elts) == [4, 4, 4, 4, 4, 4, 8, 8]
done("grp.cosets.eg-commuting-fractions")

# --- grp.cosets.commuting-probability: instances of the bound and of the equality case -----------
small = [S3, S4, A4, D4, D5, D6, D8, Q8, U3, heisenberg(2), dic3(), direct(D4, cyclic(2)),
         direct(D4, cyclic(3)), direct(Q8, cyclic(3)), direct(S3, cyclic(2))]
for G in small:
    assert not G.abelian()
    assert G.commuting_pairs() == len(G.classes()) * len(G)
    assert G.fraction() <= Fraction(5, 8)
    assert (G.fraction() == Fraction(5, 8)) == (len(G) == 4 * len(G.Z()))
    assert len(G) * (len(G) + len(G.Z())) >= 2 * G.commuting_pairs()
done("grp.cosets.commuting-probability (instances only)")

# --- grp.cosets.eg-orders-6-10-15 ------------------------------------------------------------------
assert len(S3.Z()) == 1 and len(D5.Z()) == 1
# every group of order 15 is cyclic: 15 = 3 * 5 with 3 not dividing 5 - 1 (used, not checked)
done("grp.cosets.eg-orders-6-10-15 (the computed centres)")

# --- grp.cosets.eg-unitriangular ---------------------------------------------------------------------
for p in (2, 3, 5):
    U = heisenberg(p)
    for x in U.elts:
        for y in U.elts:
            assert as_matrix(U.op(x, y)) == matmul3(as_matrix(x), as_matrix(y), p)
    assert U.Z() == {(0, b, 0) for b in range(p)}
    Q = U.quotient(U.Z())
    assert len(Q) == p * p
    assert max(Q.order(q) for q in Q.elts) == p              # not cyclic
    assert len(U.classes()) == p * p + p - 1
assert is_d4_like(heisenberg(2))
done("grp.cosets.eg-unitriangular (instances p = 2, 3, 5)")

# --- grp.cosets.false-abelian-central-quotient ----------------------------------------------------------
for G in (dic3(), g64()):
    assert_group(G)
smallgroups = [cyclic(n) for n in range(1, 8)] + [direct(cyclic(2), cyclic(2)), S3]
assert sorted(len(G) for G in smallgroups) == [1, 2, 3, 4, 4, 5, 6, 6, 7]
for G in smallgroups:
    Zg = G.Z()
    Q = G.quotient(Zg)
    assert not (Q.abelian() and not G.abelian())
for G in (D4, Q8):
    assert G.quotient(G.Z()).abelian() and not G.abelian()
assert D4.comm(r, s) == r2 and Q8.comm(I_, J_) == MINUS
done("grp.cosets.false-abelian-central-quotient")

# --- grp.cosets.false-cyclic-over-abelian-normal ---------------------------------------------------
A3 = S3.gen([P("(1 2 3)", 3)])
assert len(A3) == 3 and S3.normal(A3)
assert len(S3.quotient(A3)) == 2 and not S3.abelian()
assert not all(S3.op(a, g) == S3.op(g, a) for a in A3 for g in S3.elts)
assert mul(P("(1 2)", 3), P("(1 2 3)", 3)) == P("(2 3)", 3)
assert mul(P("(1 2 3)", 3), P("(1 2)", 3)) == P("(1 3)", 3)
assert all(G.abelian() for G in smallgroups if len(G) < 6)   # no smaller witness
done("grp.cosets.false-cyclic-over-abelian-normal")

# --- grp.cosets.false-central-quotient-has-trivial-centre --------------------------------------------
Q = D4.quotient(D4.Z())
assert Q.abelian() and len(Q.Z()) == 4
for G in smallgroups:
    Q = G.quotient(G.Z())
    assert len(Q.Z()) == 1                                   # no witness of order below 8
done("grp.cosets.false-central-quotient-has-trivial-centre")

# --- x.grp.cosets.quotient-by-centre.01 ------------------------------------------------------------------
assert len(A4.Z()) == 1 and len(A4.classes()) == 4 and A4.commuting_pairs() == 48 and A4.fraction() == Fraction(1, 3)
assert sorted(len(c) for c in A4.classes()) == [1, 3, 4, 4]
assert len(D5.classes()) == 4 and D5.commuting_pairs() == 40 and D5.fraction() == Fraction(2, 5)
assert len(S4.classes()) == 5 and S4.commuting_pairs() == 120 and S4.fraction() == Fraction(5, 24)
assert sorted(len(c) for c in S4.classes()) == [1, 3, 6, 6, 8]
done("x.grp.cosets.quotient-by-centre.01")

# --- x.grp.cosets.quotient-by-centre.02 ------------------------------------------------------------------
assert is_v4(D4.quotient(D4.Z()))
assert len(S3.Z()) == 1                                      # S_3 / Z(S_3) is S_3
C4 = cyclic(4)
assert C4.Z() == set(C4.elts) and {0, 2} != C4.Z()
done("x.grp.cosets.quotient-by-centre.02")

# --- x.grp.cosets.quotient-by-centre.03 ------------------------------------------------------------------
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def allowed(n):
    return [d for d in range(1, n + 1) if n % d == 0 and n // d != 1 and not is_prime(n // d)]


assert allowed(21) == [1]
assert allowed(12) == [1, 2, 3]
assert allowed(16) == [1, 2, 4]
assert allowed(30) == [1, 2, 3, 5]
assert len(A4.Z()) == 1 and len(D6.Z()) == 2
done("x.grp.cosets.quotient-by-centre.03")

# --- x.grp.cosets.quotient-by-centre.06 ------------------------------------------------------------------
assert D4.op(r, s) != D4.op(s, r)
Zd = D4.Z()
assert frozenset(D4.op(D4.op(r, s), z) for z in Zd) == frozenset(D4.op(D4.op(s, r), z) for z in Zd)
assert D4.m(D4.inv(r), D4.inv(s), r, s) == r2
done("x.grp.cosets.quotient-by-centre.06")

# --- x.grp.cosets.quotient-by-centre.07 ------------------------------------------------------------------
assert D4.commuting_pairs() == 40 > 64 // 2
assert S3.commuting_pairs() == 18 == 36 // 2
done("x.grp.cosets.quotient-by-centre.07")

# --- x.grp.cosets.quotient-by-centre.15: instances (p = 2, 3) ----------------------------------------------
for G, p in ((D4, 2), (Q8, 2), (U3, 3)):
    Zg = G.Z()
    assert len(Zg) == p
    assert all(G.pw(g, p) in Zg for g in G.elts)
    subs = {frozenset(G.gen([x] + list(Zg))) for x in G.elts if x not in Zg}
    assert len(subs) == p + 1
    for A in subs:
        assert len(A) == p * p and all(G.op(a, b) == G.op(b, a) for a in A for b in A)
        for x in A - Zg:
            assert G.C(x) == set(A)
    assert set().union(*subs) == set(G.elts)
done("x.grp.cosets.quotient-by-centre.15 (instances only)")

# --- x.grp.cosets.quotient-by-centre.12 ------------------------------------------------------------------
# minimality uses the general argument; the script confirms D_4 and Q_8 and the groups of order < 8 above
assert len(D4) == 8 and not D4.abelian() and D4.quotient(D4.Z()).abelian()
done("x.grp.cosets.quotient-by-centre.12 (part a)")

# --- x.grp.cosets.quotient-by-centre.10 ------------------------------------------------------------------
assert len(S3.Z()) == 1
assert sorted(len(S3.C(x)) for x in S3.elts if x != S3.e) == [2, 2, 2, 3, 3]
assert sorted(len(c) for c in S3.classes()) == [1, 2, 3]
done("x.grp.cosets.quotient-by-centre.10")

# --- x.grp.cosets.quotient-by-centre.14: instances ----------------------------------------------------------
for G in (S3, D4, Q8, D6, A4):
    assert any(G.order(x) > 2 for x in G.elts if x not in G.Z())
done("x.grp.cosets.quotient-by-centre.14 (instances only)")

# --- x.grp.cosets.quotient-by-centre.11 ------------------------------------------------------------------
assert len(D4) == 4 * len(D4.Z())
for G in smallgroups + [D4, Q8, D6, A4, dic3()]:
    assert len(G) != 2 * len(G.Z())
done("x.grp.cosets.quotient-by-centre.11")

# --- x.grp.cosets.quotient-by-centre.16: instances -------------------------------------------------------
for G in (D4, Q8, direct(D4, cyclic(2)), direct(D4, cyclic(3)), direct(Q8, cyclic(3))):
    Zg = G.Z()
    assert is_v4(G.quotient(Zg))
    assert all(G.pw(g, 2) in Zg for g in G.elts)
    assert all(len(c) in (1, 2) for c in G.classes())
    assert all(G.pw(G.comm(a, b), 2) == G.e for a in G.elts for b in G.elts)
    assert any(G.order(z) == 2 for z in Zg)
    subs = {frozenset(G.gen([x] + list(Zg))) for x in G.elts if x not in Zg}
    assert len(subs) == 3 and all(len(A) == 2 * len(Zg) for A in subs)
for G in (A4, D6, dic3(), cyclic(12), direct(cyclic(6), cyclic(2))):   # the groups of order 12
    assert len(G.Z()) != 3
done("x.grp.cosets.quotient-by-centre.16 (instances only)")

# --- x.grp.cosets.quotient-by-centre.17 ------------------------------------------------------------------
e3 = tuple(range(3))
C2 = cyclic(2)
G = direct(C2, S3)
N1 = {(a, e3) for a in C2.elts}
N2 = {(0, g) for g in S3.elts}
assert G.Z() == N1
Q1 = G.quotient(N1)
assert is_s3_like(Q1) and len(Q1.Z()) == 1 and len(N1) == 2   # G/N1 centreless, Z(N1) = N1
assert len(G.quotient(N2)) == 2                              # N2 centreless, G/N2 of order 2
G2 = direct(S3, S3)
N = {(g, e3) for g in S3.elts}
assert len(G2.Z()) == 1 and is_s3_like(G2.quotient(N)) and len(G2.quotient(N).Z()) == 1
assert len(S3.Z()) == 1 and len(A3) == 3 and len(S3.quotient(A3)) == 2
done("x.grp.cosets.quotient-by-centre.17")

# --- x.grp.cosets.quotient-by-centre.19: instances of the bound (p^2 + p - 1)/p^3 ----------------------
def smallest_prime(n):
    return next(d for d in range(2, n + 1) if n % d == 0)


for G in small + [heisenberg(5), D5, D6]:
    p = smallest_prime(len(G))
    assert G.fraction() <= Fraction(p * p + p - 1, p ** 3)
assert heisenberg(3).fraction() == Fraction(11, 27) and heisenberg(5).fraction() == Fraction(29, 125)
F21 = Grp([(a, b) for a in range(7) for b in range(3)],
          lambda x, y: ((x[0] + pow(2, x[1], 7) * y[0]) % 7, (x[1] + y[1]) % 3), (0, 0), "C7:C3")
assert_group(F21)
assert not F21.abelian() and len(F21.Z()) == 1
assert F21.fraction() <= Fraction(11, 27) and len(F21.classes()) == 5
assert F21.fraction() == Fraction(5, 21)
done("x.grp.cosets.quotient-by-centre.19 (instances only)")

# --- x.grp.cosets.quotient-by-centre.18 ------------------------------------------------------------------
for m in (1, 2, 3):
    G = direct(D4, cyclic(m))
    assert len(G) == 8 * m and G.fraction() == Fraction(5, 8)
for G in (A4, D6, dic3(), cyclic(12), direct(cyclic(6), cyclic(2))):
    assert G.fraction() != Fraction(5, 8)
done("x.grp.cosets.quotient-by-centre.18 (the witnesses; instances of the exclusions)")

# --- x.grp.cosets.quotient-by-centre.20: instances in Hamiltonian groups Q_8 x C_n, 4 not dividing n ------
def cyclic_all_normal(G):
    return all(G.normal(G.gen([x])) for x in G.elts)


for n in (1, 2, 3, 5, 6):
    G = direct(Q8, cyclic(n))
    assert cyclic_all_normal(G) and not G.abelian()
    for x in G.elts:
        X = G.gen([x])
        for y in G.elts:
            Y = G.gen([y])
            c = G.comm(x, y)
            assert c in X and c in Y
            assert G.op(c, x) == G.op(x, c) and G.op(c, y) == G.op(y, c)
            if c != G.e:
                ms = [k for k in range(1, G.order(y) + 1) if G.pw(y, k) == c]
                assert ms and all(G.pw(c, k) == G.e for k in ms)
                ns = [k for k in range(1, G.order(x) + 1) if G.pw(x, k) == c]
                assert ns and all(G.pw(c, k) == G.e for k in ns)
                for k in range(-4, 5):
                    assert G.m(x, G.pw(y, k), G.inv(x)) == G.op(G.pw(c, k), G.pw(y, k))
assert not cyclic_all_normal(direct(Q8, cyclic(4)))
assert Q8.comm(I_, J_) == MINUS == Q8.pw(I_, 2) == Q8.pw(J_, 2) and Q8.pw(MINUS, 2) == ONE
assert cyclic_all_normal(Q8) and qmul(qmul(J_, I_), qmul(MINUS, J_)) == qmul(MINUS, I_)  # j i j^{-1} = -i
done("x.grp.cosets.quotient-by-centre.20")

# --- x.grp.cosets.quotient-by-centre.21 ------------------------------------------------------------------
assert is_v4(D4.quotient(D4.Z()))
assert is_s3_like(S3.quotient(S3.Z()))
assert D8.Z() == {tuple(range(8)), mul(*([r8] * 4))}
Q = D8.quotient(D8.Z())
assert is_d4_like(Q)
Z8 = D8.Z()
r8Z = frozenset(D8.op(r8, z) for z in Z8)
assert Q.order(r8Z) == 4
assert all(Q.order(frozenset(D8.op(mul(*([r8] * k), s8), z) for z in Z8)) == 2 for k in range(8))
assert D8.comm(r8, s8) == mul(r8, r8) and mul(r8, r8) not in Z8
G = g64()
assert len(G) == 64
for (u, w) in G.elts:                                       # the inverse formula (u, w + beta(u, u))
    beta = (u[0] * u[1], u[0] * u[2], u[1] * u[2])
    assert G.inv((u, w)) == (u, tuple((a + b) % 2 for a, b in zip(w, beta)))
ZG = G.Z()
assert ZG == {((0, 0, 0), w) for w in product(range(2), repeat=3)}
Q = G.quotient(ZG)
assert len(Q) == 8 and Q.abelian() and all(Q.order(q) <= 2 for q in Q.elts)
for G in (direct(cyclic(4), cyclic(2)), cyclic(8), direct(direct(C2, C2), C2), D4, Q8):
    assert len(G) == 8                                       # the five groups of order 8 listed
done("x.grp.cosets.quotient-by-centre.21")

# --- x.grp.cosets.quotient-by-centre.13 ------------------------------------------------------------------
for n in range(3, 31):
    Dn = dihedral(n)[0]
    k = len(Dn.classes())
    assert k == ((n + 3) // 2 if n % 2 else (n + 6) // 2)
    assert (Dn.fraction() == Fraction(5, 8)) == (n == 4)
    assert len(Dn.Z()) == (1 if n % 2 else 2)
done("x.grp.cosets.quotient-by-centre.13 (instances 3 <= n <= 30)")

# --- x.grp.cosets.quotient-by-centre.04 ------------------------------------------------------------------
Z6 = D6.Z()
assert Z6 == {tuple(range(6)), mul(r6, r6, r6)}
Q = D6.quotient(Z6)
assert is_s3_like(Q) and len(Q.Z()) == 1
assert sorted(len(c) for c in Q.classes()) == [1, 2, 3]
assert all(len({D6.op(g, z) for z in Z6}) == 2 for g in D6.elts)
r6_5s = mul(*([r6] * 5), s6)
assert mul(s6, r6) == r6_5s                                  # s r = r^{-1} s = r^5 s
assert r6_5s not in {mul(r6, s6), mul(*([r6] * 4), s6)}      # r^5 s is not in rsZ = {rs, r^4 s}
r6Z = frozenset(D6.op(r6, z) for z in Z6)
s6Z = frozenset(D6.op(s6, z) for z in Z6)
assert Q.order(r6Z) == 3 and Q.order(s6Z) == 2 and Q.op(r6Z, s6Z) != Q.op(s6Z, r6Z)
done("x.grp.cosets.quotient-by-centre.04")
