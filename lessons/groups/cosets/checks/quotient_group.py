"""Checks of the concrete claims in 11-quotient-group.md.

Run from anywhere: python3 checks/quotient_group.py
Plain Python (sympy only to confirm that sqrt(2) is irrational). A finite group is an object with
elements, a multiplication and an identity. Permutations are tuples p with p[i] the image of i, on
points numbered from 0 here and from 1 in the lesson; they compose right to left, as in the lesson:
pmul(p, q) applies q first. Every product of permutations written in the lesson is recomputed here.
Lines starting "ok" name a unit whose concrete claims are asserted; lines starting "instances" name
a unit of which only instances are checked (these do not earn the mark `script`).
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def done(unit):
    print("ok", unit)


def instances(unit, what):
    print("instances", unit, "--", what)


# --- generic finite groups ---------------------------------------------------------
def closure(gens, mul, e):
    S, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return frozenset(S)


class Grp:
    def __init__(self, name, gens, mul, e):
        self.name, self.mul, self.e, self.gens = name, mul, e, list(gens)
        self.el = closure(self.gens, mul, e)
        self._inv = {}
        for x in self.el:
            for y in self.el:
                if mul(x, y) == e:
                    self._inv[x] = y
                    break
        self._subs = None

    def inv(self, x):
        return self._inv[x]

    def gen(self, gens):
        return closure(list(gens), self.mul, self.e)

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(x, y), k + 1
        return k

    def power(self, x, k):
        y = self.e
        for _ in range(k):
            y = self.mul(x, y)
        return y

    def left(self, g, H):
        return frozenset(self.mul(g, h) for h in H)

    def right(self, H, g):
        return frozenset(self.mul(h, g) for h in H)

    def left_cosets(self, H):
        return {self.left(g, H) for g in self.el}

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def is_normal(self, H):
        return all(self.conj(g, h) in H for g in self.el for h in H)

    def abelian(self):
        return all(self.mul(a, b) == self.mul(b, a) for a in self.el for b in self.el)

    def subgroups(self):
        if self._subs is None:
            subs = {self.gen([g]) for g in self.el}
            changed = True
            while changed:
                changed = False
                cur = list(subs)
                for A, B in combinations(cur, 2):
                    C = self.gen(A | B)
                    if C not in subs:
                        subs.add(C)
                        changed = True
            self._subs = subs
        return self._subs

    def normal_subgroups(self):
        return [H for H in self.subgroups() if self.is_normal(H)]

    def profile(self):
        return (len(self.el), tuple(sorted(self.order(x) for x in self.el)), self.abelian())


def sub_grp(G, H, name="H"):
    """The subgroup H of G as a group in its own right, with a short generating set (elements of
    largest order first, each kept only if it enlarges the subgroup generated so far)."""
    gens, cur = [], frozenset({G.e})
    for x in sorted(H, key=lambda y: (-G.order(y), repr(y))):
        if x not in cur:
            gens.append(x)
            cur = G.gen(gens)
        if cur == H:
            break
    return Grp(name, gens or [G.e], G.mul, G.e)


def set_product(G, X, Y):
    return frozenset(G.mul(x, y) for x in X for y in Y)


def quotient(G, N, name=None):
    """G/N, its elements the left cosets of N (frozensets). The product of two cosets is computed
    from every pair of representatives, and the function asserts that all of them give one coset."""
    assert G.is_normal(N)
    cosets = G.left_cosets(N)
    where = {}
    for C in cosets:
        for x in C:
            where[x] = C

    def mul(X, Y):
        outs = {where[G.mul(x, y)] for x in X for y in Y}
        assert len(outs) == 1
        return outs.pop()

    gens = [where[g] for g in G.gens]
    Q = Grp(name or f"{G.name}/N", gens, mul, frozenset(N))
    assert Q.el == frozenset(cosets)
    return Q


def iso(A, B):
    """Decide whether A and B are isomorphic, by trying every assignment of images to the
    generators of A, extending along words, and testing the result on all pairs."""
    if A.profile() != B.profile():
        return False
    cands = [[y for y in B.el if B.order(y) == A.order(g)] for g in A.gens]
    for imgs in product(*cands):
        phi, frontier, ok = {A.e: B.e}, [A.e], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, im in zip(A.gens, imgs):
                    y, v = A.mul(g, x), B.mul(im, phi[x])
                    if y in phi:
                        if phi[y] != v:
                            ok = False
                            break
                    else:
                        phi[y] = v
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok and len(set(phi.values())) == len(A.el) and all(
                phi[A.mul(a, b)] == B.mul(phi[a], phi[b]) for a in A.el for b in A.el):
            return True
    return False


# --- permutations --------------------------------------------------------------------
def pmul(p, q):
    return tuple(p[i] for i in q)


def P(cycles, n):
    img = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            img[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(img)


def perm_group(name, gens, n):
    return Grp(name, gens, pmul, tuple(range(n)))


def sym(n):
    return perm_group(f"S{n}", [P([[1, 2]], n), P([list(range(1, n + 1))], n)], n)


def alt(n):
    return perm_group(f"A{n}", [P([[1, 2, i]], n) for i in range(3, n + 1)], n)


# --- abstract small groups ---------------------------------------------------------
def cyclic(n):
    return Grp(f"C{n}", [1 % n], lambda a, b: (a + b) % n, 0)


def dprod(*gs):
    name = "x".join(g.name for g in gs)
    e = tuple(g.e for g in gs)
    gens = []
    for i, g in enumerate(gs):
        for x in g.gens:
            t = list(e)
            t[i] = x
            gens.append(tuple(t))
    return Grp(name, gens, lambda a, b: tuple(g.mul(x, y) for g, x, y in zip(gs, a, b)), e)


def dihedral(n):
    """D_n of order 2n: (k, f) stands for r^k s^f, with s r s^{-1} = r^{-1}."""
    def mul(a, b):
        return ((a[0] + (-1) ** a[1] * b[0]) % n, a[1] ^ b[1])
    return Grp(f"D{n}", [(1 % n, 0), (0, 1)], mul, (0, 0))


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


ONE, I_, J_, K_ = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)


def neg(q):
    return tuple(-x for x in q)


Q8 = Grp("Q8", [I_, J_], qmul, ONE)
C1, C2, C3, C4, C6 = cyclic(1), cyclic(2), cyclic(3), cyclic(4), cyclic(6)
V4 = dprod(cyclic(2), cyclic(2))
S3 = sym(3)

# The groups of order less than 8, one of each isomorphism type (grp.classification.order-up-to-7):
# C1, ..., C7, V4 and S3. Their profiles are pairwise different, so they are pairwise non-isomorphic.
SMALL7 = [cyclic(n) for n in range(1, 8)] + [V4, S3]
assert len({G.profile() for G in SMALL7}) == len(SMALL7) == 9


def iso_type(G):
    """Name of the group among a fixed list, found by the isomorphism test."""
    for name, T in TYPES:
        if len(T.el) == len(G.el) and iso(G, T):
            return name
    raise AssertionError("no type for " + G.name)


D4 = dihedral(4)
S4 = sym(4)
A4 = alt(4)
TYPES = [("C1", C1), ("C2", C2), ("C3", C3), ("C4", C4), ("V4", V4), ("C6", C6), ("S3", S3),
         ("C8", cyclic(8)), ("C4xC2", dprod(C4, C2)), ("C2^3", dprod(C2, C2, C2)), ("D4", D4),
         ("Q8", Q8), ("C12", cyclic(12)), ("C6xC2", dprod(C6, C2)), ("A4", A4), ("D6", dihedral(6)),
         ("S4", S4)]
assert len({T.profile() for _, T in TYPES}) == len(TYPES)


# --- grp.cosets.pair-residues-quaternions-and-s3 -------------------------------------
def cls6(a):
    return a % 6


for x, y in [(2, 5), (8, -1), (14, 11)]:
    assert cls6(x) == 2 and cls6(y) == 5 and cls6(x + y) == 1
Zpm = frozenset({ONE, neg(ONE)})
cos_i, cos_j, cos_k = frozenset({I_, neg(I_)}), frozenset({J_, neg(J_)}), frozenset({K_, neg(K_)})
assert Q8.left_cosets(Zpm) == {Zpm, cos_i, cos_j, cos_k}
assert {qmul(x, y) for x in cos_i for y in cos_j} == set(cos_k)
assert set_product(Q8, cos_i, cos_j) == cos_k
QZ = quotient(Q8, Zpm)
assert len(QZ.el) == 4 and all(QZ.mul(X, X) == QZ.e for X in QZ.el) and iso(QZ, V4)
e3, t12, t13, t23 = P([], 3), P([[1, 2]], 3), P([[1, 3]], 3), P([[2, 3]], 3)
c123, c132 = P([[1, 2, 3]], 3), P([[1, 3, 2]], 3)
H = frozenset({e3, t12})
assert pmul(t13, t12) == c123 and pmul(t23, t12) == c132
assert S3.left(t13, H) == {t13, c123} and S3.left(t23, H) == {t23, c132}
assert S3.left(c123, H) == S3.left(t13, H)
assert pmul(t13, t13) == e3 and pmul(c123, c123) == c132
assert S3.left(e3, H) == H and c132 in S3.left(t23, H) and S3.left(t23, H) != H
assert pmul(t12, t13) == c132 and S3.right(H, t13) == {t13, c132} != S3.left(t13, H)
done("grp.cosets.pair-residues-quaternions-and-s3")


# --- grp.cosets.coset-multiplication-well-defined (instances) ---------------------------
def rule_well_defined(G, H):
    cos = G.left_cosets(H)
    where = {x: C for C in cos for x in C}
    for X in cos:
        for Y in cos:
            if len({where[G.mul(x, y)] for x in X for y in Y}) != 1:
                return False
    return True


TESTED = SMALL7 + [D4, Q8, dprod(C4, C2), A4, dihedral(6), S4]
for G in TESTED:
    for Hs in G.subgroups():
        assert rule_well_defined(G, Hs) == G.is_normal(Hs), G.name
instances("grp.cosets.coset-multiplication-well-defined", "well defined iff normal, every subgroup of 15 groups")


# --- grp.cosets.compatible-partition-is-normal-cosets (instances) -----------------------
def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def compatible(G, blocks):
    where = {x: i for i, B in enumerate(blocks) for x in B}
    return all(where[G.mul(a, b)] == where[G.mul(a2, b2)]
               for B1 in blocks for B2 in blocks
               for a in B1 for a2 in B1 for b in B2 for b2 in B2)


for G in [C4, V4, S3, cyclic(5), C6]:
    found = set()
    for blocks in set_partitions(sorted(G.el, key=repr)):
        if compatible(G, blocks):
            fb = frozenset(frozenset(B) for B in blocks)
            N = next(B for B in fb if G.e in B)
            assert G.is_normal(N) and fb == frozenset(G.left_cosets(N))
            found.add(N)
    assert found == set(G.normal_subgroups()), G.name
instances("grp.cosets.compatible-partition-is-normal-cosets",
          "all set partitions of C4, V4, S3, C5, C6: compatible ones are exactly normal-coset partitions")

# --- grp.cosets.eg-partition-of-multiplicative-integers ---------------------------------


def block(z):
    return -1 if z <= -2 else (0 if z in (-1, 0, 1) else 1)


assert block(0) == block(1) == 0 and block(2) == 1
assert block(0 * 2) == 0 and block(1 * 2) == 1
done("grp.cosets.eg-partition-of-multiplicative-integers")

# --- grp.cosets.false-compatible-partition-in-a-monoid (instances) ----------------------


def part_n(a):
    return 0 if a == 0 else 1


R = range(0, 60)
assert all(part_n(a + b) == part_n(a2 + b2) for a in R for a2 in R for b in R for b2 in R
           if part_n(a) == part_n(a2) and part_n(b) == part_n(b2))
instances("grp.cosets.false-compatible-partition-in-a-monoid", "compatibility of {0}, {1, 2, ...} on 0..59")

# --- grp.cosets.eg-squaring-on-residues --------------------------------------------------
assert (5 - 3) % 2 == 0 and 3 ** 2 == 9 and 5 ** 2 == 25 and 9 != 25
assert all((a * a) % 2 == ((a + 2 * k) ** 2) % 2 for a in range(-20, 20) for k in range(-20, 20))
assert all(((a + 2 * k) ** 2 - a * a) % 4 == 0 for a in range(-40, 40) for k in range(-20, 20))
assert (3 - 1) % 2 == 0 and (1 - 3) % 4 != 0
assert all((a * a - a) % 2 == 0 for a in range(-50, 50))
assert all((x * x) % 2 == x % 2 for x in range(-50, 50))
done("grp.cosets.eg-squaring-on-residues")

# --- grp.cosets.eg-residues-and-circle -----------------------------------------------------
for n in range(1, 40):
    x = Fraction(1, n)
    k = next(k for k in range(1, 100) if (k * x).denominator == 1)
    assert k == n
for a, b in [(3, 8), (5, 12), (7, 9)]:
    x = Fraction(a, b)
    assert next(k for k in range(1, 100) if (k * x).denominator == 1) == b
done("grp.cosets.eg-residues-and-circle")

# --- grp.cosets.eg-quotients-by-centre-d4-q8 -----------------------------------------------
r, s = (1, 0), (0, 1)
ZD4 = frozenset({(0, 0), (2, 0)})
assert ZD4 == frozenset(x for x in D4.el if all(D4.mul(x, y) == D4.mul(y, x) for y in D4.el))
assert Zpm == frozenset(x for x in Q8.el if all(qmul(x, y) == qmul(y, x) for y in Q8.el))
QD = quotient(D4, ZD4)
assert iso(QD, V4) and iso(QZ, V4)
assert qmul(I_, I_) == qmul(J_, J_) == qmul(K_, K_) == neg(ONE)
assert D4.left((1, 0), ZD4) == {(1, 0), (3, 0)} and D4.left((0, 1), ZD4) == {(0, 1), (2, 1)}
assert D4.left((1, 1), ZD4) == {(1, 1), (3, 1)}
# r^2 commutes with r and with s: s r^2 s^{-1} = r^{-2} = r^2
assert D4.mul(r, (2, 0)) == D4.mul((2, 0), r) and D4.mul(D4.mul(s, (2, 0)), D4.inv(s)) == (2, 0)
assert D4.gen([r, s]) == D4.el
assert sum(1 for x in Q8.el if Q8.order(x) == 2) == 1 and sum(1 for x in D4.el if D4.order(x) == 2) == 5
done("grp.cosets.eg-quotients-by-centre-d4-q8")

# --- grp.cosets.eg-a4-s4-mod-v4 -----------------------------------------------------------
e4 = P([], 4)
V = frozenset({e4, P([[1, 2], [3, 4]], 4), P([[1, 3], [2, 4]], 4), P([[1, 4], [2, 3]], 4)})
assert S4.is_normal(V) and V <= A4.el
QA = quotient(A4, V)
assert len(QA.el) == 3 and iso(QA, C3)
QS = quotient(S4, V)
assert len(QS.el) == 6 and not QS.abelian() and iso(QS, S3)
x12, x123 = P([[1, 2]], 4), P([[1, 2, 3]], 4)
assert pmul(x12, x123) not in S4.left(pmul(x123, x12), V)
assert pmul(x12, x123) == P([[2, 3]], 4) and pmul(x123, x12) == P([[1, 3]], 4)
assert pmul(P([[1, 3]], 4), P([[2, 3]], 4)) == P([[1, 3, 2]], 4) and P([[1, 3, 2]], 4) not in V
assert A4.left_cosets(V) == {V, A4.left(x123, V), A4.left(P([[1, 3, 2]], 4), V)}
done("grp.cosets.eg-a4-s4-mod-v4")


# --- grp.cosets.eg-gl-mod-sl (instance over the field with 3 elements) --------------------
def mm(a, b, p):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) % p for j in range(2)) for i in range(2))


def det2(a, p):
    return (a[0][0] * a[1][1] - a[0][1] * a[1][0]) % p


GL23 = Grp("GL(2,3)", [((1, 1), (0, 1)), ((1, 0), (1, 1)), ((2, 0), (0, 1))], lambda a, b: mm(a, b, 3),
           ((1, 0), (0, 1)))
SL = frozenset(m for m in GL23.el if det2(m, 3) == 1)
assert len(GL23.el) == 48 and len(SL) == 24 and GL23.is_normal(SL)
assert GL23.left_cosets(SL) == {frozenset(m for m in GL23.el if det2(m, 3) == d) for d in (1, 2)}
instances("grp.cosets.eg-gl-mod-sl", "GL_2 over F_3: cosets of SL_2 are the two fibres of the determinant")

# --- grp.cosets.eg-integer-matrices-mod-even (instances) ----------------------------------
box = list(product(range(-3, 4), repeat=4))
reps = list(product((0, 1), repeat=4))
assert len(reps) == 16
for m in box:
    assert sum(1 for t in reps if all((a - b) % 2 == 0 for a, b in zip(m, t))) == 1
assert all(tuple((a + b) % 2 for a, b in zip(t, u)) in reps for t in reps for u in reps)
assert all(all((2 * a) % 2 == 0 for a in t) for t in reps)
instances("grp.cosets.eg-integer-matrices-mod-even", "unique 0-1 representative for every matrix with entries -3..3")

# --- grp.cosets.eg-reflection-subgroup-of-d4 ---------------------------------------------
rp, sp = P([[1, 2, 3, 4]], 4), P([[2, 4]], 4)
D4p = perm_group("D4", [rp, sp], 4)
Hs = frozenset({e4, sp})
r2, r3 = pmul(rp, rp), pmul(rp, pmul(rp, rp))
assert not D4p.is_normal(Hs)
assert D4p.left(rp, Hs) == {rp, pmul(rp, sp)} and pmul(sp, rp) == pmul(r3, sp)
assert pmul(e4, rp) in D4p.left(rp, Hs) and pmul(sp, rp) in D4p.left(r3, Hs)
assert D4p.left(rp, Hs) != D4p.left(r3, Hs)
assert pmul(rp, sp) == P([[1, 2], [3, 4]], 4) and pmul(r3, sp) == P([[1, 4], [2, 3]], 4)
done("grp.cosets.eg-reflection-subgroup-of-d4")


# --- false statements ---------------------------------------------------------------------
# false-quotient-by-any-subgroup: the S_3 claims are asserted with the pair; minimality:
for G in SMALL7:
    if len(G.el) < 6:
        assert all(G.is_normal(Hx) for Hx in G.subgroups())
assert not S3.is_normal(H)
done("grp.cosets.false-quotient-by-any-subgroup")


def quotient_types(G):
    return [quotient(G, N) for N in G.normal_subgroups()]


def has_subgroup_iso(G, Qg):
    return any(len(Hx) == len(Qg.el) and iso(sub_grp(G, Hx), Qg) for Hx in G.subgroups())


# false-quotient-is-a-subgroup
assert not has_subgroup_iso(Q8, QZ)
# Z/4 over {0, 2}: N has no complement (the only subgroup of order 2 is N), yet G/N is isomorphic to N
N24 = C4.gen([2])
assert [Hx for Hx in C4.subgroups() if len(Hx) == 2] == [N24]
assert iso(quotient(C4, N24), sub_grp(C4, N24))
for G in SMALL7:
    for Qg in quotient_types(G):
        assert has_subgroup_iso(G, Qg), G.name
done("grp.cosets.false-quotient-is-a-subgroup")

# false-abelian-by-abelian
A3 = frozenset({e3, c123, c132})
assert S3.is_normal(A3) and sub_grp(S3, A3).abelian() and quotient(S3, A3).abelian() and not S3.abelian()
assert all(G.abelian() for G in SMALL7 if len(G.el) < 6)
done("grp.cosets.false-abelian-by-abelian")

# false-isomorphic-normal-subgroups-isomorphic-quotients
C42 = dprod(C4, C2)
Nn, Mm = C42.gen([(2, 0)]), C42.gen([(0, 1)])
assert len(Nn) == len(Mm) == 2
assert iso(quotient(C42, Nn), V4) and iso(quotient(C42, Mm), C4)
assert C42.order((1, 0)) == 4
for G in SMALL7:
    ns = G.normal_subgroups()
    for A, B in combinations(ns, 2):
        if len(A) == len(B) and iso(sub_grp(G, A), sub_grp(G, B)):
            assert iso(quotient(G, A), quotient(G, B)), G.name
done("grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients")

# false-same-pieces-same-group
for G in (C4, V4):
    twos = [Hx for Hx in G.subgroups() if len(Hx) == 2]
    assert twos and all(iso(quotient(G, Hx), C2) for Hx in twos)
assert not iso(C4, V4)
assert iso(sub_grp(S3, A3), C3) and iso(quotient(S3, A3), C2)
c6sub = C6.gen([2])
assert iso(sub_grp(C6, c6sub), C3) and iso(quotient(C6, c6sub), C2) and not iso(C6, S3)
done("grp.cosets.false-same-pieces-same-group")

# --- exercises ------------------------------------------------------------------------------
C12 = cyclic(12)
H4 = C12.gen([4])
assert H4 == {0, 4, 8}
Q12 = quotient(C12, H4)
assert C12.left_cosets(H4) == {frozenset({0, 4, 8}), frozenset({1, 5, 9}), frozenset({2, 6, 10}),
                               frozenset({3, 7, 11})}
coset = {x: C for C in Q12.el for x in C}
assert Q12.order(coset[1]) == 4 and Q12.order(coset[2]) == 2 and Q12.order(coset[3]) == 4
assert coset[5] == coset[1] and Q12.order(coset[5]) == 4
assert Q12.gen([coset[1]]) == Q12.el and iso(Q12, C4)
assert Q12.mul(coset[2], coset[3]) == coset[1] and Q12.mul(coset[3], coset[3]) == coset[2]
done("x.grp.cosets.quotient-group.01")


def order_mod_diag(a, b, bound=200):
    """Order of (a, b) + K in Z x Z, K generated by (2, 2); None if no k <= bound works."""
    for k in range(1, bound):
        if k * a == k * b and (k * a) % 2 == 0:
            return k
    return None


assert order_mod_diag(1, 1) == 2 and order_mod_diag(3, 3) == 2
assert order_mod_diag(2, 0) is None and order_mod_diag(3, 1) is None
assert all(not (k * 2 == k * 0) for k in range(1, 1000)) and 3 != 1
for x, want in [(Fraction(5, 12), 12), (Fraction(9, 6), 2), (Fraction(3, 4), 4)]:
    assert next(k for k in range(1, 100) if (k * x).denominator == 1) == want
try:
    import sympy
    assert sympy.sqrt(2).is_rational is False
except ImportError:
    pass
done("x.grp.cosets.quotient-group.02")

U15 = Grp("U15", [2, 7, 11], lambda a, b: (a * b) % 15, 1)
assert sorted(U15.el) == [1, 2, 4, 7, 8, 11, 13, 14]
H15 = U15.gen([4])
assert H15 == {1, 4}
assert U15.left_cosets(H15) == {frozenset({1, 4}), frozenset({2, 8}), frozenset({7, 13}), frozenset({11, 14})}
assert all((x * x) % 15 in H15 for x in U15.el)
assert (2 * 2) % 15 == 4 and (7 * 7) % 15 == 4 and (11 * 11) % 15 == 1
assert iso(quotient(U15, H15), V4)
D6 = dihedral(6)
R3 = D6.gen([(3, 0)])
QD6 = quotient(D6, R3)
assert len(QD6.el) == 6 and not QD6.abelian() and iso(QD6, S3)
done("x.grp.cosets.quotient-group.03")

C2sub = V4.gen([(1, 0)])
assert iso(sub_grp(V4, C2sub), C2) and iso(quotient(V4, C2sub), C2) and not iso(V4, C4)
assert S3.is_normal(A3) and not S3.abelian()
done("x.grp.cosets.quotient-group.04")

h = P([[1, 2], [3, 4]], 4)
b = P([[1, 2, 3]], 4)
bi = P([[1, 3, 2]], 4)
HA = frozenset({e4, h})
assert pmul(bi, pmul(h, b)) == P([[1, 3], [2, 4]], 4) and pmul(bi, pmul(h, b)) not in HA
assert A4.left(e4, HA) == A4.left(h, HA)
assert A4.left(b, HA) != A4.left(pmul(h, b), HA)
assert A4.left(b, HA) == {b, pmul(b, h)} and pmul(b, h) == P([[1, 3, 4]], 4)
assert pmul(h, b) == P([[2, 4, 3]], 4)
done("x.grp.cosets.quotient-group.05")

H3 = frozenset({e3, t12})
assert len(S3.left_cosets(H3)) == 3
g = t13
assert pmul(g, pmul(g, g)) == t13 and t13 not in H3
done("x.grp.cosets.quotient-group.08")


def commutators(G):
    return frozenset(G.mul(G.mul(a, b), G.mul(G.inv(a), G.inv(b))) for a in G.el for b in G.el)


assert commutators(S3) == A3 and S3.gen(commutators(S3)) == A3
assert len(S3.left_cosets(A3)) == 2 and quotient(S3, A3).abelian() and S3.gen([c123]) == A3
assert D4.is_normal(ZD4) and quotient(D4, ZD4).abelian() and D4.gen([(2, 0)]) == ZD4
assert pmul(pmul(t12, t13), pmul(t12, t13)) == c123
assert D4.mul(D4.mul(r, s), D4.mul(D4.inv(r), D4.inv(s))) == (2, 0)
assert commutators(D4) == ZD4
done("x.grp.cosets.quotient-group.09")

C4g = C4
N2 = C4g.gen([2])
assert quotient(C4g, N2).order(frozenset({1, 3})) == 2 and C4g.order(1) == 4 and C4g.order(3) == 4
done("x.grp.cosets.quotient-group.10")

assert S3.gen([t12, t13]) == S3.el and all(S3.order(x) == 3 or x == e3 for x in A3)
done("x.grp.cosets.quotient-group.12")

# Exercise 11(c): Z/4 over {0, 2}; non-identity elements of N and of G/N have order 2, but 1 has order 4
Q11 = quotient(C4, N2)
assert all(C4.order(x) == 2 for x in N2 if x != 0)
assert all(Q11.order(X) == 2 for X in Q11.el if X != N2) and C4.order(1) == 4
# the general witness Z/p^2 over <p>, for the first few primes
for pr in (2, 3, 5, 7):
    Gp = cyclic(pr * pr)
    Np = Gp.gen([pr])
    assert sorted(Np) == [k * pr for k in range(pr)]
    Qp = quotient(Gp, Np)
    assert len(Qp.el) == pr
    assert all(Gp.order(x) == pr for x in Np if x != 0)
    assert all(Qp.order(X) == pr for X in Qp.el if X != Np)
    assert Gp.order(1) == pr * pr
done("x.grp.cosets.quotient-group.11")

# at most one element of order 2: Q_8 has one, Q_8/{1, -1} has three; every subgroup of Q_8 has at most one
QZ13 = quotient(Q8, Zpm)
assert [x for x in Q8.el if Q8.order(x) == 2] == [neg(ONE)]
assert all(Q8.order(x) == 4 for x in (I_, J_, K_, neg(I_), neg(J_), neg(K_)))
assert sum(1 for X in QZ13.el if QZ13.order(X) == 2) == 3 and iso(QZ13, V4)
assert all(sum(1 for x in Hx if Q8.order(x) == 2) <= 1 for Hx in Q8.subgroups())
assert not any(len(Hx) == 4 and iso(sub_grp(Q8, Hx), V4) for Hx in Q8.subgroups())
done("x.grp.cosets.quotient-group.13")

twos = [Hx for Hx in C42.subgroups() if len(Hx) == 2]
assert sorted(sorted(Hx) for Hx in twos) == sorted(
    [sorted({(0, 0), (2, 0)}), sorted({(0, 0), (0, 1)}), sorted({(0, 0), (2, 1)})])
kinds = {tuple(sorted(Hx)): iso_type(quotient(C42, Hx)) for Hx in twos}
assert kinds[tuple(sorted({(0, 0), (2, 0)}))] == "V4"
assert kinds[tuple(sorted({(0, 0), (0, 1)}))] == "C4"
assert kinds[tuple(sorted({(0, 0), (2, 1)}))] == "C4"
done("x.grp.cosets.quotient-group.14")

# Z x Z modulo H generated by (2, 0) and (0, 3): (a, b) + H = (a', b') + H iff 2 | a - a' and 3 | b - b'
cos_box = {((a % 2), (b % 3)) for a in range(-10, 10) for b in range(-10, 10)}
assert len(cos_box) == 6
assert next(k for k in range(1, 100) if k % 2 == 0 and k % 3 == 0) == 6
assert len({((a % 2), (b % 2)) for a in range(-10, 10) for b in range(-10, 10)}) == 4
assert all((2 * a) % 2 == 0 and (2 * b) % 2 == 0 for a in range(-10, 10) for b in range(-10, 10))
done("x.grp.cosets.quotient-group.15")

for n in range(1, 13):
    Dn = dihedral(n)
    for d in range(1, n + 1):
        if n % d:
            continue
        K = Dn.gen([(d % n, 0)])
        assert len(K) == n // d and Dn.is_normal(K)
        Qn = quotient(Dn, K)
        assert len(Qn.el) == 2 * d
        assert iso(Qn, dihedral(d)) if d >= 3 else (iso(Qn, V4) if d == 2 else iso(Qn, C2))
instances("x.grp.cosets.quotient-group.16", "D_n / <r^d> for n <= 12 and every d dividing n")


def quotient_names(G):
    return sorted(iso_type(quotient(G, N)) for N in G.normal_subgroups())


def subgroup_names(G):
    return {iso_type(sub_grp(G, Hx)) for Hx in G.subgroups()}


assert quotient_names(D4) == sorted(["D4", "V4", "C2", "C2", "C2", "C1"])
assert quotient_names(Q8) == sorted(["Q8", "V4", "C2", "C2", "C2", "C1"])
assert quotient_names(C12) == sorted(["C12", "C6", "C4", "C3", "C2", "C1"])
assert quotient_names(S4) == sorted(["S4", "S3", "C2", "C1"])
assert "V4" not in subgroup_names(Q8)
for G in (D4, C12, S4):
    assert set(quotient_names(G)) <= subgroup_names(G), G.name
assert len(Q8.subgroups()) == 6 and len(Q8.normal_subgroups()) == 6
assert len(D4.normal_subgroups()) == 6 and len(S4.normal_subgroups()) == 4
assert len(D4.subgroups()) == 10
done("x.grp.cosets.quotient-group.17")

for n in range(1, 30):
    elts = {Fraction(k, n) for k in range(n)}
    of_order_dividing_n = {Fraction(a, bb) % 1 for bb in range(1, 61) for a in range(bb)
                           if (n * Fraction(a, bb)).denominator == 1}
    assert of_order_dividing_n == elts
instances("x.grp.cosets.quotient-group.18", "elements of Q/Z with denominator <= 60 killed by n are the k/n, n < 30")

QDZ = quotient(D4, ZD4)
subs_above = [Hx for Hx in D4.subgroups() if ZD4 <= Hx]
assert len(subs_above) == 5 and len(QDZ.subgroups()) == 5
images = {frozenset(D4.left(x, ZD4) for x in Hx) for Hx in subs_above}
assert images == set(QDZ.subgroups())
assert sorted(len(Hx) for Hx in subs_above) == [2, 4, 4, 4, 8]
assert D4.gen([(1, 0)]) in subs_above and D4.gen([(2, 0), (0, 1)]) in subs_above
assert D4.gen([(2, 0), (1, 1)]) in subs_above
done("x.grp.cosets.quotient-group.20")


def mp_partition(m, p):
    return lambda a: a if a < m else m + ((a - m) % p)


for m in range(0, 5):
    for p in range(1, 5):
        f = mp_partition(m, p)
        Rg = range(0, 40)
        assert all(f(a + bb) == f(a2 + b2) for a in Rg for a2 in Rg for bb in Rg for b2 in Rg
                   if f(a) == f(a2) and f(bb) == f(b2))
instances("x.grp.cosets.quotient-group.23", "the (m, p) partitions of N are compatible on 0..39, m < 5, p < 5")

for G in TESTED:
    for N in G.normal_subgroups():
        n = len(G.el) // len(N)
        if gcd(len(N), n) == 1:
            assert [Hx for Hx in G.subgroups() if len(Hx) == len(N)] == [N], G.name
instances("x.grp.cosets.quotient-group.24", "a normal subgroup of coprime order and index is the only one of its order")

# lifting-from-quotient, finite case: |G| = |N| |G/N| for every normal subgroup of the tested groups
for G in TESTED:
    for N in G.normal_subgroups():
        assert len(G.el) == len(N) * len(quotient(G, N).el)
instances("grp.cosets.lifting-from-quotient", "|G| = |N| |G/N| for every normal subgroup of 15 groups")

# order-in-quotient: |gN| is the least k with g^k in N, divides |g| and [G:N]
for G in TESTED:
    for N in G.normal_subgroups():
        Qg = quotient(G, N)
        where = {x: C for C in Qg.el for x in C}
        for x in G.el:
            k = Qg.order(where[x])
            assert k == next(j for j in range(1, len(G.el) + 1) if G.power(x, j) in N)
            assert G.order(x) % k == 0 and len(Qg.el) % k == 0 and G.power(x, len(Qg.el)) in N
instances("grp.cosets.order-in-quotient", "every element and normal subgroup of 15 groups")
