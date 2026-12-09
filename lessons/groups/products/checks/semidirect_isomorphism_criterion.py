"""Checks of the concrete claims in 12-semidirect-isomorphism-criterion.md.

Run from the cluster directory: python3 checks/semidirect_isomorphism_criterion.py
Plain Python, standard library only. Each block names the unit whose claims it asserts.
Where a unit's claim is general (all N, H, all n) the block checks instances only, and the
lesson's Check record says so.

A finite group is a pair (elements, mul) with mul a function of two elements; elements are
hashable. The semidirect product of N by H for an action act(h, n) has elements (n, h) and
product (n1, h1)(n2, h2) = (n1 * act(h1, n2), h1 * h2), as in the lesson.
"""
from itertools import product
from math import gcd
from collections import Counter


def done(unit, note=""):
    print("ok", unit, note)


# --- generic finite groups ---------------------------------------------------------------

class Group:
    def __init__(self, elements, mul, e):
        self.els = list(elements)
        self.mul = mul
        self.e = e
        self._inv = {}

    def inv(self, g):
        if g not in self._inv:
            for x in self.els:
                if self.mul(g, x) == self.e:
                    self._inv[g] = x
                    break
        return self._inv[g]

    def order(self, g):
        k, x = 1, g
        while x != self.e:
            x, k = self.mul(x, g), k + 1
        return k

    def stats(self):
        return dict(sorted(Counter(self.order(g) for g in self.els).items()))

    def involutions(self):
        return sum(1 for g in self.els if g != self.e and self.mul(g, g) == self.e)

    def centre(self):
        return [z for z in self.els if all(self.mul(z, g) == self.mul(g, z) for g in self.els)]

    def is_abelian(self):
        return len(self.centre()) == len(self.els)

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def centraliser_order(self, x):
        return sum(1 for g in self.els if self.mul(g, x) == self.mul(x, g))

    def is_group(self):
        E = set(self.els)
        ok = all(self.mul(a, b) in E for a in self.els for b in self.els)
        ok = ok and all(self.mul(self.e, a) == a == self.mul(a, self.e) for a in self.els)
        return ok


def semidirect(N, H, act):
    els = [(n, h) for n in N.els for h in H.els]
    return Group(els, lambda a, b: (N.mul(a[0], act(a[1], b[0])), H.mul(a[1], b[1])), (N.e, H.e))


def direct(N, H):
    return semidirect(N, H, lambda h, n: n)


def is_hom(G, K, f):
    return all(f(G.mul(a, b)) == K.mul(f(a), f(b)) for a in G.els for b in G.els)


def is_iso(G, K, f):
    return is_hom(G, K, f) and len({f(a) for a in G.els}) == len(K.els) == len(G.els)


def Z(n):
    return Group(range(n), lambda a, b: (a + b) % n, 0)


def cyc(n, t, m):
    """C_n x|_t C_m of the lesson: (x, j)(y, k) = (x + t^j y, j + k)."""
    assert gcd(t, n) == 1 and pow(t, m, n) == 1 % n
    return semidirect(Z(n), Z(m), lambda j, x: (pow(t, j, n) * x) % n)


def units(n):
    return [a for a in range(1, n + 1) if gcd(a, n) == 1] if n > 1 else [0]


def mult_order(t, n):
    k, x = 1, t % n
    while x != 1 % n:
        x, k = (x * t) % n, k + 1
    return k


def actions_cyclic(n, m):
    """The homomorphisms C_m -> Aut(C_n), as multipliers t with t^m = 1 mod n."""
    return [t % n for t in units(n) if pow(t, m, n) == 1 % n]


def orbits_cyclic(n, m):
    """Orbits of Aut(C_n) x Aut(C_m) on Hom(C_m, Aut(C_n)). Aut(C_n) is abelian, so it
    acts by the identity; the automorphism j -> kj of C_m sends t to t^(k^-1)."""
    ts = actions_cyclic(n, m)
    seen, orbs = set(), []
    for t in ts:
        if t in seen:
            continue
        orb = {pow(t, k, n) for k in units(m)} if m > 1 else {t}
        orbs.append(sorted(orb))
        seen |= orb
    return orbs


# --- permutations and small named groups ----------------------------------------------------

def pmul(s, t):
    return tuple(s[i] for i in t)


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
    return found


def perm_group(gens):
    n = len(gens[0])
    e = tuple(range(n))
    return Group(sorted(closure(gens, pmul, e)), pmul, e)


S3 = perm_group([(1, 2, 0), (1, 0, 2)])
S4 = perm_group([(1, 2, 3, 0), (1, 0, 2, 3)])
assert len(S3.els) == 6 and len(S4.els) == 24

# quaternion group: elements (sign, unit) with unit in '1ijk'
_Q = {('1', '1'): (1, '1'), ('1', 'i'): (1, 'i'), ('1', 'j'): (1, 'j'), ('1', 'k'): (1, 'k'),
      ('i', '1'): (1, 'i'), ('i', 'i'): (-1, '1'), ('i', 'j'): (1, 'k'), ('i', 'k'): (-1, 'j'),
      ('j', '1'): (1, 'j'), ('j', 'i'): (-1, 'k'), ('j', 'j'): (-1, '1'), ('j', 'k'): (1, 'i'),
      ('k', '1'): (1, 'k'), ('k', 'i'): (1, 'j'), ('k', 'j'): (-1, 'i'), ('k', 'k'): (-1, '1')}


def qmul(a, b):
    s, u = _Q[(a[1], b[1])]
    return (a[0] * b[0] * s, u)


Q8 = Group([(s, u) for s in (1, -1) for u in '1ijk'], qmul, (1, '1'))
assert Q8.is_group() and Q8.stats() == {1: 1, 2: 1, 4: 6}

# D_4 as permutations of the corners 0..3 of a square: r a rotation, s a reflection
D4 = perm_group([(1, 2, 3, 0), (0, 3, 2, 1)])
R4, SREF = (1, 2, 3, 0), (0, 3, 2, 1)
assert len(D4.els) == 8 and D4.stats() == {1: 1, 2: 5, 4: 2}


# --- 2 x 2 matrices over F_p ----------------------------------------------------------------

def mmul(A, B, p):
    return ((A[0] * B[0] + A[1] * B[2]) % p, (A[0] * B[1] + A[1] * B[3]) % p,
            (A[2] * B[0] + A[3] * B[2]) % p, (A[2] * B[1] + A[3] * B[3]) % p)


def mvec(A, v, p):
    return ((A[0] * v[0] + A[1] * v[1]) % p, (A[2] * v[0] + A[3] * v[1]) % p)


def GL2(p):
    els = [A for A in product(range(p), repeat=4) if (A[0] * A[3] - A[1] * A[2]) % p]
    return Group(els, lambda A, B: mmul(A, B, p), (1, 0, 0, 1))


def minv(A, p):
    d = pow((A[0] * A[3] - A[1] * A[2]) % p, -1, p)
    return ((A[3] * d) % p, (-A[1] * d) % p, (-A[2] * d) % p, (A[0] * d) % p)


def mpow(A, k, p):
    R = (1, 0, 0, 1)
    for _ in range(k):
        R = mmul(R, A, p)
    return R


def gl2_generators(p):
    g = next(a for a in range(1, p) if mult_order(a, p) == p - 1) if p > 2 else 1
    return [(1, 1, 0, 1), (0, 1, 1, 0), (g, 0, 0, 1)]


def classes_of_subgroups_of_order(p, q):
    """Conjugacy classes of subgroups of prime order q in GL_2(F_p): list of classes,
    each a list of subgroups (frozensets of matrices)."""
    I = (1, 0, 0, 1)
    els = [A for A in product(range(p), repeat=4) if (A[0] * A[3] - A[1] * A[2]) % p]
    of_order_q = [A for A in els if A != I and mpow(A, q, p) == I]
    subs = {frozenset(mpow(A, k, p) for k in range(q)) for A in of_order_q}
    gens = gl2_generators(p)
    assert len(closure(gens, lambda A, B: mmul(A, B, p), I)) == len(els)   # they generate
    gens = [(g, minv(g, p)) for g in gens]
    seen, classes = set(), []
    for S in subs:
        if S in seen:
            continue
        cls, frontier = {S}, [S]
        while frontier:
            new = []
            for T in frontier:
                for g, gi in gens:
                    U = frozenset(mmul(mmul(g, A, p), gi, p) for A in T)
                    if U not in cls:
                        cls.add(U)
                        new.append(U)
            frontier = new
        classes.append(sorted(cls, key=sorted))
        seen |= cls
    return classes


def vec_group(p):
    return Group([(a, b) for a in range(p) for b in range(p)],
                 lambda v, w: ((v[0] + w[0]) % p, (v[1] + w[1]) % p), (0, 0))


def vec_by_cyclic(p, A, m):
    """(F_p)^2 x| C_m with the generator of C_m acting as the matrix A (A^m = I)."""
    assert mpow(A, m, p) == (1, 0, 0, 1)
    pw = [mpow(A, j, p) for j in range(m)]
    return semidirect(vec_group(p), Z(m), lambda j, v: mvec(pw[j], v, p))


# === grp.products.pair-c7-by-c3-and-c8-by-c2 ===============================================
G2, G4 = cyc(7, 2, 3), cyc(7, 4, 3)
assert G2.is_group() and G4.is_group()
assert is_iso(G2, G4, lambda g: (g[0], (-g[1]) % 3))
assert not is_hom(G2, G4, lambda g: g)                     # the identity map is not one
assert (2 * 4) % 7 == 1 and {pow(2, j, 7) for j in range(3)} == {pow(4, j, 7) for j in range(3)} == {1, 2, 4}
assert G2.stats() == G4.stats() == {1: 1, 3: 14, 7: 6}
inv8 = {t: cyc(8, t, 2).involutions() for t in (1, 3, 5, 7)}
assert inv8 == {1: 3, 3: 5, 5: 3, 7: 9}
st8 = {t: cyc(8, t, 2).stats() for t in (1, 3, 5, 7)}
assert st8[1] == {1: 1, 2: 3, 4: 4, 8: 8}
assert st8[3] == {1: 1, 2: 5, 4: 6, 8: 4}
assert st8[5] == {1: 1, 2: 3, 4: 4, 8: 8}
assert st8[7] == {1: 1, 2: 9, 4: 2, 8: 4}
assert cyc(8, 1, 2).is_abelian() and not cyc(8, 5, 2).is_abelian()
# the squares (x, 1)^2 used in the pair
for t in (3, 5, 7):
    assert all(cyc(8, t, 2).mul((x, 1), (x, 1)) == (((1 + t) * x) % 8, 0) for x in range(8))
done("grp.products.pair-c7-by-c3-and-c8-by-c2", "C_7: (x,j)->(x,-j) is an isomorphism; C_8: 3, 5, 3, 9 involutions for t = 1, 3, 5, 7")

# === grp.products.equivalent-actions / semidirect-isomorphism-criterion =====================
# An instance where Aut(N) and Aut(H) are both non-abelian: N = (F_3)^2, H the subgroup
# of GL_2(F_3) generated by u = [[1,1],[0,1]] and d = diag(1,-1) (a copy of S_3), phi the
# inclusion. For alpha in GL_2(F_3) and beta = conjugation by k0 in H put
# psi_h = alpha phi_(beta^-1 h) alpha^-1, so that psi_(beta(h)) = alpha phi_h alpha^-1.
p = 3
GL = GL2(3)
assert len(GL.els) == 48
Hset = closure([(1, 1, 0, 1), (1, 0, 0, 2)], lambda A, B: mmul(A, B, 3), (1, 0, 0, 1))
Hm = Group(sorted(Hset), lambda A, B: mmul(A, B, 3), (1, 0, 0, 1))
assert len(Hm.els) == 6 and not Hm.is_abelian()
V3 = vec_group(3)
Gphi = semidirect(V3, Hm, lambda h, v: mvec(h, v, 3))
tested = wrong_beta = wrong_alpha = 0
for alpha in [(0, 1, 1, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 0, 1, 1)]:
    ai = minv(alpha, 3)
    for k0 in [(1, 1, 0, 1), (1, 2, 0, 1), (1, 0, 0, 2)]:
        k0i = minv(k0, 3)
        beta = lambda h: mmul(mmul(k0, h, 3), k0i, 3)
        betainv = lambda h: mmul(mmul(k0i, h, 3), k0, 3)
        psi = lambda h, v: mvec(mmul(mmul(alpha, betainv(h), 3), ai, 3), v, 3)
        Gpsi = semidirect(V3, Hm, psi)
        assert Gpsi.is_group()
        # the relation psi_(beta(h)) alpha = alpha phi_h
        assert all(psi(beta(h), mvec(alpha, v, 3)) == mvec(alpha, mvec(h, v, 3), 3)
                   for h in Hm.els for v in V3.els)
        assert is_iso(Gphi, Gpsi, lambda g: (mvec(alpha, g[0], 3), beta(g[1])))
        tested += 1
        # negative controls: the inverse of beta, or the inverse of alpha, in its place
        if not is_hom(Gphi, Gpsi, lambda g: (mvec(alpha, g[0], 3), betainv(g[1]))):
            wrong_beta += 1
        if not is_hom(Gphi, Gpsi, lambda g: (mvec(ai, g[0], 3), beta(g[1]))):
            wrong_alpha += 1
assert tested == 12 and wrong_beta == 8 and wrong_alpha == 9
done("grp.products.semidirect-isomorphism-criterion",
     f"12 pairs (alpha, beta) on (F_3)^2 x| S_3; wrong-direction maps fail in {wrong_beta} and {wrong_alpha} of 12")

# part 2 (factor-preserving isomorphisms are pairs) on C_7 x|_2 C_3 -> C_7 x|_4 C_3:
# every isomorphism that keeps both factors has the form (alpha, beta) with the relation.
count = 0
for a in units(7):
    for b in units(3):
        f = lambda g: ((a * g[0]) % 7, (b * g[1]) % 3)
        if is_hom(G2, G4, f):
            count += 1
            assert all(pow(4, (b * j) % 3, 7) == pow(2, j, 7) for j in range(3))
assert count == 6          # beta must be inversion; alpha is free because Aut(C_7) is abelian
done("grp.products.equivalent-actions", "C_7 x|_2 C_3 -> C_7 x|_4 C_3: the 6 pairs (alpha, inversion) and no others")

# === grp.products.semidirect-cyclic-acting-group ============================================
# the lifting lemma: every unit modulo d is the residue of a unit modulo m, for d | m
for m in range(1, 121):
    for d in range(1, m + 1):
        if m % d == 0:
            assert {k % d for k in units(m)} == {k % d for k in units(d)}, (m, d)
# the recipe of the proof: t = product of the primes dividing m but not d and not k
def lift(k, d, m):
    t = 1
    for q in range(2, m + 1):
        if m % q == 0 and all(q % r for r in range(2, q)) and d % q and k % q:
            t *= q
    return k + d * t
for m in range(1, 121):
    for d in range(1, m + 1):
        if m % d == 0:
            for k in range(1, d + 1):
                if gcd(k, d) == 1:
                    assert gcd(lift(k, d, m), m) == 1 and lift(k, d, m) % d == k % d
# cyclic N: two multipliers generate the same subgroup of units iff they are in one orbit,
# and then (x, j) -> (x, k j) is an isomorphism
checked = 0
for n in range(2, 31):
    for m in range(2, 13):
        ts = actions_cyclic(n, m)
        orbs = orbits_cyclic(n, m)
        for t in ts:
            for t2 in ts:
                same_image = {pow(t, j, n) for j in range(m)} == {pow(t2, j, n) for j in range(m)}
                same_orbit = any(t in o and t2 in o for o in orbs)
                assert same_image == same_orbit
                if same_image and t != t2 and n * m <= 60:
                    k = next(k for k in units(m) if pow(t2, k, n) == t)
                    assert is_iso(cyc(n, t, m), cyc(n, t2, m), lambda g: (g[0], (k * g[1]) % m))
                    checked += 1
assert checked > 20
# a non-abelian automorphism group: orbits on Hom(C_m, GL_2(F_3)) against classes of
# cyclic subgroups of order dividing m
def hom_orbits_gl2(pp, m):
    G = GL2(pp)
    I = (1, 0, 0, 1)
    homs = [A for A in G.els if mpow(A, m, pp) == I]
    gens = [(g, minv(g, pp)) for g in gl2_generators(pp)]
    seen, n_orb = set(), 0
    for A in homs:
        if A in seen:
            continue
        n_orb += 1
        orb, frontier = {A}, [A]
        while frontier:
            new = []
            for B in frontier:
                nb = [mmul(mmul(g, B, pp), gi, pp) for g, gi in gens]
                nb += [mpow(B, k, pp) for k in units(m)]
                for C in nb:
                    if C not in orb:
                        orb.add(C)
                        new.append(C)
            frontier = new
        seen |= orb
    return n_orb


def cyclic_subgroup_classes_gl2(pp, m):
    G = GL2(pp)
    I = (1, 0, 0, 1)
    subs = set()
    for A in G.els:
        if mpow(A, m, pp) == I:
            S, B = {I}, A
            while B != I:
                S.add(B)
                B = mmul(B, A, pp)
            subs.add(frozenset(S))
    gens = [(g, minv(g, pp)) for g in gl2_generators(pp)]
    seen, n_cls = set(), 0
    for S in subs:
        if S in seen:
            continue
        n_cls += 1
        cls, frontier = {S}, [S]
        while frontier:
            new = []
            for T in frontier:
                for g, gi in gens:
                    U = frozenset(mmul(mmul(g, A, pp), gi, pp) for A in T)
                    if U not in cls:
                        cls.add(U)
                        new.append(U)
            frontier = new
        seen |= cls
    return n_cls


gl3_counts = {}
for m in (2, 3, 4, 6, 8):
    a, b = hom_orbits_gl2(3, m), cyclic_subgroup_classes_gl2(3, m)
    assert a == b
    gl3_counts[m] = a
assert gl3_counts == {2: 3, 3: 2, 4: 4, 6: 5, 8: 5}
done("grp.products.semidirect-cyclic-acting-group",
     f"lifting of units for m <= 120; cyclic N, n <= 30, m <= 12; Hom(C_m, GL_2(F_3)) orbits = classes of cyclic subgroups: {gl3_counts}")

# === grp.products.false-conjugate-images-infinite-cyclic (arithmetic only) ==================
assert mult_order(4, 11) == 5 and (4 * 4) % 11 == 5 and (5 * 9) % 11 == 1
assert {pow(4, j, 11) for j in range(5)} == {pow(5, j, 11) for j in range(5)}
assert 4 not in (5, 9) and pow(5, 3, 11) == 4
assert all((x - 5 * x) % 11 in range(11) for x in range(11)) and len({(x - 5 * x) % 11 for x in range(11)}) == 11
done("grp.products.false-conjugate-images-infinite-cyclic", "arithmetic modulo 11 only; the groups are infinite")

# === grp.products.inner-action-gives-direct-product =========================================
def inner(N, t):
    return lambda h, n: N.conj(t(h), n)

# S_3 x| C_2 by conjugation by a transposition
tau = (1, 0, 2)
C2 = Z(2)
t_s3 = lambda h: tau if h else S3.e
A = semidirect(S3, C2, inner(S3, t_s3))
B = direct(S3, C2)
assert not all(A.mul(a, b) == B.mul(a, b) for a in A.els for b in A.els)
assert is_iso(A, B, lambda g: (S3.mul(g[0], t_s3(g[1])), g[1]))
K = [(S3.inv(t_s3(h)), h) for h in C2.els]
assert all(A.mul(k, (n, 0)) == A.mul((n, 0), k) for k in K for n in S3.els)
assert A.stats() == B.stats() == {1: 1, 2: 7, 3: 2, 6: 2}
# H = S_3 mapping into N = S_4 by the inclusion (fixing the last point)
incl = lambda h: h + (3,)
A2 = semidirect(S4, S3, inner(S4, incl))
assert is_iso(A2, direct(S4, S3), lambda g: (S4.mul(g[0], incl(g[1])), g[1]))
# G x| G under conjugation, G = S_3 and G = Q_8
for G in (S3, Q8):
    A3 = semidirect(G, G, lambda h, n: G.conj(h, n))
    assert is_iso(A3, direct(G, G), lambda g: (G.mul(g[0], g[1]), g[1]))
done("grp.products.inner-action-gives-direct-product",
     "S_3 x| C_2, S_4 x| S_3, S_3 x| S_3 and Q_8 x| Q_8: (n, h) -> (n t(h), h) is an isomorphism")

# === grp.products.false-inner-action-gives-direct-product ===================================
qi = (1, 'i')
P = semidirect(Q8, C2, lambda h, n: Q8.conj(qi, n) if h else n)
assert P.is_group()
assert P.involutions() == 7 and direct(Q8, C2).involutions() == 3
assert P.stats() == {1: 1, 2: 7, 4: 8} and direct(Q8, C2).stats() == {1: 1, 2: 3, 4: 12}
assert len(P.centre()) == 4
zz = (Q8.inv(qi), 1)
assert P.mul(zz, zz) == ((-1, '1'), 0) and all(P.mul(zz, g) == P.mul(g, zz) for g in P.els)
assert Q8.order(qi) == 4
done("grp.products.false-inner-action-gives-direct-product", "Q_8 x| C_2 by conjugation by i: 7 involutions, against 3 in Q_8 x C_2")

# === grp.products.semidirect-isomorphism-converse ===========================================
def base_is_solutions(G, nN):
    sol = {g for g in G.els if G.order(g) != 0 and nN % G.order(g) == 0}
    return sol == {g for g in G.els if g[1] == G.e[1]}

n_coprime = 0
for (n, m) in [(5, 4), (7, 3), (13, 3), (9, 2), (15, 2), (7, 6), (3, 4), (11, 5)]:
    for t in actions_cyclic(n, m):
        assert base_is_solutions(cyc(n, t, m), n)
        n_coprime += 1
for Amat in [(1, 0, 0, 1), (2, 0, 0, 2), (1, 0, 0, 2)]:
    assert base_is_solutions(vec_by_cyclic(3, Amat, 2), 9)
    n_coprime += 1
assert n_coprime == 32
# without coprimality the base is not the set of solutions of x^|N| = e
assert not base_is_solutions(cyc(8, 3, 2), 8) and not base_is_solutions(cyc(4, 3, 4), 4)
done("grp.products.semidirect-isomorphism-converse", "in 32 products of coprime orders the base is the set of solutions of x^|N| = e")

# === grp.products.count-semidirect-products =================================================
def distinct_invariants(groups):
    inv = [(tuple(G.stats().items()), len(G.centre())) for G in groups]
    return len(set(inv))

table = {}
for (n, m) in [(7, 3), (13, 3), (9, 3), (4, 4), (5, 4), (3, 4), (8, 2), (13, 4), (15, 2), (16, 2), (7, 6), (5, 8), (3, 8), (21, 2)]:
    orbs = orbits_cyclic(n, m)
    groups = [cyc(n, o[0], m) for o in orbs]
    table[(n, m)] = (len(actions_cyclic(n, m)), len(orbs), distinct_invariants(groups))
    assert distinct_invariants(groups) == len(orbs), (n, m)
assert table[(7, 3)] == (3, 2, 2) and table[(13, 3)] == (3, 2, 2) and table[(9, 3)] == (3, 2, 2)
assert table[(4, 4)] == (2, 2, 2) and table[(5, 4)] == (4, 3, 3) and table[(3, 4)] == (2, 2, 2)
assert table[(8, 2)] == (4, 4, 4) and table[(13, 4)] == (4, 3, 3)
done("grp.products.count-semidirect-products", f"(actions, orbits, groups told apart by element orders and centre): {table}")

# === grp.products.unique-nontrivial-action-of-prime =========================================
assert len(classes_of_subgroups_of_order(2, 3)) == 1
assert len(classes_of_subgroups_of_order(2, 2)) == 1
cl32 = classes_of_subgroups_of_order(3, 2)
assert sorted(len(c) for c in cl32) == [1, 12]
assert len(classes_of_subgroups_of_order(3, 3)) == 1
for (n, pp) in [(7, 3), (13, 3), (11, 5), (9, 3), (5, 2), (25, 5), (31, 5), (49, 7)]:
    nontrivial = [o for o in orbits_cyclic(n, pp) if o != [1]]
    assert len(nontrivial) == 1
done("grp.products.unique-nontrivial-action-of-prime", "GL_2(F_2): one class of subgroups of order 3 and of order 2; cyclic N: one non-trivial orbit in 8 cases")

# === grp.products.eg-c5-by-c4-actions ======================================================
assert actions_cyclic(5, 4) == [1, 2, 3, 4] and orbits_cyclic(5, 4) == [[1], [2, 3], [4]]
F2, F3_, F4, F1 = cyc(5, 2, 4), cyc(5, 3, 4), cyc(5, 4, 4), cyc(5, 1, 4)
assert pow(3, 3, 5) == 2 and is_iso(F2, F3_, lambda g: (g[0], (3 * g[1]) % 4))
assert F1.stats() == {1: 1, 2: 1, 4: 2, 5: 4, 10: 4, 20: 8}
assert F4.stats() == {1: 1, 2: 1, 4: 10, 5: 4, 10: 4} and len(F4.centre()) == 2
assert F2.stats() == {1: 1, 2: 5, 4: 10, 5: 4} and len(F2.centre()) == 1
assert sorted(F4.centre()) == [(0, 0), (0, 2)]
def dicyclic_data(G, m):
    """a = (1, 2) has order 2m, b = (0, 1) has b^2 = a^m and b a b^-1 = a^-1."""
    a, b = (1, 2), (0, 1)
    am = G.e
    for _ in range(m):
        am = G.mul(am, a)
    return G.order(a) == 2 * m and G.mul(b, b) == am == (0, 2) and G.conj(b, a) == G.inv(a)
assert dicyclic_data(F4, 5)
done("grp.products.eg-c5-by-c4-actions", "orbits {1}, {2,3}, {4}: C_20, Frobenius group, dicyclic group")

# === grp.products.eg-c3-squared-by-c2 ======================================================
I2 = (1, 0, 0, 1)
invs = [Amat for Amat in GL.els if Amat != I2 and mmul(Amat, Amat, 3) == I2]
assert len(invs) == 13
E0, E1, E2 = vec_by_cyclic(3, I2, 2), vec_by_cyclic(3, (2, 0, 0, 2), 2), vec_by_cyclic(3, (1, 0, 0, 2), 2)
assert E0.is_abelian() and E0.stats() == {1: 1, 2: 1, 3: 8, 6: 8}
assert E1.stats() == {1: 1, 2: 9, 3: 8} and len(E1.centre()) == 1
assert E2.stats() == {1: 1, 2: 3, 3: 8, 6: 6} and len(E2.centre()) == 3
S3C3 = direct(S3, Z(3))
assert S3C3.stats() == E2.stats() and len(S3C3.centre()) == 3
# an explicit isomorphism S_3 x C_3 -> (F_3)^2 x|_diag(1,-1) C_2:
# the 3-cycle c -> ((0,1), 0), the transposition -> ((0,0), 1), the generator of C_3 -> ((1,0), 0)
def s3c3_to_e2(g):
    s, z = g
    c = (1, 2, 0)
    for i in range(3):
        for j in range(2):
            ci = S3.e
            for _ in range(i):
                ci = pmul(ci, c)
            if pmul(ci, tau if j else S3.e) == s:
                return ((z, i), j)
assert is_iso(S3C3, E2, s3c3_to_e2)
done("grp.products.eg-c3-squared-by-c2", "13 involutions in GL_2(F_3) in classes of 1 and 12; three groups of order 18")

# === grp.products.eg-a4-and-dic3 ===========================================================
A4like = vec_by_cyclic(2, (0, 1, 1, 1), 3)
assert A4like.stats() == {1: 1, 2: 3, 3: 8}
A4 = Group([g for g in S4.els if sum(1 for i in range(4) for j in range(i) if g[j] > g[i]) % 2 == 0], pmul, S4.e)
assert A4.stats() == A4like.stats()
assert actions_cyclic(3, 4) == [1, 2]
Dic3 = cyc(3, 2, 4)
assert Dic3.stats() == {1: 1, 2: 1, 3: 2, 4: 6, 6: 2} and not Dic3.is_abelian()
assert dicyclic_data(Dic3, 3)
assert sorted(h for h in range(4) if pow(2, h, 3) == 1) == [0, 2]          # the kernel of the action
done("grp.products.eg-a4-and-dic3", "V_4 x| C_3 has the element orders of A_4; C_3 x| C_4 has one involution and six elements of order 4")

# === grp.products.eg-d4-from-two-normal-factors ============================================
W1 = vec_by_cyclic(2, (0, 1, 1, 0), 2)
W2 = cyc(4, 3, 2)
assert W1.stats() == W2.stats() == D4.stats() == {1: 1, 2: 5, 4: 2}
assert not W1.is_abelian() and not W2.is_abelian()
# an explicit isomorphism C_4 x|_3 C_2 -> V_4 x|_swap C_2 : (1,0) -> ((1,0),1), (0,1) -> ((0,0),1)
def w2_to_w1(g):
    x, j = g
    r, out = ((1, 0), 1), W1.e
    for _ in range(x):
        out = W1.mul(out, r)
    return W1.mul(out, ((0, 0), j))
assert is_iso(W2, W1, w2_to_w1)
rr, ss = ((1, 0), 1), ((0, 0), 1)
assert W1.mul(rr, rr) == ((1, 1), 0) and W1.order(rr) == 4 and W1.conj(ss, rr) == ((0, 1), 1) == W1.inv(rr)
done("grp.products.eg-d4-from-two-normal-factors", "V_4 x| C_2 and C_4 x| C_2 are isomorphic")

# === grp.products.eg-group-acting-on-itself-by-conjugation =================================
S3S3 = semidirect(S3, S3, lambda h, n: S3.conj(h, n))
assert is_iso(S3S3, direct(S3, S3), lambda g: (S3.mul(g[0], g[1]), g[1]))
assert len(S3.centre()) == 1 and len(S3S3.centre()) == 1
Kc = [(S3.inv(h), h) for h in S3.els]
assert all(S3S3.mul(k, (n, S3.e)) == S3S3.mul((n, S3.e), k) for k in Kc for n in S3.els)
done("grp.products.eg-group-acting-on-itself-by-conjugation", "S_3 x| S_3 under conjugation: (n, h) -> (nh, h); the complement (h^-1, h) commutes with the base")

# === grp.products.false-isomorphic-forces-equivalent-actions ===============================
# (the isomorphism is asserted under inner-action-gives-direct-product above)
# no witness of order below 12: the pairs (N, H) of cyclic groups or V_4 with |N||H| <= 11
# and a non-trivial action have exactly two orbits, one abelian product and one not
for (n, m) in [(3, 2), (4, 2), (5, 2), (3, 3), (5, 1), (7, 1), (3, 1), (4, 1), (2, 2), (2, 3), (2, 4), (2, 5)]:
    orbs = orbits_cyclic(n, m)
    assert len(orbs) <= 2
    if len(orbs) == 2:
        assert cyc(n, orbs[0][0], m).is_abelian() != cyc(n, orbs[1][0], m).is_abelian()
assert len(classes_of_subgroups_of_order(2, 2)) == 1       # V_4 with C_2: one non-trivial orbit
assert vec_by_cyclic(2, I2, 2).is_abelian() and not W1.is_abelian()
done("grp.products.false-isomorphic-forces-equivalent-actions", "S_3 x| C_2; below order 12 each pair (N, H) gives at most one abelian and one non-abelian product")

# === grp.products.false-same-image-same-product ============================================
Hk = Group([(a, b) for a in range(4) for b in range(2)], lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2), (0, 0))
Z3 = Z(3)
PA = semidirect(Z3, Hk, lambda h, x: (pow(2, h[0], 3) * x) % 3)    # kernel <u^2, v>, a four-group
PB = semidirect(Z3, Hk, lambda h, x: (pow(2, h[1], 3) * x) % 3)    # kernel <u>, cyclic of order 4
assert PA.is_group() and PB.is_group()
assert PA.involutions() == 3 and PB.involutions() == 7
assert PA.stats() == direct(Dic3, Z(2)).stats() and PB.stats() == direct(S3, Z(4)).stats()
kerA = sorted(h for h in Hk.els if pow(2, h[0], 3) == 1)
kerB = sorted(h for h in Hk.els if pow(2, h[1], 3) == 1)
assert kerA == [(0, 0), (0, 1), (2, 0), (2, 1)] and kerB == [(0, 0), (1, 0), (2, 0), (3, 0)]
PC = semidirect(Z3, Hk, lambda h, x: (pow(2, h[0] + h[1], 3) * x) % 3)   # kernel <u v>
assert PC.stats() == PB.stats()
assert is_iso(PB, PC, lambda g: (g[0], (g[1][0], (g[1][0] + g[1][1]) % 2)))    # beta(u) = uv, beta(v) = v
done("grp.products.false-same-image-same-product", "C_3 x| (C_4 x C_2): 3 involutions with kernel V_4, 7 with kernel C_4")

# === grp.products.false-isomorphic-images-same-product =====================================
assert [mult_order(t, 8) for t in (3, 5, 7)] == [2, 2, 2]
assert len({tuple(st8[t].items()) for t in (1, 3, 5, 7)} | {None}) - 1 == 3   # t = 1 and t = 5 share element orders
assert len({(tuple(st8[t].items()), len(cyc(8, t, 2).centre())) for t in (1, 3, 5, 7)}) == 4
assert [cyc(8, t, 2).involutions() for t in (3, 5, 7)] == [5, 3, 9]
done("grp.products.false-isomorphic-images-same-product", "C_8 x| C_2 with multipliers 3, 5, 7: 5, 3, 9 involutions")

# === exercises =============================================================================
# x.01
assert actions_cyclic(7, 3) == [1, 2, 4] and orbits_cyclic(7, 3) == [[1], [2, 4]]
assert actions_cyclic(13, 3) == [1, 3, 9] and orbits_cyclic(13, 3) == [[1], [3, 9]]
assert actions_cyclic(9, 3) == [1, 4, 7] and orbits_cyclic(9, 3) == [[1], [4, 7]]
assert actions_cyclic(4, 4) == [1, 3] and orbits_cyclic(4, 4) == [[1], [3]]
assert actions_cyclic(15, 4) == [1, 2, 4, 7, 8, 11, 13, 14]
assert orbits_cyclic(15, 4) == [[1], [2, 8], [4], [7, 13], [11], [14]]
g15 = [cyc(15, o[0], 4) for o in orbits_cyclic(15, 4)]
assert distinct_invariants(g15) == 6
assert [len(G.centre()) for G in g15] == [60, 1, 6, 3, 10, 2]
for o, G in zip(orbits_cyclic(15, 4), g15):
    t = o[0]
    if t != 1:
        assert len(G.centre()) == gcd(15, t - 1) * (4 // mult_order(t, 15))
done("x.grp.products.semidirect-isomorphism-criterion.01", "actions and orbits for (7,3), (13,3), (9,3), (4,4)")
done("x.grp.products.semidirect-isomorphism-criterion.04", "C_15 x| C_4: 8 actions, 6 orbits, centres of orders 60, 1, 6, 3, 10, 2")
# x.02
assert actions_cyclic(13, 4) == [1, 5, 8, 12] and orbits_cyclic(13, 4) == [[1], [5, 8], [12]]
assert (5 * 8) % 13 == 1 and is_iso(cyc(13, 5, 4), cyc(13, 8, 4), lambda g: (g[0], (-g[1]) % 4))
assert len(cyc(13, 12, 4).centre()) == 2 and len(cyc(13, 5, 4).centre()) == 1
done("x.grp.products.semidirect-isomorphism-criterion.02", "C_13 x| C_4: three groups")
# x.03
assert (4 * 4) % 9 == 7 and is_iso(cyc(9, 4, 3), cyc(9, 7, 3), lambda g: (g[0], (2 * g[1]) % 3))
assert len(cyc(15, 4, 2).centre()) == 3 and len(cyc(15, 11, 2).centre()) == 5
assert cyc(16, 7, 2).involutions() == 9 and cyc(16, 9, 2).involutions() == 3
assert pow(7, 2, 16) == 1 and pow(9, 2, 16) == 1
assert is_iso(cyc(7, 2, 6), cyc(7, 4, 6), lambda g: (g[0], (5 * g[1]) % 6))
assert orbits_cyclic(7, 6) == [[1], [2, 4], [3, 5], [6]]
done("x.grp.products.semidirect-isomorphism-criterion.03", "four yes/no comparisons")
# x.05 (S_3 x| C_2): images of the listed elements
c3 = (1, 2, 0)
theta = lambda g: (S3.mul(g[0], t_s3(g[1])), g[1])
assert theta((S3.e, 1)) == (tau, 1) and theta((tau, 1)) == (S3.e, 1) and theta((c3, 1)) == (pmul(c3, tau), 1)
assert A.order((c3, 1)) == 2 and A.order((tau, 1)) == 2 and B.order((c3, 1)) == 6
assert sorted(A.centre()) == sorted([(S3.e, 0), (tau, 1)])
done("x.grp.products.semidirect-isomorphism-criterion.05", "S_3 x| C_2: centre {e, (tau, c)}")
# x.07 (true/false): witnesses
assert [mult_order(t, 8) for t in (3, 5, 7)] == [2, 2, 2]          # all three actions injective
assert len(A.centre()) == 2
done("x.grp.products.semidirect-isomorphism-criterion.07", "witnesses re-used from the false statements")
# x.08: for p | q - 1 all non-trivial C_q x| C_p are isomorphic (instances)
for (q, pp) in [(7, 3), (11, 5), (13, 3), (31, 5), (29, 7), (43, 7), (7, 2), (13, 2)]:
    assert len(orbits_cyclic(q, pp)) == 2 and len(actions_cyclic(q, pp)) == pp
assert [pow(4, k, 11) for k in range(1, 5)] == [4, 5, 9, 3]
assert is_iso(cyc(11, 3, 5), cyc(11, 4, 5), lambda g: (g[0], (4 * g[1]) % 5))
for (q, pp) in [(5, 3), (7, 5), (11, 3), (11, 7)]:
    assert len(actions_cyclic(q, pp)) == 1
done("x.grp.products.semidirect-isomorphism-criterion.08", "instances of C_q x| C_p")
# x.09: classes of subgroups of order q in GL_2(F_p)
cls = {(pp, q): len(classes_of_subgroups_of_order(pp, q)) for (pp, q) in [(3, 2), (2, 2), (2, 3), (7, 3), (5, 2), (5, 3), (7, 2)]}
assert cls == {(3, 2): 2, (2, 2): 1, (2, 3): 1, (7, 3): 3, (5, 2): 2, (5, 3): 1, (7, 2): 2}
assert pow(2, 3, 7) == 1
G_scalar = vec_by_cyclic(7, (2, 0, 0, 2), 3)
G_mixed = vec_by_cyclic(7, (2, 0, 0, 4), 3)
G_one = vec_by_cyclic(7, (1, 0, 0, 2), 3)
assert len(G_scalar.centre()) == 1 and len(G_mixed.centre()) == 1 and len(G_one.centre()) == 7
assert G_scalar.stats() == G_mixed.stats() == {1: 1, 3: 98, 7: 48}
def normal_subgroups_of_order_7(G):
    lines = set()
    for v in product(range(7), repeat=2):
        if v != (0, 0):
            lines.add(frozenset((((k * v[0]) % 7, (k * v[1]) % 7), 0) for k in range(7)))
    gen = ((0, 0), 1)
    geni = G.inv(gen)
    return sum(1 for L in lines if all(G.mul(G.mul(gen, x), geni) in L for x in L))
assert normal_subgroups_of_order_7(G_scalar) == 8 and normal_subgroups_of_order_7(G_mixed) == 2
assert normal_subgroups_of_order_7(G_one) == 2
assert len(vec_by_cyclic(5, (4, 0, 0, 4), 2).centre()) == 1 and len(vec_by_cyclic(5, (1, 0, 0, 4), 2).centre()) == 5
assert vec_by_cyclic(5, (4, 0, 0, 4), 2).involutions() == 25
done("x.grp.products.semidirect-isomorphism-criterion.09", f"classes of subgroups of order q in GL_2(F_p): {cls}")
# x.10: C_n x|_a C_2 is determined by a
for n in range(2, 65):
    seen = {}
    for a in actions_cyclic(n, 2):
        zc = 2 * n if a == 1 else gcd(n, a - 1)
        iv = gcd(n, a + 1) + (1 if n % 2 == 0 else 0)
        if n <= 26:
            G = cyc(n, a, 2)
            assert len(G.centre()) == zc and G.involutions() == iv
        assert (zc, iv) not in seen, (n, a)
        seen[(zc, iv)] = a
done("x.grp.products.semidirect-isomorphism-criterion.10", "n <= 64: the order of the centre and the number of involutions determine a (groups built for n <= 26)")
# x.11: C_8 x| C_2
assert {t: (st8[t].get(2, 0), st8[t].get(4, 0)) for t in (1, 3, 5, 7)} == {1: (3, 4), 3: (5, 6), 5: (3, 4), 7: (9, 2)}
assert len(cyc(8, 5, 2).centre()) == 4
done("x.grp.products.semidirect-isomorphism-criterion.11", "elements of order 2 and 4: (3,4), (5,6), (3,4), (9,2)")
# x.12: Z^2 x| C_2: ker(I + A) / im(I - A) for the three matrices, on a box
def h1_size(Amat, box=4):
    rng = range(-box, box + 1)
    def ap(v):
        return (Amat[0] * v[0] + Amat[1] * v[1], Amat[2] * v[0] + Amat[3] * v[1])
    ker = [v for v in product(rng, repeat=2) if (v[0] + ap(v)[0], v[1] + ap(v)[1]) == (0, 0)]
    im = {(m[0] - ap(m)[0], m[1] - ap(m)[1]) for m in product(range(-3 * box, 3 * box + 1), repeat=2)}
    reps = []
    for v in ker:
        if not any((v[0] - w[0], v[1] - w[1]) in im for w in reps):
            reps.append(v)
    return len(reps)
assert h1_size((1, 0, 0, -1)) == 2 and h1_size((0, 1, 1, 0)) == 1 and h1_size((-1, 0, 0, -1)) == 4
done("x.grp.products.semidirect-isomorphism-criterion.12", "classes of involutions outside Z^2: 2, 1, 4 (computed on a box of the lattice)")
# x.13: S_4 with C_2 acting as conjugation by (1 2) and by (1 2)(3 4)
t12, t1234 = (1, 0, 2, 3), (1, 0, 3, 2)
for tt in (t12, t1234):
    tf = lambda h, tt=tt: tt if h else S4.e
    X = semidirect(S4, C2, inner(S4, tf))
    assert is_iso(X, direct(S4, C2), lambda g, tf=tf: (S4.mul(g[0], tf(g[1])), g[1]))
assert S4.centraliser_order(t12) == 4 and S4.centraliser_order(t1234) == 8
assert len(S4.centre()) == 1
assert sorted(g for g in S4.els if pmul(g, t12) == pmul(t12, g)) == sorted([S4.e, t12, (0, 1, 3, 2), t1234])
SS = direct(S3, S3)
assert SS.centraliser_order((tau, S3.e)) == 12 and SS.centraliser_order((tau, tau)) == 4 and len(SS.centre()) == 1
done("x.grp.products.semidirect-isomorphism-criterion.13", "S_4 x| C_2 twice: both S_4 x C_2; centralisers of orders 4 and 8")
# x.14 (find-flaw): the three actions of C_4 x C_2 on C_3 with image of order 2
assert PB.stats() == PC.stats() != PA.stats()
done("x.grp.products.semidirect-isomorphism-criterion.14", "two groups from three kernels")
# x.15 (explore): numbers of orbits for C_p x| C_(q^2) and C_(p^2) x| C_q
def ndiv(n):
    return sum(1 for d in range(1, n + 1) if n % d == 0)
ex15 = {}
for (pp, q) in [(3, 2), (5, 2), (7, 2), (13, 2), (17, 2), (7, 3), (19, 3), (37, 3), (2, 3), (11, 5), (3, 3), (5, 5), (2, 2)]:
    k = len(orbits_cyclic(pp, q * q))
    assert k == ndiv(gcd(q * q, pp - 1))
    assert distinct_invariants([cyc(pp, o[0], q * q) for o in orbits_cyclic(pp, q * q)]) == k
    ex15[(pp, q)] = k
assert ex15[(3, 2)] == 2 and ex15[(5, 2)] == 3 and ex15[(13, 2)] == 3 and ex15[(7, 3)] == 2 and ex15[(19, 3)] == 3 and ex15[(2, 3)] == 1 and ex15[(3, 3)] == 1
ex15b = {}
for (pp, q) in [(3, 2), (5, 2), (7, 3), (5, 3), (3, 3), (5, 5), (2, 2), (2, 3), (7, 2), (11, 5), (7, 7)]:
    k = len(orbits_cyclic(pp * pp, q))
    expect = 2 if (pp * (pp - 1)) % q == 0 and not (pp == 2 and q != 2) else 1
    if pp == 2:
        expect = 2 if q == 2 else 1
    assert k == expect, (pp, q, k)
    assert distinct_invariants([cyc(pp * pp, o[0], q) for o in orbits_cyclic(pp * pp, q)]) == k
    ex15b[(pp, q)] = k
done("x.grp.products.semidirect-isomorphism-criterion.15", f"C_p x| C_(q^2): {ex15}; C_(p^2) x| C_q: {ex15b}")
# x.17: N x| H -> Hol(N), on C_7 x|_2 C_3: (x, j) -> the map y -> 2^j y + x
G = G2
as_map = lambda g: tuple((pow(2, g[1], 7) * y + g[0]) % 7 for y in range(7))
assert len({as_map(g) for g in G.els}) == 21
assert all(as_map(G.mul(a, b)) == tuple(as_map(a)[as_map(b)[y]] for y in range(7)) for a in G.els for b in G.els)
done("x.grp.products.semidirect-isomorphism-criterion.17", "C_7 x|_2 C_3 embeds in the affine maps of Z/7")
# x.18: D_4 x| C_2 with C_2 acting as conjugation by s and by r
Ds = semidirect(D4, C2, lambda h, n: D4.conj(SREF, n) if h else n)
Dr = semidirect(D4, C2, lambda h, n: D4.conj(R4, n) if h else n)
DD = direct(D4, C2)
assert is_iso(Ds, DD, lambda g: (D4.mul(g[0], SREF if g[1] else D4.e), g[1]))
assert DD.involutions() == 11 and Ds.involutions() == 11 and Dr.involutions() == 7
assert Dr.stats() == P.stats()
done("x.grp.products.semidirect-isomorphism-criterion.18", "D_4 x| C_2: 11 involutions for conjugation by s, 7 for conjugation by r")
# x.19: N-hat has a normal complement iff the action is conjugation by a homomorphism (instances)
def has_normal_complement(G, N, H):
    """Search the complements {(d(h), h)} of the base that centralise it (H cyclic or small)."""
    base = [(n, H.e) for n in N.els]
    cands = {h: [n for n in N.els if all(G.mul((n, h), b) == G.mul(b, (n, h)) for b in base)] for h in H.els}
    for choice in product(*[cands[h] for h in H.els]):
        K = {(choice[i], h) for i, h in enumerate(H.els)}
        if all(G.mul(a, b) in K for a in K for b in K):
            return True
    return False
assert has_normal_complement(A, S3, C2) and has_normal_complement(Ds, D4, C2)
assert not has_normal_complement(P, Q8, C2) and not has_normal_complement(Dr, D4, C2)
assert not has_normal_complement(cyc(7, 2, 3), Z(7), Z(3)) and has_normal_complement(cyc(7, 1, 3), Z(7), Z(3))
done("x.grp.products.semidirect-isomorphism-criterion.19", "normal complements of the base in six products")
# x.20: the number of classes of subgroups of order q in GL_2(F_p), q odd dividing p - 1, is (q + 3)/2
lvl4 = {}
for (pp, q) in [(7, 3), (13, 3), (11, 5)]:
    lvl4[(pp, q)] = len(classes_of_subgroups_of_order(pp, q))
    assert lvl4[(pp, q)] == (q + 3) // 2
for (pp, q) in [(5, 3), (11, 3), (3, 2), (5, 2), (7, 2), (13, 7), (3, 3), (5, 5)]:
    k = len(classes_of_subgroups_of_order(pp, q))
    if q == 2:
        assert k == 2
    else:
        assert k == 1          # q divides p + 1 (and q = 7 divides 13 + 1), or q = p
done("x.grp.products.semidirect-isomorphism-criterion.20", f"(q + 3)/2 classes for {lvl4}; one class when q divides p + 1 or q = p")
print("all checks passed")
