"""Checks of the concrete claims in 11-classes-and-subgroups.md.

Run from the cluster directory: python3 checks/classes_and_subgroups.py
Needs sympy (pip install sympy). Points are numbered from 1 in the lesson and from 0 in sympy;
the helper P below takes the lesson's 1-based cycles.

Every group is handled in the lesson's convention: the product gh means "apply h first, then g".
sympy's a * b applies a first, so the product of perm_group below is h * g.
"""
from fractions import Fraction
from itertools import combinations, product

from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import AlternatingGroup, SymmetricGroup


def done(unit, note=""):
    print("ok", unit + (f" ({note})" if note else ""))


class Grp:
    """A finite group given by its list of elements, a product and an inverse (lesson convention)."""

    def __init__(self, elts, mul, inv, e):
        self.elts, self.mul, self.inv, self.e = list(elts), mul, inv, e

    def __len__(self):
        return len(self.elts)

    def conj(self, g, x):  # g x g^{-1}
        return self.mul(self.mul(g, x), self.inv(g))

    def cl(self, x, by=None):
        """The class of x under conjugation by the elements of `by` (default: the whole group)."""
        return frozenset(self.conj(g, x) for g in (self.elts if by is None else by))

    def classes(self, within=None):
        """The classes of the subgroup `within` (default: the whole group), as sets of elements."""
        elts = self.elts if within is None else list(within)
        seen, out = set(), []
        for x in elts:
            if x not in seen:
                c = self.cl(x, elts)
                seen |= c
                out.append(c)
        return out

    def k(self, within=None):
        return len(self.classes(within))

    def centraliser(self, x, within=None):
        return [g for g in (self.elts if within is None else within) if self.mul(g, x) == self.mul(x, g)]

    def centre(self):
        return [z for z in self.elts if all(self.mul(z, g) == self.mul(g, z) for g in self.elts)]

    def order(self, x):
        n, y = 1, x
        while y != self.e:
            y, n = self.mul(y, x), n + 1
        return n

    def class_sizes(self, within=None):
        return sorted(len(c) for c in self.classes(within))

    def is_subgroup(self, s):
        s = set(s)
        return self.e in s and all(self.mul(a, b) in s for a in s for b in s)

    def is_normal(self, s):
        s = set(s)
        return self.is_subgroup(s) and all(self.conj(g, n) in s for g in self.elts for n in s)

    def product_set(self, a, b):
        return frozenset(self.mul(x, y) for x in a for y in b)

    def pieces(self, x, n):
        """The N-classes into which the G-class of x breaks, N given as a set of elements."""
        return {self.cl(y, n) for y in self.cl(x)}


def perm_group(gens, n):
    elts = list(PermutationGroup(gens).generate()) if gens else [Permutation([], size=n)]
    return Grp(elts, lambda g, h: h * g, lambda g: g ** -1, Permutation([], size=n))


def P(cycles, n):
    return Permutation([[i - 1 for i in c] for c in cycles], size=n)


def sym(n):
    return perm_group(list(SymmetricGroup(n).generators), n)


def alt_elements(G):
    return [g for g in G.elts if g.is_even]


def dihedral(n):
    """D_n of order 2n on the corners 1..n: r = (1 2 ... n), s fixes corner 1, s r s = r^{-1}."""
    r = P([list(range(1, n + 1))], n)
    s = Permutation([(-i) % n for i in range(n)], size=n)
    return perm_group([r, s], n), r, s


def power(G, x, k):
    y = G.e
    for _ in range(k % G.order(x)):
        y = G.mul(y, x)
    return y


def affine(p, mult):
    """The maps t -> a t + b of F_p with a in the subgroup `mult` of F_p^*; (a, b)(c, d) = (ac, ad + b)."""
    elts = [(a, b) for a in mult for b in range(p)]
    mul = lambda g, h: ((g[0] * h[0]) % p, (g[0] * h[1] + g[1]) % p)
    inv = lambda g: (pow(g[0], -1, p), (-pow(g[0], -1, p) * g[1]) % p)
    return Grp(elts, mul, inv, (1, 0))


def inverting(m, rank):
    """(C_m)^rank x| C_2, the generator of C_2 inverting; elements (v, e), (v, e)(w, f) = (v + (-1)^e w, e + f)."""
    vs = list(product(range(m), repeat=rank))
    elts = [(v, e) for v in vs for e in (0, 1)]
    def mul(g, h):
        sgn = -1 if g[1] else 1
        return (tuple((a + sgn * b) % m for a, b in zip(g[0], h[0])), (g[1] + h[1]) % 2)
    def inv(g):
        return next(h for h in elts if mul(g, h) == ((0,) * rank, 0))
    return Grp(elts, mul, inv, ((0,) * rank, 0))


def direct(G, H):
    elts = [(a, b) for a in G.elts for b in H.elts]
    return Grp(elts, lambda x, y: (G.mul(x[0], y[0]), H.mul(x[1], y[1])),
               lambda x: (G.inv(x[0]), H.inv(x[1])), (G.e, H.e))


def cyclic(n):
    return Grp(list(range(n)), lambda a, b: (a + b) % n, lambda a: (-a) % n, 0)


def klein():
    elts = [(a, b) for a in (0, 1) for b in (0, 1)]
    return Grp(elts, lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2), lambda x: x, (0, 0))


def q8():
    i = P([[1, 2, 3, 4], [5, 6, 7, 8]], 8)
    j = P([[1, 5, 3, 7], [2, 8, 4, 6]], 8)
    G = perm_group([i, j], 8)
    assert len(G) == 8 and G.order(i) == 4 and G.order(j) == 4 and G.mul(i, j) != G.mul(j, i)
    return G, i, j


def unions_with_dividing_size(G):
    """Unions of classes that contain e and whose size divides |G|."""
    others = [c for c in G.classes() if G.e not in c]
    out = []
    for kk in range(len(others) + 1):
        for pick in combinations(others, kk):
            u = frozenset([G.e]).union(*pick)
            if len(G) % len(u) == 0:
                out.append(u)
    return out


def unit_fraction_solutions(q, k, lo=1):
    """All non-decreasing (m_1, ..., m_k) with every m_i >= lo and 1/m_1 + ... + 1/m_k = q."""
    if k == 1:
        return [(q.denominator,)] if q.numerator == 1 and q.denominator >= lo else []
    out, m = [], lo
    while Fraction(k, m) >= q:          # the smallest term 1/m is at least q/k
        if Fraction(1, m) < q:          # the other k - 1 terms are positive
            out += [(m,) + rest for rest in unit_fraction_solutions(q - Fraction(1, m), k - 1, m)]
        m += 1
    return out


def centraliser_tuple(G):
    """The centraliser orders of one element of each class, sorted."""
    return tuple(sorted(len(G.centraliser(next(iter(c)))) for c in G.classes()))


S3, S4, S5 = sym(3), sym(4), sym(5)
A3, A4, A5 = alt_elements(S3), alt_elements(S4), alt_elements(S5)
V4 = [P([], 4), P([[1, 2], [3, 4]], 4), P([[1, 3], [2, 4]], 4), P([[1, 4], [2, 3]], 4)]
D4, r4, s4 = dihedral(4)
D5, r5, s5 = dihedral(5)
D6, r6, s6 = dihedral(6)
Q8, qi, qj = q8()

# --- grp.actions.pair-a4-in-s4-and-v4-in-a4 ------------------------------------------
assert len(A4) == 12 and S4.is_normal(A4) and S4.is_normal(V4)
x, y = P([[1, 2], [3, 4]], 4), P([[1, 2, 3]], 4)
assert S4.cl(x) == frozenset(V4[1:]) and len(S4.cl(y)) == 8
assert S4.conj(P([[1, 2, 3]], 4), x) == P([[2, 3], [1, 4]], 4)
assert S4.conj(P([[1, 3, 2]], 4), x) == P([[3, 1], [2, 4]], 4)
assert [S4.conj(g, y) for g in V4] == [y, P([[2, 1, 4]], 4), P([[3, 4, 1]], 4), P([[4, 3, 2]], 4)]
assert S4.cl(x, A4) == S4.cl(x)                                     # stays one class of A_4
assert sorted(len(c) for c in S4.pieces(y, A4)) == [4, 4]          # splits into two of four
assert S4.cl(y, A4) == frozenset({y, P([[1, 4, 2]], 4), P([[1, 3, 4]], 4), P([[2, 4, 3]], 4)})
assert S4.cl(y, A4) != S4.cl(S4.inv(y), A4)
assert frozenset(S4.inv(z) for z in S4.cl(y, A4)) == S4.cl(S4.inv(y), A4)
assert P([[1, 2]], 4) in S4.centraliser(x) and not P([[1, 2]], 4).is_even
assert set(S4.centraliser(y)) == {P([], 4), y, S4.inv(y)} and all(g.is_even for g in S4.centraliser(y))
assert len(S4.centraliser(x)) == 8 and len(S4.centraliser(x, A4)) == 4
assert len(S4.centraliser(y)) == 3 and len(S4.centraliser(y, A4)) == 3
# Case 2: V_4 in A_4, index 3
assert A4 and all(S4.conj(g, v) in V4 for g in A4 for v in V4)
assert S4.cl(x, A4) == frozenset(V4[1:]) and len(S4.pieces(x, V4) & {S4.cl(x, V4)}) == 1
assert sorted(len(c) for c in {S4.cl(z, A4) for z in V4[1:]}) == [3]
assert all(len(S4.cl(v, V4)) == 1 for v in V4)                     # V_4 is abelian
assert set(S4.centraliser(x, A4)) == set(V4)                   # nothing in A_4 outside V_4 commutes
done("grp.actions.pair-a4-in-s4-and-v4-in-a4")

# --- grp.actions.class-splitting-in-normal-subgroup (instances) ------------------------
def check_splitting(G, N, x):
    pcs = G.pieces(x, N)
    assert len({len(c) for c in pcs}) == 1                            # all of one size
    NC = G.product_set(N, G.centraliser(x))
    assert G.is_subgroup(NC) and len(G) % len(NC) == 0
    assert len(pcs) == len(G) // len(NC)                               # [G : N C_G(x)] pieces
    stab = [g for g in G.elts if frozenset(G.conj(g, z) for z in G.cl(x, N)) == G.cl(x, N)]
    assert frozenset(stab) == NC                                       # the stabiliser of the piece
    return len(pcs)

instances = 0
for G, N in ((S4, A4), (S4, V4), (perm_group([P([[1, 2, 3]], 4), P([[1, 2], [3, 4]], 4)], 4), V4),
             (D6, [power(D6, r6, k) for k in (0, 2, 4)]), (D6, [power(D6, r6, k) for k in range(6)]),
             (S5, A5)):
    for x in set(N):
        check_splitting(G, N, x)
        instances += 1
done("grp.actions.class-splitting-in-normal-subgroup", f"instances only: {instances} pairs (G, N, x)")

# --- grp.actions.class-in-normal-subgroup-of-prime-index (instances) -------------------
def check_prime_index(G, H, p):
    assert len(G) == p * len(H) and G.is_normal(H)
    for x in set(H):
        outside = any(g not in set(H) for g in G.centraliser(x))
        if outside:
            assert G.cl(x, H) == G.cl(x)
            assert len(G.centraliser(x)) == p * len(G.centraliser(x, H))
        else:
            pcs = G.pieces(x, H)
            assert len(pcs) == p and len({len(c) for c in pcs}) == 1
            assert len(G.cl(x)) == p * len(G.cl(x, H))

check_prime_index(S4, A4, 2)
check_prime_index(perm_group([P([[1, 2, 3]], 4), P([[1, 2], [3, 4]], 4)], 4), V4, 3)
check_prime_index(S5, A5, 2)
check_prime_index(D5, [power(D5, r5, k) for k in range(5)], 2)
check_prime_index(D6, [power(D6, r6, k) for k in range(6)], 2)
check_prime_index(Q8, [power(Q8, qi, k) for k in range(4)], 2)
F55 = affine(11, [1, 3, 9, 5, 4])
check_prime_index(F55, [(1, b) for b in range(11)], 5)
done("grp.actions.class-in-normal-subgroup-of-prime-index", "instances only: S4/A4, A4/V4, S5/A5, D5, D6, Q8, order 55")

# --- grp.actions.complement-of-index-two-is-one-class (instances) ----------------------
def check_complement(G, H):
    H = set(H)
    hyp = all(set(G.centraliser(h)) <= H for h in H if h != G.e)
    outside = [g for g in G.elts if g not in H]
    one_class = G.cl(outside[0]) == frozenset(outside)
    assert hyp == one_class
    if hyp:
        assert all(len(G.centraliser(a)) == 2 and G.order(a) == 2 for a in outside)
        assert all(G.conj(a, h) == G.inv(h) for a in outside for h in H)
        assert all(G.mul(a, b) == G.mul(b, a) for a in H for b in H) and len(H) % 2 == 1
    return hyp

assert check_complement(S3, A3)
assert check_complement(D5, [power(D5, r5, k) for k in range(5)])
assert not check_complement(D4, [power(D4, r4, k) for k in range(4)])
assert not check_complement(D6, [power(D6, r6, k) for k in range(6)])
assert not check_complement(cyclic(4), [0, 2])
C3C3 = inverting(3, 2)
assert len(C3C3) == 18 and check_complement(C3C3, [g for g in C3C3.elts if g[1] == 0])
D7 = dihedral(7)[0]
assert check_complement(D7, [g for g in D7.elts if g.is_even])
done("grp.actions.complement-of-index-two-is-one-class", "instances only: S3, D5, D7, order 18; fails for D4, D6, C4")

# --- grp.actions.self-inverse-classes (instances) --------------------------------------
def self_inverse_classes(G):
    return [c for c in G.classes() if frozenset(G.inv(z) for z in c) == c]

for G in (cyclic(3), cyclic(5), cyclic(9), affine(7, [1, 2, 4]), inverting(3, 1)):
    odd = len(G) % 2 == 1
    sic = self_inverse_classes(G)
    if odd:
        assert sic == [frozenset([G.e])]
        assert G.k() % 2 == 1
    else:
        assert len(sic) >= 2
for G in (S3, D4, D5, Q8, S4, cyclic(4)):
    assert len(self_inverse_classes(G)) >= 2
done("grp.actions.self-inverse-classes", "instances only: odd orders 3, 5, 9, 21; even orders 4, 6, 8, 10, 24")

# --- grp.actions.few-classes -----------------------------------------------------------
assert unit_fraction_solutions(Fraction(1), 1) == [(1,)]
assert unit_fraction_solutions(Fraction(1), 2) == [(2, 2)]
assert unit_fraction_solutions(Fraction(1), 3) == [(2, 3, 6), (2, 4, 4), (3, 3, 3)]
assert centraliser_tuple(cyclic(2)) == (2, 2)
assert centraliser_tuple(cyclic(3)) == (3, 3, 3) and centraliser_tuple(S3) == (2, 3, 6)
assert S3.class_sizes() == [1, 2, 3]
# 4 = 1 + 1 + 2 is the only candidate of order 4, and neither group of order 4 has it
assert cyclic(4).class_sizes() == [1, 1, 1, 1] and klein().class_sizes() == [1, 1, 1, 1]
# the faithful action of a group of order 6 with classes 1, 2, 3 on its class of size 3
K3 = [c for c in S3.classes() if len(c) == 3][0]
kernel = [g for g in S3.elts if all(S3.conj(g, t) == t for t in K3)]
assert kernel == [S3.e] and all(S3.order(t) == 2 for t in K3)
done("grp.actions.few-classes")

# --- grp.actions.eg-unit-fraction-solutions --------------------------------------------
counts = {k: len(unit_fraction_solutions(Fraction(1), k)) for k in range(1, 6)}
assert counts == {1: 1, 2: 1, 3: 3, 4: 14, 5: 147}
largest = {k: max(max(s) for s in unit_fraction_solutions(Fraction(1), k)) for k in range(1, 6)}
assert largest == {1: 1, 2: 2, 3: 6, 4: 42, 5: 1806}
assert all(largest[k + 1] == largest[k] * (largest[k] + 1) for k in range(1, 5))
sols4 = unit_fraction_solutions(Fraction(1), 4)
assert sols4 == [(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12), (2, 4, 5, 20),
                 (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12), (3, 3, 6, 6),
                 (3, 4, 4, 6), (4, 4, 4, 4)]
done("grp.actions.eg-unit-fraction-solutions")

# --- grp.actions.unit-fraction-equation-finite (instances of the bound in Proof A) ------
for k in range(2, 6):
    for s in unit_fraction_solutions(Fraction(1), k):
        assert min(s) <= k
done("grp.actions.unit-fraction-equation-finite", "instances only: smallest denominator at most k, k = 2..5")

# --- grp.actions.commuting-probability-bound (instances) -------------------------------
def commuting_ratio(G):
    return Fraction(G.k(), len(G))

for G in (S3, D4, Q8, D5, D6, S4, direct(D4, cyclic(2)), direct(S3, cyclic(3)), affine(5, [1, 2, 3, 4])):
    Z = G.centre()
    assert len(Z) < len(G)
    assert commuting_ratio(G) <= Fraction(5, 8)
    assert (commuting_ratio(G) == Fraction(5, 8)) == (len(G) == 4 * len(Z))
    assert G.k() <= Fraction(len(G) + len(Z), 2)
assert commuting_ratio(S3) == Fraction(1, 2) and commuting_ratio(D4) == commuting_ratio(Q8) == Fraction(5, 8)
done("grp.actions.commuting-probability-bound", "instances only: nine non-abelian groups")

# --- grp.actions.eg-splitting-in-dihedral ----------------------------------------------
for n in range(3, 11):
    Dn, r, s = dihedral(n)
    R = [power(Dn, r, j) for j in range(n)]
    for j in range(1, n):
        x = power(Dn, r, j)
        assert Dn.cl(x) == frozenset({x, power(Dn, r, -j)})
        commutes_outside = any(g not in set(R) for g in Dn.centraliser(x))
        assert commutes_outside == (2 * j % n == 0)
        assert len(Dn.pieces(x, R)) == (1 if 2 * j % n == 0 else 2)
done("grp.actions.eg-splitting-in-dihedral", "instances only: n = 3..10")

# --- grp.actions.eg-commuting-probability-examples -------------------------------------
assert len(D4.centre()) == 2 and D4.k() == 5 and Q8.k() == 5 and len(Q8.centre()) == 2
assert S3.k() == 3 and len(S3.centre()) == 1
D4C2 = direct(D4, cyclic(2))
assert len(D4C2) == 16 and len(D4C2.centre()) == 4 and D4C2.k() == 10
assert D5.k() == 4 and len(D5.centre()) == 1
done("grp.actions.eg-commuting-probability-examples")

# --- grp.actions.false-conjugate-in-group-conjugate-in-subgroup ------------------------
a, b = P([[1, 2, 3]], 3), P([[1, 3, 2]], 3)
assert b in S3.cl(a) and S3.cl(a, A3) == frozenset({a}) and set(A3) == {S3.e, a, b}
assert all(g in A3 for g in S3.centraliser(a))
done("grp.actions.false-conjugate-in-group-conjugate-in-subgroup")

# --- grp.actions.false-splitting-is-all-or-nothing -------------------------------------
N = [power(D6, r6, k) for k in (0, 2, 4)]
x = power(D6, r6, 2)
assert D6.is_normal(N) and len(D6) // len(N) == 4
assert D6.cl(x) == frozenset({x, power(D6, r6, 4)})
assert len(D6.pieces(x, N)) == 2
assert len(D6.product_set(N, D6.centraliser(x))) == 6 and set(D6.centraliser(x)) == {
    power(D6, r6, k) for k in range(6)}
done("grp.actions.false-splitting-is-all-or-nothing")

# --- grp.actions.false-conjugate-to-inverse-forces-order-two ---------------------------
t = P([[1, 2]], 3)
assert S3.conj(t, a) == S3.inv(a) and S3.order(a) == 3 and S3.mul(t, t) == S3.e
assert S3.mul(t, t) in S3.centraliser(a) and t not in S3.centraliser(a)
done("grp.actions.false-conjugate-to-inverse-forces-order-two")

# --- grp.actions.false-subgroup-has-no-more-classes ------------------------------------
C5 = [power(D5, r5, k) for k in range(5)]
assert D5.k() == 4 and D5.k(C5) == 5 and D5.class_sizes() == [1, 2, 2, 5]
assert S3.k() == 3 and D4.k() == 5 and Q8.k() == 5
done("grp.actions.false-subgroup-has-no-more-classes")

# --- grp.actions.false-any-sum-of-divisors-is-a-class-equation -------------------------
assert cyclic(4).class_sizes() != [1, 1, 2] and klein().class_sizes() != [1, 1, 2]
for G in (cyclic(6), S3):
    assert G.class_sizes() != [1, 1, 2, 2]
assert all(d in (1, 2, 4) for d in (1, 1, 2)) and all(d in (1, 2, 3, 6) for d in (1, 1, 2, 2))
done("grp.actions.false-any-sum-of-divisors-is-a-class-equation", "instances only: C4, V4, C6, S3")

# --- grp.actions.false-every-group-has-non-trivial-centre ------------------------------
assert S3.class_sizes() == [1, 2, 3] and len(S3.centre()) == 1
done("grp.actions.false-every-group-has-non-trivial-centre")

# --- grp.actions.false-equal-centraliser-orders-conjugate ------------------------------
assert len(D4.centraliser(r4)) == 4 and len(D4.centraliser(s4)) == 4 and s4 not in D4.cl(r4)
assert r4 not in D4.centre() and s4 not in D4.centre()
assert len(Q8.centraliser(qi)) == 4 and len(Q8.centraliser(qj)) == 4 and qj not in Q8.cl(qi)
assert sorted(len(S3.centraliser(next(iter(c)))) for c in S3.classes()) == [2, 3, 6]
done("grp.actions.false-equal-centraliser-orders-conjugate")

# --- grp.actions.false-complement-one-class-for-infinite-groups ------------------------
# a finite shadow of the infinite dihedral group: in D_n with n even, reflections r^k s form
# two classes by the parity of k, since r^j (r^k s) r^{-j} = r^{k + 2j} s and s (r^k s) s = r^{-k} s
for n in (4, 6, 8, 10):
    Dn, r, s = dihedral(n)
    for k in range(n):
        for j in range(n):
            assert Dn.conj(power(Dn, r, j), Dn.mul(power(Dn, r, k), s)) == Dn.mul(power(Dn, r, k + 2 * j), s)
        assert Dn.conj(s, Dn.mul(power(Dn, r, k), s)) == Dn.mul(power(Dn, r, -k), s)
done("grp.actions.false-complement-one-class-for-infinite-groups", "the two identities, in D_n for n = 4..10")

# --- Exercise 1 ------------------------------------------------------------------------
R4 = [power(D4, r4, k) for k in range(4)]
K4 = [D4.e, power(D4, r4, 2), s4, D4.mul(power(D4, r4, 2), s4)]
assert D4.is_normal(R4) and D4.is_normal(K4)
assert D4.class_sizes() == [1, 1, 2, 2, 2]
assert len(D4.pieces(r4, R4)) == 2 and len(D4.pieces(power(D4, r4, 2), R4)) == 1
assert len(D4.pieces(s4, K4)) == 2 and len(D4.pieces(power(D4, r4, 2), K4)) == 1
assert set(D4.centraliser(r4)) == set(R4) and set(D4.centraliser(s4)) == set(K4)
assert D4.k(R4) == 4 and D4.k(K4) == 4
done("x.grp.actions.classes-and-subgroups.01")

# --- Exercise 4 ------------------------------------------------------------------------
reps = {"(1 2)(3 4)": P([[1, 2], [3, 4]], 5), "(1 2 3)": P([[1, 2, 3]], 5), "(1 2 3 4 5)": P([[1, 2, 3, 4, 5]], 5)}
sizes = {k: len(S5.cl(v)) for k, v in reps.items()}
assert sizes == {"(1 2)(3 4)": 15, "(1 2 3)": 20, "(1 2 3 4 5)": 24}
assert P([[1, 2]], 5) in S5.centraliser(reps["(1 2)(3 4)"]) and P([[4, 5]], 5) in S5.centraliser(reps["(1 2 3)"])
c5 = S5.centraliser(reps["(1 2 3 4 5)"])
assert len(c5) == 5 and all(g.is_even for g in c5)
assert sorted(len(c) for c in S5.pieces(reps["(1 2 3 4 5)"], A5)) == [12, 12]
assert S5.class_sizes(A5) == [1, 12, 12, 15, 20]
assert S5.cl(P([[1, 3, 5, 2, 4]], 5), A5) != S5.cl(reps["(1 2 3 4 5)"], A5)
assert P([[1, 3, 5, 2, 4]], 5) == S5.mul(reps["(1 2 3 4 5)"], reps["(1 2 3 4 5)"])
assert S5.conj(P([[2, 3, 5, 4]], 5), reps["(1 2 3 4 5)"]) == P([[1, 3, 5, 2, 4]], 5)
assert not P([[2, 3, 5, 4]], 5).is_even
done("x.grp.actions.classes-and-subgroups.04")

# --- Exercise 2 ------------------------------------------------------------------------
assert len(D4C2.centre()) == 4 and commuting_ratio(D4C2) == Fraction(5, 8)
done("x.grp.actions.classes-and-subgroups.02", "the witness D4 x C2 to (b) only; (a) is argued, not checked")

# --- Exercise 5 ------------------------------------------------------------------------
C4 = cyclic(4)
assert C4.cl(1) == frozenset({1}) and not C4.is_subgroup({0, 1}) and 4 % 2 == 0
for n in (1, 2, 3):
    G = cyclic(n)
    assert all(G.is_subgroup(u) for u in unions_with_dividing_size(G)) if n > 1 else True
refl = [D6.mul(power(D6, r6, k), s6) for k in (0, 2, 4)]
U = frozenset([D6.e] + refl)
assert D6.cl(s6) == frozenset(refl) and len(U) == 4 and 12 % 4 == 0 and not D6.is_subgroup(U)
assert D6.mul(s6, refl[1]) == power(D6, r6, -2)
# (b): every union of classes that is a subgroup is normal, checked in S4, D4, D6
for G in (S4, D4, D6):
    cls = G.classes()
    for kk in range(len(cls) + 1):
        for pick in combinations(cls, kk):
            u = frozenset().union(*pick) if pick else frozenset()
            if u and G.is_subgroup(u):
                assert G.is_normal(u)
done("x.grp.actions.classes-and-subgroups.05")

# --- Exercise 6 ------------------------------------------------------------------------
assert C4.cl(1) == frozenset({1}) and C4.inv(1) == 3
assert self_inverse_classes(C4) == [frozenset({0}), frozenset({2})]
done("x.grp.actions.classes-and-subgroups.06", "the witness C4 to (b) only; (a) is argued, not checked")

# --- Exercise 9 ------------------------------------------------------------------------
assert S3.k() == 3 and centraliser_tuple(S3) == (2, 3, 6) and len(S3) == 6 > 3
done("x.grp.actions.classes-and-subgroups.09")

# --- Exercise 10 -----------------------------------------------------------------------
assert len(F55) == 55 and sorted({pow(a, 5, 11) for a in (1, 3, 9, 5, 4)}) == [1]
T = [(1, b) for b in range(11)]
assert F55.is_normal(T)
x = (1, 1)
assert len(F55.cl(x)) == 5 and len(F55.pieces(x, T)) == 5
assert F55.cl(x) == frozenset({(1, 1), (1, 3), (1, 9), (1, 5), (1, 4)})
assert all(F55.conj(g, x) == (1, g[0]) for g in F55.elts)
assert [g for g in F55.elts if F55.mul(g, x) == F55.mul(x, g)] == [g for g in F55.elts if g[0] == 1]
done("x.grp.actions.classes-and-subgroups.10")

# --- Exercise 14 -----------------------------------------------------------------------
H18 = [g for g in C3C3.elts if g[1] == 0]
outside = [g for g in C3C3.elts if g[1] == 1]
assert C3C3.cl(outside[0]) == frozenset(outside) and len(outside) == 9
assert all(C3C3.order(h) in (1, 3) for h in H18)         # no element of order 9: not cyclic
assert C3C3.k() == 6 and C3C3.class_sizes() == [1, 2, 2, 2, 2, 9]
# "Where else": C_2 with H = {e} already qualifies; S_3 with H = A_3 is the smallest with H cyclic and non-trivial
assert check_complement(cyclic(2), [0]) and check_complement(S3, A3)
done("x.grp.actions.classes-and-subgroups.14", "the example and the remark; that no smaller group will do is argued")

# --- Exercise 13 (instances of the isomorphism in "The two directions together") --------
# for D_n (n odd) with H the rotations and a = s: (h, t^eps) -> h a^eps from (C_n x| <t>) onto D_n
for n in (3, 5, 7):
    Dn, r, s = dihedral(n)
    H = [power(Dn, r, j) for j in range(n)]
    assert check_complement(Dn, H)
    SD = inverting(n, 1)
    phi = {g: Dn.mul(power(Dn, r, g[0][0]), s if g[1] else Dn.e) for g in SD.elts}
    assert len(set(phi.values())) == 2 * n                                   # bijective
    assert all(phi[SD.mul(g, h)] == Dn.mul(phi[g], phi[h]) for g in SD.elts for h in SD.elts)
done("x.grp.actions.classes-and-subgroups.13", "instances only: the isomorphism for D3, D5, D7")

# --- Exercise 11 -----------------------------------------------------------------------
for G in (cyclic(3), cyclic(9), affine(7, [1, 2, 4]), affine(13, [1, 3, 9]), inverting(3, 1)):
    if len(G) % 2:
        assert G.k() % 2 == 1
assert affine(7, [1, 2, 4]).k() == 5 and affine(13, [1, 3, 9]).k() == 7
assert S3.k() == 3
done("x.grp.actions.classes-and-subgroups.11", "the witness S3 to (b); (a) on instances only")

# --- Exercise 12 -----------------------------------------------------------------------
# k(G) >= k(G/N) + 1 for N non-trivial normal: instances by counting the classes of G that meet each coset
def quotient_classes(G, N):
    N = frozenset(N)
    cosets = {frozenset(G.mul(g, n) for n in N) for g in G.elts}
    conj = lambda g, C: frozenset(G.conj(g, z) for z in C)
    seen, out = set(), 0
    for C in cosets:
        if C not in seen:
            orb = {conj(g, C) for g in G.elts}
            seen |= orb
            out += 1
    return out

for G, N in ((S4, A4), (S4, V4), (D4, [D4.e, power(D4, r4, 2)]), (D6, [power(D6, r6, k) for k in (0, 3)])):
    assert G.k() >= quotient_classes(G, N) + 1
done("x.grp.actions.classes-and-subgroups.12", "instances only")

# --- Exercise 15 -----------------------------------------------------------------------
for G, H in ((S4, A4), (D4, R4), (D5, C5), (Q8, [power(Q8, qi, k) for k in range(4)]), (S5, A5),
             (D6, [power(D6, r6, k) for k in range(6)]), (C3C3, H18)):
    assert Fraction(G.k(H), 2) <= G.k() <= 2 * G.k(H)
assert cyclic(2).k() == 2 * 1
done("x.grp.actions.classes-and-subgroups.15", "instances only")

# --- Exercise 3 ------------------------------------------------------------------------
x = P([[1, 2], [3, 4]], 4)
CS = S4.centraliser(x)
assert len(CS) == 8 and set(V4) <= set(CS) and len(S4.product_set(V4, CS)) == 8
assert len(S4.pieces(x, V4)) == 3 and len(S4.cl(x)) == 3
y = P([[1, 2, 3]], 4)
assert len(S4.pieces(y, A4)) == 2 and len(S4.product_set(A4, S4.centraliser(y))) == 12
assert set(S4.centraliser(y)) <= set(A4) and len(S4.centraliser(y)) == 3
done("x.grp.actions.classes-and-subgroups.03")

# --- Exercise 16 -----------------------------------------------------------------------
cands = [s for s in sols4 if all(s[-1] % m == 0 for m in s)]
assert cands == [(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 12, 12), (2, 4, 5, 20), (2, 4, 6, 12),
                 (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12), (3, 3, 6, 6), (4, 4, 4, 4)]
# the rule: the multiplicity z of n is |Z(G)|; z divides every entry; a non-central entry is at least 2z;
# n / z is not prime
def passes_centre_tests(s):
    n = s[-1]
    z = s.count(n)
    if z == n:
        return True
    others = [m for m in s if m != n]
    if (n // z) in (2, 3, 5, 7, 11, 13) or any(m % z or m < 2 * z for m in others):
        return False
    return True
survivors = [s for s in cands if passes_centre_tests(s)]
assert survivors == [(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 4, 5, 20), (2, 4, 6, 12), (2, 5, 5, 10),
                     (3, 3, 4, 12), (4, 4, 4, 4)]
assert centraliser_tuple(cyclic(4)) == centraliser_tuple(klein()) == (4, 4, 4, 4)
assert centraliser_tuple(D5) == (2, 5, 5, 10)
assert centraliser_tuple(perm_group([P([[1, 2, 3]], 4), P([[1, 2], [3, 4]], 4)], 4)) == (3, 3, 4, 12)
# the class sizes behind each surviving candidate with trivial centre
for s, sz in (((2, 3, 7, 42), [1, 6, 14, 21]), ((2, 3, 8, 24), [1, 3, 8, 12]), ((2, 3, 9, 18), [1, 2, 6, 9]),
              ((2, 4, 5, 20), [1, 4, 5, 10]), ((2, 4, 6, 12), [1, 2, 3, 6])):
    assert sorted(s[-1] // m for m in s) == sz
# the affine groups of orders 20 and 42 have 5 and 7 classes
assert affine(5, [1, 2, 3, 4]).k() == 5 and affine(7, [1, 2, 3, 4, 5, 6]).k() == 7
# order 12, in A_4: four subgroups of order 3, each meeting V_4 in e, and the action on them faithful
A4G = perm_group([P([[1, 2, 3]], 4), P([[1, 2], [3, 4]], 4)], 4)
threes = {frozenset([A4G.e, g, A4G.mul(g, g)]) for g in A4G.elts if A4G.order(g) == 3}
assert len(threes) == 4 and all(Q & set(V4) == {A4G.e} for Q in threes)
assert [g for g in A4G.elts if all(frozenset(A4G.conj(g, z) for z in Q) == Q for Q in threes)] == [A4G.e]
# the remark on five classes: 147 solutions; S_4 and A_5 give two of the candidates
sols5 = unit_fraction_solutions(Fraction(1), 5)
A5G = perm_group(list(AlternatingGroup(5).generators), 5)
assert len(sols5) == 147 and S4.k() == 5 and A5G.k() == 5
assert centraliser_tuple(S4) == (3, 4, 4, 8, 24) and centraliser_tuple(A5G) == (3, 4, 5, 5, 60)
assert all(t in sols5 and all(t[-1] % m == 0 for m in t) for t in ((3, 4, 4, 8, 24), (3, 4, 5, 5, 60)))
done("x.grp.actions.classes-and-subgroups.16", "the arithmetic and the instances; the classification is argued")

# --- Exercise 17 -----------------------------------------------------------------------
for kk in range(1, 6):
    assert largest[kk] <= kk ** (2 ** (kk - 1))
# the recursion of the solution: D_1(b) = b, D_k(b) = max(k b, D_{k-1}(k b^2)) <= (k b)^(2^(k-1))
def D(kk, bb):
    return bb if kk == 1 else max(kk * bb, D(kk - 1, kk * bb * bb))
for kk in range(1, 6):
    for bb in range(1, 6):
        assert D(kk, bb) <= (kk * bb) ** (2 ** (kk - 1))
assert [D(kk, 1) for kk in range(1, 5)] == [1, 2, 18, 4608]
# the remark: the bound is 1, 4, 81, 65536 for k = 1..4; groups of orders 1, 2, 6, 12 with k classes exist
assert [kk ** (2 ** (kk - 1)) for kk in range(1, 5)] == [1, 4, 81, 65536]
assert [(len(G), G.k()) for G in (cyclic(1), cyclic(2), S3, A4G)] == [(1, 1), (2, 2), (6, 3), (12, 4)]
done("x.grp.actions.classes-and-subgroups.17", "the bound against the largest denominators for k = 1..5, and the numbers of the remark")

# --- Exercise 18 -----------------------------------------------------------------------
assert D4.class_sizes() == [1, 1, 2, 2, 2] and Q8.class_sizes() == [1, 1, 2, 2, 2]
assert D5.class_sizes() == [1, 2, 2, 5] and S4.class_sizes() == [1, 3, 6, 6, 8]
for sizes in ([1, 1, 2], [1, 1, 1, 3], [1, 1, 1, 1, 2, 2]):
    n, z = sum(sizes), sizes.count(1)
    assert all(n % d == 0 for d in sizes) and (n // z) == 2
done("x.grp.actions.classes-and-subgroups.18", "the witnesses to (a), (b), (f) and the arithmetic of (c) to (e)")

# --- Exercise 19 (instances) -----------------------------------------------------------
assert direct(S3, cyclic(3)).k() == 9 == S3.k() * 3
assert D4C2.k() == 10 == D4.k() * 2
assert C3C3.k() == 6 and inverting(3, 2).k() != 9 * 2
done("x.grp.actions.classes-and-subgroups.19", "instances only")

# --- Exercise 20 -----------------------------------------------------------------------
transp = [P([[1, 2]], 3), P([[1, 3]], 3), P([[2, 3]], 3)]
assert S3.cl(transp[0]) == frozenset(transp) and S3.class_sizes() == [1, 2, 3] and len(S3.centre()) == 1
done("x.grp.actions.classes-and-subgroups.20")
