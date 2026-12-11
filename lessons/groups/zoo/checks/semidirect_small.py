"""Checks of the concrete claims in 12-small-nonabelian-semidirect-products.md.

Run from the cluster directory: python3 checks/semidirect_small.py
Needs sympy (pip install sympy) for the permutations of seven and five points.

Conventions.
* An affine map x -> c x + d of Z/p is stored as the pair (c, d). Maps compose right to left,
  as in the lesson: affine_mul((c, d), (c2, d2)) is "apply (c2, d2) first, then (c, d)",
  which is x -> c c2 x + (c d2 + d).
* U(a, b, c) is the upper unitriangular 3 x 3 matrix over F_p with a in place (1, 2), b in place
  (2, 3) and c in place (1, 3); it is stored as the triple (a, b, c). The product formula is
  checked against honest matrix multiplication for p = 2, 3, 5, 7.
* Permutations: sympy's p * q applies p first and q second, the opposite of the lesson's
  convention, so `after(g, h)` (the lesson's product g h: h first, then g) is h * g in sympy.
* Statements about every prime p are asserted only for the primes listed beside them. That is a
  check of instances. Theorems about every prime are not marked `script` in the lesson; where a
  unit marked `script` also makes a general claim (the false statement on semidirect products
  with the same factors, the example of H_p against C_p^3, the false statement on exponent p),
  the mark covers only its concrete claims and the general claim is tested at the instances
  named beside it, as the lesson's Check record says.
* Exercise numbers below are those of the lesson file.
"""
from itertools import product
from math import gcd

from sympy.combinatorics import Permutation, PermutationGroup


def done(unit):
    print("ok", unit)


# --------------------------------------------------------------------------- generic tools
class Group:
    def __init__(self, elements, mul):
        self.els = list(elements)
        self.set = set(self.els)
        self.mul = mul
        self.e = next(x for x in self.els if all(mul(x, y) == y for y in self.els))
        self._inv = {x: next(y for y in self.els if mul(x, y) == self.e) for x in self.els}
        assert all(mul(x, y) in self.set for x in self.els for y in self.els)

    def inv(self, x):
        return self._inv[x]

    def order(self, x):
        k, y = 1, x
        while y != self.e:
            y, k = self.mul(y, x), k + 1
        return k

    def power(self, x, n):
        y = self.e
        if n < 0:
            x, n = self.inv(x), -n
        for _ in range(n):
            y = self.mul(y, x)
        return y

    def conj(self, g, x):
        return self.mul(self.mul(g, x), self.inv(g))

    def comm(self, x, y):
        return self.mul(self.mul(x, y), self.mul(self.inv(x), self.inv(y)))

    def order_counts(self):
        out = {}
        for x in self.els:
            k = self.order(x)
            out[k] = out.get(k, 0) + 1
        return out

    def classes(self):
        seen, out = set(), []
        for x in self.els:
            if x not in seen:
                c = frozenset(self.conj(g, x) for g in self.els)
                seen |= c
                out.append(c)
        return out

    def centre(self):
        return frozenset(z for z in self.els if all(self.mul(z, g) == self.mul(g, z) for g in self.els))

    def generated(self, gens):
        h = {self.e}
        frontier = [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in h:
                        h.add(y)
                        new.append(y)
            frontier = new
        return frozenset(h)

    def subgroups(self):
        subs = {self.generated([x]) for x in self.els}
        while True:
            new = {self.generated(list(h | k)) for h in subs for k in subs} - subs
            if not new:
                return subs
            subs |= new

    def is_normal(self, h):
        return all(self.conj(g, x) in h for g in self.els for x in h)

    def derived(self):
        return self.generated([self.comm(x, y) for x in self.els for y in self.els])

    def is_abelian(self):
        return all(self.mul(x, y) == self.mul(y, x) for x in self.els for y in self.els)


def order_profile(g):
    return sorted(g.order_counts().items())


def class_sizes(g):
    return sorted(len(c) for c in g.classes())


def affine_mul(p):
    return lambda f, g: ((f[0] * g[0]) % p, (f[0] * g[1] + f[1]) % p)


def affine_group(p, mults):
    """The maps x -> c x + d of Z/p with c in the set `mults`."""
    return Group([(c, d) for c in mults for d in range(p)], affine_mul(p))


def apply_affine(f, x, p):
    return (f[0] * x + f[1]) % p


def affine_as_perm(f, p):
    return Permutation([apply_affine(f, x, p) for x in range(p)])


def after(*gs):
    """The lesson's product g1 g2 ... gn of permutations: apply gn first and g1 last."""
    out = gs[-1]
    for g in reversed(gs[:-1]):
        out = out * g
    return out


def heis_mul(p):
    return lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + x[0] * y[1]) % p)


def heisenberg(p):
    return Group(list(product(range(p), repeat=3)), heis_mul(p))


def matrix(u):
    a, b, c = u
    return [[1, a, c], [0, 1, b], [0, 0, 1]]


def matmul(x, y, p):
    return [[sum(x[i][k] * y[k][j] for k in range(3)) % p for j in range(3)] for i in range(3)]


def units(p):
    return [c for c in range(1, p)]


def mult_order(c, p):
    k, y = 1, c % p
    while y != 1:
        y, k = (y * c) % p, k + 1
    return k


def cyclic_subgroup_of_units(p, d):
    """The unique subgroup of order d of the units mod p."""
    sub = sorted(c for c in units(p) if pow(c, d, p) == 1)
    assert len(sub) == d
    return sub


def isomorphic_by_map(g1, g2, f):
    """f is a dict from g1.els to g2.els; check it is a bijective homomorphism."""
    assert set(f) == g1.set and set(f.values()) == g2.set and len(set(f.values())) == len(g1.els)
    return all(f[g1.mul(x, y)] == g2.mul(f[x], f[y]) for x in g1.els for y in g1.els)


# --------------------------------------------------------------------------- the three groups
G21 = affine_group(7, [1, 2, 4])
a21, b21 = (1, 1), (2, 0)            # a: x -> x + 1, b: x -> 2x
F20 = affine_group(5, [1, 2, 3, 4])
T5 = frozenset((1, d) for d in range(5))   # the translations of Z/5
H3 = heisenberg(3)

# Dic_5 = C_5 x| C_4 (generators gamma, beta in the lesson), the generator of C_4 inverting C_5: pairs (i, j), (i, j)(k, l) = (i + (-1)^j k, j + l)
DIC5 = Group([(i, j) for i in range(5) for j in range(4)],
             lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 5, (x[1] + y[1]) % 4))

# --- grp.zoo.pair-affine-maps-mod-7-and-mod-5 ------------------------------------------------
# Case 1: x -> x + 1 and x -> 2x generate 21 maps; conjugating the first by the second gives x -> x + 2
gen = G21.generated([a21, b21])
assert len(gen) == 21 and gen == G21.set
AFF7 = affine_group(7, units(7))
assert AFF7.generated([a21, b21]) == G21.set
assert AFF7.conj(b21, a21) == (1, 2)
assert AFF7.inv(b21) == (4, 0)                          # b^-1 is x -> 4x
# every element is x -> c x + d with c in {1, 2, 4}: 3 x 7 = 21 maps, and they are distinct as maps
assert len({tuple(apply_affine(f, x, 7) for x in range(7)) for f in G21.els}) == 21
# Case 2: the 20 maps of Z/5; conjugating x -> x + t by x -> c x gives x -> x + c t
assert len(F20.els) == 20
for c, t in product(range(1, 5), range(5)):
    assert F20.conj((c, 0), (1, t)) == (1, (c * t) % 5)
# conjugating a translation by any element gives a translation; the translations are normal
assert F20.is_normal(T5) and G21.is_normal(frozenset((1, d) for d in range(7)))
# the general conjugation formula f t_t f^-1 = t_{ct}, for all f and t in both groups
for p, grp in ((7, G21), (5, F20)):
    for f in grp.els:
        for t in range(p):
            assert grp.conj(f, (1, t)) == (1, (f[0] * t) % p)
done("grp.zoo.pair-affine-maps-mod-7-and-mod-5")

# --- grp.zoo.c7-c3 -------------------------------------------------------------------------
pa = Permutation([[0, 1, 2, 3, 4, 5, 6]])
pb = Permutation([[1, 2, 4], [3, 6, 5]], size=7)
assert pa == affine_as_perm(a21, 7) and pb == affine_as_perm(b21, 7)
assert Permutation([[1, 2, 4], [5, 3, 6]], size=7) == pb      # the same permutation, written from 5
PG21 = PermutationGroup([pa, pb])
assert PG21.order() == 21 and not PG21.is_abelian
assert {tuple(g.array_form) for g in PG21.generate()} == {tuple(affine_as_perm(f, 7).array_form) for f in G21.els}
assert pa.order() == 7 and pb.order() == 3
assert after(pb, pa, pb ** -1) == pa ** 2
# a^i b^j is x -> 2^j x + i
for i, j in product(range(7), range(3)):
    assert G21.mul(G21.power(a21, i), G21.power(b21, j)) == (pow(2, j, 7), i)
# the multiplications by 2 and 4 are the automorphisms of order 3 of Z/7; 2 has order 3 mod 7
assert mult_order(2, 7) == 3 and sorted(c for c in units(7) if mult_order(c, 7) == 3) == [2, 4]
done("grp.zoo.c7-c3")

# --- grp.zoo.f20 ---------------------------------------------------------------------------
assert len(F20.els) == 20 and not F20.is_abelian()
assert F20.generated([(1, 1), (2, 0)]) == F20.set
assert mult_order(2, 5) == 4
assert affine_as_perm((1, 1), 5) == Permutation([[0, 1, 2, 3, 4]])
assert affine_as_perm((2, 0), 5) == Permutation([[1, 2, 4, 3]], size=5)
# m acts on T by t_s -> t_2s, an automorphism of order 4
assert [F20.conj(F20.power((2, 0), j), (1, 1)) for j in range(4)] == [(1, 1), (1, 2), (1, 4), (1, 3)]
done("grp.zoo.f20")

# --- grp.zoo.heisenberg-p (product formula, inverse; instances p = 2, 3, 5, 7) ---------------
for p in (2, 3, 5, 7):
    m = heis_mul(p)
    for x in product(range(p), repeat=3):
        for y in product(range(p), repeat=3):
            assert matrix(m(x, y)) == matmul(matrix(x), matrix(y), p)
        a, b, c = x
        assert m(x, ((-a) % p, (-b) % p, (-c + a * b) % p)) == (0, 0, 0)
    assert len(heisenberg(p).els) == p ** 3
    # U(a, b, c) -> a is a homomorphism onto F_p with kernel N = {U(0, b, c)}, and N is C_p x C_p
    for x in product(range(p), repeat=3):
        for y in product(range(p), repeat=3):
            assert m(x, y)[0] == (x[0] + y[0]) % p
    Hp = heisenberg(p)
    Np = frozenset((0, b, c) for b in range(p) for c in range(p))
    assert Hp.is_normal(Np)
    assert all(m(x, y) == (0, (x[1] + y[1]) % p, (x[2] + y[2]) % p) for x in Np for y in Np)
    # round 2: <U(1, 0, 0)> = {U(a, 0, 0)} with U(1, 0, 0)^a = U(a, 0, 0); it meets N only in I;
    # U(a, b, c) = U(0, b, c) U(a, 0, 0), so N <U(1, 0, 0)> = H_p; and the conjugation is the shear
    Xp = Hp.generated([(1, 0, 0)])
    assert all(Hp.power((1, 0, 0), a) == (a, 0, 0) for a in range(p))
    assert Xp == frozenset((a, 0, 0) for a in range(p)) and Xp & Np == {(0, 0, 0)}
    assert all(m((0, b, c), (a, 0, 0)) == (a, b, c) for a, b, c in product(range(p), repeat=3))
    assert {m(n, x) for n in Np for x in Xp} == Hp.set
    assert all(Hp.conj((1, 0, 0), (0, b, c)) == (0, b, (c + b) % p) for b, c in product(range(p), repeat=2))
print("instances only (p = 2, 3, 5, 7): grp.zoo.heisenberg-p")

# --- grp.zoo.affine-group-of-fp (instances: every prime p <= 13 and every d dividing p - 1) ---
for p in (2, 3, 5, 7, 11, 13):
    A = affine_group(p, units(p))
    assert len(A.els) == p * (p - 1)
    T = frozenset((1, d) for d in range(p))
    assert A.is_normal(T)
    for d in range(1, p):
        if (p - 1) % d:
            continue
        U = cyclic_subgroup_of_units(p, d)
        GU = affine_group(p, U)          # the constructor asserts closure
        assert len(GU.els) == p * d
        assert GU.is_abelian() == (d == 1)
        # internal semidirect product: T normal, M = multiplications, T cap M trivial, TM = GU
        M = frozenset((c, 0) for c in U)
        assert GU.is_normal(T) and T & M == {(1, 0)}
        assert {GU.mul(t, mm) for t in T for mm in M} == GU.set
print("instances only (p <= 13): grp.zoo.affine-group-of-fp")

# --- grp.zoo.c7-c3-data-sheet ----------------------------------------------------------------
assert order_profile(G21) == [(1, 1), (3, 14), (7, 6)]
assert class_sizes(G21) == [1, 3, 3, 7, 7]
cls = set(G21.classes())
assert frozenset({(1, 1), (1, 2), (1, 4)}) in cls and frozenset({(1, 3), (1, 5), (1, 6)}) in cls
assert frozenset((2, d) for d in range(7)) in cls and frozenset((4, d) for d in range(7)) in cls
subs21 = G21.subgroups()
assert len(subs21) == 10
assert sorted(len(h) for h in subs21) == [1, 3, 3, 3, 3, 3, 3, 3, 7, 21]
N7 = frozenset((1, d) for d in range(7))
assert sorted(len(h) for h in subs21 if G21.is_normal(h)) == [1, 7, 21]
assert N7 in subs21 and G21.is_normal(N7)
assert G21.centre() == {(1, 0)}
assert G21.derived() == N7
assert G21.conj(b21, a21) == G21.power(a21, 2)
# <a^i b> = {e, f_(2,i), f_(4,3i)}, and f_(2,i) fixes exactly -i
for i in range(7):
    assert G21.generated([(2, i)]) == {(1, 0), (2, i), (4, (3 * i) % 7)}
    assert [x for x in range(7) if apply_affine((2, i), x, 7) == x] == [(-i) % 7]
# the seven subgroups of order 3 are the stabilisers of the seven points
stabs = {frozenset(f for f in G21.els if apply_affine(f, x, 7) == x) for x in range(7)}
assert stabs == {h for h in subs21 if len(h) == 3}
done("grp.zoo.c7-c3-data-sheet")

# proof-conjugate-the-translation: conjugating x -> c x + d by a translation moves d through everything
for c in (2, 4):
    for d in range(7):
        assert {G21.conj((1, t), (c, d)) for t in range(7)} == {(c, s) for s in range(7)}
    # conjugation by a multiplication keeps the multiplier
    for d, k in product(range(7), (1, 2, 4)):
        assert G21.conj((k, 0), (c, d))[0] == c
# each non-translation fixes exactly one point and has order 3; its cube is the identity
for f in G21.els:
    if f[0] != 1:
        assert len([x for x in range(7) if apply_affine(f, x, 7) == x]) == 1
        assert G21.order(f) == 3
assert (1 + 2 + 4) % 7 == 0 and (1 + 4 + 2) % 7 == 0
done("grp.zoo.c7-c3-data-sheet.proof-conjugate-the-translation")

# proof-centralisers-and-sylow: the centraliser of a is <a>, the centraliser of b is <b>
def centraliser(g, x):
    return frozenset(y for y in g.els if g.mul(x, y) == g.mul(y, x))


assert centraliser(G21, a21) == N7
assert centraliser(G21, b21) == G21.generated([b21]) and len(G21.generated([b21])) == 3
assert len([h for h in subs21 if len(h) == 7]) == 1 and (21 // 7) % 7 == 3 and 3 % 7 == 3
done("grp.zoo.c7-c3-data-sheet.proof-centralisers-and-sylow")

# --- grp.zoo.f20-data-sheet ------------------------------------------------------------------
assert order_profile(F20) == [(1, 1), (2, 5), (4, 10), (5, 4)]
assert class_sizes(F20) == [1, 4, 5, 5, 5]
assert F20.centre() == {(1, 0)}
assert F20.derived() == T5
subs20 = F20.subgroups()
assert len(subs20) == 14
by_order = {}
for h in subs20:
    by_order[len(h)] = by_order.get(len(h), 0) + 1
assert by_order == {1: 1, 2: 5, 4: 5, 5: 1, 10: 1, 20: 1}
assert sorted(len(h) for h in subs20 if F20.is_normal(h)) == [1, 5, 10, 20]
D10 = frozenset((c, d) for c in (1, 4) for d in range(5))
assert D10 in subs20 and F20.is_normal(D10)
# the subgroups of order 4 are the stabilisers of the five points, each cyclic
stabs20 = {frozenset(f for f in F20.els if apply_affine(f, x, 5) == x) for x in range(5)}
assert stabs20 == {h for h in subs20 if len(h) == 4}
assert all(any(F20.order(f) == 4 for f in h) for h in stabs20)
# the elements: order of x -> c x + d (c != 1) is the order of c mod 5; each fixes exactly one point
for f in F20.els:
    if f[0] != 1:
        assert F20.order(f) == mult_order(f[0], 5)
        fixed = [x for x in range(5) if apply_affine(f, x, 5) == x]
        assert fixed == [(f[1] * pow(1 - f[0], -1, 5)) % 5]
# the classes: identity, the four other translations, then the five maps with each multiplier 2, 3, 4
cls20 = set(F20.classes())
assert frozenset((1, d) for d in range(1, 5)) in cls20
for c in (2, 3, 4):
    assert frozenset((c, d) for d in range(5)) in cls20
done("grp.zoo.f20-data-sheet")
done("grp.zoo.f20-data-sheet.proof-fixed-points-of-affine-maps")

# --- grp.zoo.f20-not-dicyclic ------------------------------------------------------------------
assert len(DIC5.els) == 20 and not DIC5.is_abelian()
assert DIC5.centre() == {(0, 0), (0, 2)}
assert len(F20.centre()) == 1
assert DIC5.order_counts().get(2, 0) == 1 and F20.order_counts()[2] == 5
# Dic_5 in the standard form of the dicyclic lesson: a = c b^2 of order 10, b of order 4, a^5 = b^2, bab^-1 = a^-1
c5, b4 = (1, 0), (0, 1)
a10 = DIC5.mul(c5, DIC5.power(b4, 2))
assert DIC5.order(a10) == 10 and DIC5.order(b4) == 4
assert DIC5.power(a10, 5) == DIC5.power(b4, 2)
assert DIC5.conj(b4, a10) == DIC5.inv(a10)
# both are C_5 x| C_4: F20 = translations x| <x -> 2x>, with 2x acting on the translations with image of order 4
assert F20.generated([(2, 0)]) & T5 == {(1, 0)} and len(F20.generated([(2, 0)])) == 4
assert {F20.conj((2, 0), (1, 1))} == {(1, 2)}          # t_1 -> t_2: the automorphism x -> 2x of C_5, order 4
assert DIC5.conj(b4, c5) == DIC5.inv(c5)                 # in Dic_5 the action is inversion, of order 2
assert DIC5.conj(DIC5.power(b4, 2), c5) == c5            # b^2 acts trivially, so it is central
done("grp.zoo.f20-not-dicyclic")
done("grp.zoo.f20-not-dicyclic.proof-compare-centres")
for i in range(1, 5):
    assert DIC5.order(DIC5.mul(DIC5.power(c5, i), DIC5.power(b4, 2))) == 10
for i, j in product(range(5), (1, 3)):
    x = DIC5.mul(DIC5.power(c5, i), DIC5.power(b4, j))
    assert DIC5.power(x, 2) == DIC5.power(b4, 2) and DIC5.order(x) == 4
# the comparison paragraph: elements of order 2 in C_20, C_10 x C_2, D_10, Dic_5, F_20 are 1, 3, 11, 1, 5;
# C_20 and Dic_5 tie; the count singles out F_20; with commutativity it separates all five
C20 = Group(list(range(20)), lambda x, y: (x + y) % 20)
C10C2 = Group([(i, j) for i in range(10) for j in range(2)], lambda x, y: ((x[0] + y[0]) % 10, (x[1] + y[1]) % 2))
D10g = Group([(k, j) for k in range(10) for j in range(2)],
             lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 10, (x[1] + y[1]) % 2))
order20 = [C20, C10C2, D10g, DIC5, F20]
assert all(len(g.els) == 20 for g in order20)
inv20 = [g.order_counts().get(2, 0) for g in order20]
assert inv20 == [1, 3, 11, 1, 5]
assert inv20.count(5) == 1 and inv20[0] == inv20[3]
assert [g.is_abelian() for g in order20] == [True, True, False, False, False]
assert len({(g.is_abelian(), k) for g, k in zip(order20, inv20)}) == 5
done("grp.zoo.f20-not-dicyclic.proof-count-involutions")

# --- grp.zoo.heisenberg-p-data-sheet (instances p = 2, 3, 5) ----------------------------------
for p in (2, 3, 5):
    H = heisenberg(p)
    Z = frozenset((0, 0, c) for c in range(p))
    assert H.centre() == Z and H.derived() == Z
    assert len(H.classes()) == p * p + p - 1
    # the commutator formula [x, y] = U(0, 0, a b' - a' b)
    for x in H.els:
        for y in H.els:
            assert H.comm(x, y) == (0, 0, (x[0] * y[1] - y[0] * x[1]) % p)
    # the class of a non-central x is the coset x Z
    for x in H.els:
        if x not in Z:
            assert frozenset(H.conj(g, x) for g in H.els) == frozenset(H.mul(x, z) for z in Z)
    # H / Z is elementary abelian of order p^2: squares... every p-th power lies in Z, and (a, b) adds
    assert all(H.power(x, p) in Z for x in H.els)
print("instances only (p = 2, 3, 5): grp.zoo.heisenberg-p-data-sheet")

# --- grp.zoo.heisenberg-p-exponent (instances p = 2, 3, 5, 7; n up to 2p + 1) -------------------
for p in (2, 3, 5, 7):
    H = heisenberg(p)
    for x in H.els:
        a, b, c = x
        for n in range(0, 2 * p + 2):
            assert H.power(x, n) == ((n * a) % p, (n * b) % p, (n * c + n * (n - 1) // 2 * a * b) % p)
    if p > 2:
        assert order_profile(H) == [(1, 1), (p, p ** 3 - 1)]
    else:
        assert order_profile(H) == [(1, 1), (2, 5), (4, 2)]
        assert H.power((1, 1, 0), 2) == (0, 0, 1)
print("instances only (p = 2, 3, 5, 7): grp.zoo.heisenberg-p-exponent")

# proof-induct-with-a-central-commutator: X = U(1,0,0), Y = U(0,1,0), Z = U(0,0,1); U(a,b,c) = Y^b X^a Z^c,
# [X^a, Y^b] = Z^(ab), and (uv)^n = u^n v^n [v, u]^(n(n-1)/2) when [v, u] is central (instances)
for p in (2, 3, 5):
    H = heisenberg(p)
    X, Y, Zc = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    assert H.comm(X, Y) == Zc
    for a, b, c in product(range(p), repeat=3):
        assert H.mul(H.mul(H.power(Y, b), H.power(X, a)), H.power(Zc, c)) == (a, b, c)
        assert H.comm(H.power(X, a), H.power(Y, b)) == H.power(Zc, a * b)
    for u in H.els:
        for v in H.els:
            w = H.comm(v, u)
            for n in range(0, 2 * p + 1):
                rhs = H.mul(H.mul(H.power(u, n), H.power(v, n)), H.power(w, n * (n - 1) // 2))
                assert H.power(H.mul(u, v), n) == rhs
# the comparison paragraph: [v, u]^p = [v^p, u] when commutators are central (instances p = 3, 5)
for p in (3, 5):
    H = heisenberg(p)
    for u in H.els:
        for v in H.els:
            assert H.power(H.comm(v, u), p) == H.comm(H.power(v, p), u) == H.e
print("instances only (p = 2, 3, 5): grp.zoo.heisenberg-p-exponent.proof-induct-with-a-central-commutator")

# --- grp.zoo.eg-order-21-in-s7 ----------------------------------------------------------------
ba = after(pb, pa)                      # right to left: a first, then b; x -> 2(x + 1)
assert ba == Permutation([[0, 2, 6], [1, 4, 3]], size=7)
assert ba == affine_as_perm((2, 2), 7)
assert after(pa, pa, pb) == ba          # a^2 b: b first, then a twice; x -> 2x + 2
assert ba(5) == 5 and ba.order() == 3
assert after(pb, pa) != after(pa, pb)
# the other convention: read products left to right, so "ba" means b first, then a
ba_lr = pb * pa                         # sympy: pb first, then pa: x -> 2x + 1
a2b_lr = pa * pa * pb                   # a twice, then b: x -> 2(x + 2) = 2x + 4
assert ba_lr == Permutation([[0, 1, 3], [2, 5, 4]], size=7) == affine_as_perm((2, 1), 7)
assert a2b_lr == Permutation([[0, 4, 5], [1, 6, 2]], size=7) == affine_as_perm((2, 4), 7)
assert ba_lr != a2b_lr
# read left to right, the true relation is a b = b a^2, and both sides are (0 2 6)(1 4 3)
assert pa * pb == pb * pa * pa == Permutation([[0, 2, 6], [1, 4, 3]], size=7)
# read left to right, b^-1 a b (b^-1 first, then a, then b) is x -> x + 2 = a^2
assert (pb ** -1) * pa * pb == pa ** 2
# exactly one fixed point, 5 = 2 (1 - 2)^-1 mod 7
assert [x for x in range(7) if ba(x) == x] == [5] and (2 * pow(1 - 2, -1, 7)) % 7 == 5
# b a^2 under the lesson's convention (a^2 first, then b) is x -> 2x + 4
assert after(pb, pa, pa) == affine_as_perm((2, 4), 7)
done("grp.zoo.eg-order-21-in-s7")

# --- grp.zoo.eg-dihedral-inside-affine-group (p = 5 and p = 7) ---------------------------------
for p in (5, 7):
    D = affine_group(p, [1, p - 1])
    r, s = (1, 1), (p - 1, 0)
    assert len(D.els) == 2 * p and D.order(r) == p and D.order(s) == 2
    assert D.conj(s, r) == D.inv(r)
    assert D.generated([r, s]) == D.set
    assert order_profile(D) == [(1, 1), (2, p), (p, p - 1)]
    # the reflections x -> -x + d each fix exactly one point, (p + 1)/2 ... the point d/2
    for d in range(p):
        assert [x for x in range(p) if apply_affine((p - 1, d), x, p) == x] == [(d * pow(2, -1, p)) % p]
    # as permutations of the p vertices of a regular p-gon labelled 0, ..., p - 1 in order
    assert PermutationGroup([affine_as_perm(r, p), affine_as_perm(s, p)]).order() == 2 * p
assert D10 == frozenset(affine_group(5, [1, 4]).els)
# p = 7: the subgroup of order 14 meets C_7 x| C_3 only in the translations; Aff(F_7) has order 42
assert frozenset(affine_group(7, [1, 6]).els) & G21.set == N7 and len(AFF7.els) == 42
done("grp.zoo.eg-dihedral-inside-affine-group")

# --- grp.zoo.eg-heisenberg-and-elementary-abelian ----------------------------------------------
E27 = Group(list(product(range(3), repeat=3)), lambda x, y: tuple((u + v) % 3 for u, v in zip(x, y)))
assert order_profile(E27) == order_profile(H3) == [(1, 1), (3, 26)]
assert E27.is_abelian() and not H3.is_abelian()
assert len(E27.classes()) == 27 and len(H3.classes()) == 11
# round 2: "for every odd prime p the same pair is a witness", tested at p = 3, 5, 7
for p in (3, 5, 7):
    Hp = heisenberg(p)
    Ep = Group(list(product(range(p), repeat=3)), lambda x, y, p=p: tuple((u + v) % p for u, v in zip(x, y)))
    assert order_profile(Hp) == order_profile(Ep) == [(1, 1), (p, p ** 3 - 1)]
    assert Ep.is_abelian() and not Hp.is_abelian()
    assert len(Ep.classes()) == p ** 3 and len(Hp.classes()) == p ** 2 + p - 1
done("grp.zoo.eg-heisenberg-and-elementary-abelian")

# --- grp.zoo.false-odd-order-groups-are-abelian ------------------------------------------------
assert len(G21.els) % 2 == 1 and not G21.is_abelian()
assert G21.mul(a21, b21) == (2, 1) and G21.mul(b21, a21) == (2, 2)
done("grp.zoo.false-odd-order-groups-are-abelian")

# --- grp.zoo.false-exponent-p-means-abelian ----------------------------------------------------
assert all(H3.order(x) == 3 for x in H3.els if x != (0, 0, 0))
assert H3.mul((1, 0, 0), (0, 1, 0)) == (1, 1, 1) and H3.mul((0, 1, 0), (1, 0, 0)) == (1, 1, 0)
H2 = heisenberg(2)
assert not all(H2.power(x, 2) == (0, 0, 0) for x in H2.els)
assert H2.power((1, 1, 0), 2) == (0, 0, 1)
# round 2: "the same holds for H_p for every odd prime p", tested at p = 3, 5, 7
for p in (3, 5, 7):
    Hp = heisenberg(p)
    assert all(Hp.order(x) == p for x in Hp.els if x != (0, 0, 0))
    assert Hp.mul((1, 0, 0), (0, 1, 0)) == (1, 1, 1) != (1, 1, 0) == Hp.mul((0, 1, 0), (1, 0, 0))
done("grp.zoo.false-exponent-p-means-abelian")

# --- grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic ---------------
# both F20 and Dic_5 have a normal subgroup of order 5 and a complement of order 4, cyclic
for grp, n5, c4 in ((F20, T5, F20.generated([(2, 0)])), (DIC5, DIC5.generated([(1, 0)]), DIC5.generated([(0, 1)]))):
    assert len(n5) == 5 and grp.is_normal(n5) and len(c4) == 4 and n5 & c4 == {grp.e}
    assert any(grp.order(x) == 4 for x in c4)
    assert {grp.mul(x, y) for x in n5 for y in c4} == grp.set
# the actions are non-trivial: images in Aut(C_5) of orders 4 and 2
assert len({F20.conj(g, (1, 1)) for g in F20.generated([(2, 0)])}) == 4
assert len({DIC5.conj(g, (1, 0)) for g in DIC5.generated([(0, 1)])}) == 2
assert len(F20.centre()) != len(DIC5.centre())
# the two faithful actions (generator to x -> 2x or to x -> 3x) give the same subgroup of F20
assert F20.generated([(2, 0)]) == F20.generated([(3, 0)])
# images of the same size are not enough: C_2 acting on C_8 by multiplication by 3, 5 or 7
assert [k for k in range(1, 8) if k % 2 and (k * k) % 8 == 1] == [1, 3, 5, 7]
c8_profiles = {}
for k in (3, 5, 7):
    G16 = Group([(i, j) for i in range(8) for j in range(2)],
                lambda x, y, k=k: ((x[0] + pow(k, x[1], 8) * y[0]) % 8, (x[1] + y[1]) % 2))
    assert len(G16.els) == 16 and not G16.is_abelian()
    # the image of C_2 in Aut(C_8) is {1, k}, a different subgroup of order 2 for each k
    assert G16.conj((0, 1), (1, 0)) == (k, 0)
    c8_profiles[k] = [G16.order_counts().get(n, 0) for n in (1, 2, 4, 8)]
assert c8_profiles == {3: [1, 5, 6, 4], 5: [1, 3, 4, 8], 7: [1, 9, 2, 4]}
# the Check record also cites C_2 on C_15: the three non-trivial actions (by 4, 11, 14) give three different groups
assert [k for k in range(2, 15) if (k * k) % 15 == 1] == [4, 11, 14]
c15_profiles = set()
for k in (4, 11, 14):
    G30 = Group([(i, j) for i in range(15) for j in range(2)],
                lambda x, y, k=k: ((x[0] + pow(k, x[1], 15) * y[0]) % 15, (x[1] + y[1]) % 2))
    c15_profiles.add(tuple(order_profile(G30)))
assert len(c15_profiles) == 3


# round 2: the two general claims of the unit, tested at instances.
def cyclic_semidirect(n, m, k):
    """C_n x| C_m, the generator of C_m acting on Z/n as multiplication by the unit k (k^m = 1 mod n)."""
    return Group([(i, j) for i in range(n) for j in range(m)],
                 lambda x, y: ((x[0] + pow(k, x[1], n) * y[0]) % n, (x[1] + y[1]) % m))


def relabel_isomorphism(n, m, k, k2):
    """An isomorphism C_n x|_k2 C_m -> C_n x|_k C_m of the form (i, j) -> (i, r j), r a unit mod m with k^r = k2."""
    r = next(r for r in range(1, m + 1) if gcd(r, m) == 1 and pow(k, r, n) == k2 % n)
    return {(i, j): (i, (r * j) % m) for i in range(n) for j in range(m)}


# (i) N cyclic of prime order q, H = C_p: all non-trivial actions give isomorphic products,
#     for every pair of primes p, q with p dividing q - 1 and pq <= 60
for q in (3, 5, 7, 11, 13, 17, 19, 23, 29):
    for p in (2, 3, 5, 7):
        if (q - 1) % p or p * q > 60:
            continue
        acts = [k for k in range(2, q) if pow(k, p, q) == 1]
        assert len(acts) == p - 1
        G0 = cyclic_semidirect(q, p, acts[0])
        for k2 in acts:
            assert isomorphic_by_map(cyclic_semidirect(q, p, k2), G0, relabel_isomorphism(q, p, acts[0], k2))
# (ii) H finite cyclic: two actions with the same image in Aut(C_n) (which is abelian, so conjugate
#      images are equal images) give isomorphic products; every C_n x| C_m with n <= 20, m <= 8, nm <= 120
#      (39 pairs of distinct actions with the same image)
pairs = 0
for n in range(2, 21):
    for m in range(2, 9):
        if n * m > 120:
            continue
        acts = [k for k in range(1, n + 1) if gcd(k, n) == 1 and pow(k, m, n) == 1 % n]
        image = {k: frozenset(pow(k, j, n) for j in range(m)) for k in acts}
        for k in acts:
            for k2 in acts:
                if k < k2 and image[k] == image[k2]:
                    assert isomorphic_by_map(cyclic_semidirect(n, m, k2), cyclic_semidirect(n, m, k),
                                             relabel_isomorphism(n, m, k, k2))
                    pairs += 1
assert pairs == 39
# (the general claims above are tested at instances only: pq <= 60; n <= 20, m <= 8, nm <= 120)
done("grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic")

# --- grp.zoo.false-faithful-action-gives-trivial-centre ----------------------------------------
# D_4 = C_4 x| C_2 by inversion: faithful action, centre of order 2
D4 = Group([(k, j) for k in range(4) for j in range(2)],
           lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 4, (x[1] + y[1]) % 2))
assert D4.conj((0, 1), (1, 0)) == (3, 0)               # the generator of C_2 inverts, so acts faithfully
assert D4.centre() == {(0, 0), (2, 0)}
assert D4.conj((0, 1), (2, 0)) == (2, 0)               # the element of order 2 of C_4 is fixed
# H_3 = C_3^2 x| C_3: N = {U(0, b, c)} normal, X = U(1, 0, 0) acts by the shear (b, c) -> (b, c + b)
N9 = frozenset((0, b, c) for b in range(3) for c in range(3))
assert H3.is_normal(N9) and H3.generated([(1, 0, 0)]) & N9 == {(0, 0, 0)}
for b, c in product(range(3), repeat=2):
    assert H3.conj((1, 0, 0), (0, b, c)) == (0, b, (c + b) % 3)
assert H3.conj((1, 0, 0), (0, 1, 0)) != (0, 1, 0)        # faithful: the generator moves U(0, 1, 0)
assert len(H3.centre()) == 3
# S_3 = C_3 x| C_2, as the affine group of F_3: faithful action, trivial centre
S3 = affine_group(3, [1, 2])
assert len(S3.els) == 6 and len(S3.centre()) == 1 and S3.conj((2, 0), (1, 1)) == (1, 2)
# F20: no non-identity translation is fixed by every multiplication, and the centre is trivial
assert not any(all(F20.conj((c, 0), (1, t)) == (1, t) for c in range(1, 5)) for t in range(1, 5))
done("grp.zoo.false-faithful-action-gives-trivial-centre")

# --- grp.zoo.false-normal-subgroup-of-prime-order-is-central -----------------------------------
assert G21.is_normal(N7) and not N7 <= G21.centre()
assert F20.is_normal(T5) and not T5 <= F20.centre()
# the true neighbour, an instance: the centre of D_4 is a normal subgroup of order 2 (2 the least prime)
assert D4.is_normal(frozenset({(0, 0), (2, 0)}))
done("grp.zoo.false-normal-subgroup-of-prime-order-is-central")

# --- Exercise 1 --------------------------------------------------------------------------------
A, B = a21, b21
w = G21.mul(G21.mul(G21.power(A, 3), B), G21.mul(G21.power(A, 5), G21.power(B, 2)))
assert w == G21.power(A, 6)
assert G21.mul(B, G21.power(A, 5)) == G21.mul(G21.power(A, 3), B)
assert G21.power(G21.mul(A, B), 3) == G21.e and G21.mul(A, B) == (2, 1)
assert G21.mul(G21.power(B, 2), A) == G21.mul(G21.power(A, 4), G21.power(B, 2))
w2 = G21.mul(G21.mul(G21.power(B, 2), A), B)
assert w2 == G21.power(A, 4)
done("x.grp.zoo.small-nonabelian-semidirect-products.01")

# --- Exercise 2 --------------------------------------------------------------------------------
f = (2, 3)
assert F20.order(f) == 4
assert [x for x in range(5) if apply_affine(f, x, 5) == x] == [2]
assert [F20.power(f, k) for k in range(1, 5)] == [(2, 3), (4, 4), (3, 1), (1, 0)]
assert F20.power(f, 2) == (4, 4) and [x for x in range(5) if apply_affine((4, 4), x, 5) == x] == [2]
# f = t_2 m_2 t_2^-1: conjugate to x -> 2x by the translation by 2
assert F20.conj((1, 2), (2, 0)) == f
done("x.grp.zoo.small-nonabelian-semidirect-products.02")

# --- Exercise 3 --------------------------------------------------------------------------------
x3, y3 = (1, 0, 2), (2, 1, 0)
assert H3.mul(x3, y3) == (0, 1, 0) and H3.mul(y3, x3) == (0, 1, 2)
assert H3.inv(x3) == (2, 0, 1)
assert H3.comm(x3, y3) == (0, 0, 1)
assert H3.inv(y3) == (1, 2, 2) and H3.mul(y3, (1, 2, 2)) == (0, 0, 0)
assert H3.mul(H3.mul(x3, y3), H3.inv(x3)) == (2, 1, 1)
assert H3.mul((2, 1, 1), (1, 2, 2)) == (0, 0, 1)
assert (1 * 1 - 2 * 0) % 3 == 1
assert H3.mul((0, 0, 1), H3.mul(y3, x3)) == H3.mul(x3, y3)
assert H3.order(x3) == 3 and H3.order(y3) == 3
done("x.grp.zoo.small-nonabelian-semidirect-products.03")

# --- Exercise 4 --------------------------------------------------------------------------------
def conjugate_in(grp, x, y):
    return any(grp.conj(g, x) == y for g in grp.els)


assert conjugate_in(G21, A, G21.power(A, 2))
assert not conjugate_in(G21, A, G21.inv(A))
assert not conjugate_in(G21, B, G21.power(B, 2))
done("x.grp.zoo.small-nonabelian-semidirect-products.04")

# --- Exercise 5 (arithmetic only; the classification facts it quotes are not checked) ----------
odd_below = [n for n in range(1, 21) if n % 2]
assert odd_below == [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
assert (5 - 1) % 3 != 0                                  # 3 does not divide 5 - 1
assert (7 - 1) % 3 == 0
print("arithmetic only: x.grp.zoo.small-nonabelian-semidirect-products.05")

# --- Exercise 6 --------------------------------------------------------------------------------
assert D10 in subs20
assert isomorphic_by_map(affine_group(5, [1, 4]),
                         Group([(k, j) for k in range(5) for j in range(2)],
                               lambda x, y: ((x[0] + (-1) ** x[1] * y[0]) % 5, (x[1] + y[1]) % 2)),
                         {(1, d): (d, 0) for d in range(5)} | {(4, d): (d, 1) for d in range(5)})
assert 10 not in F20.order_counts()
assert not any(len(h) == 4 and all(F20.order(x) <= 2 for x in h) for h in subs20)
# two involutions multiply to a translation
for d1, d2 in product(range(5), repeat=2):
    assert F20.mul((4, d1), (4, d2)) == (1, (d1 - d2) % 5)
done("x.grp.zoo.small-nonabelian-semidirect-products.06")

# --- Exercise 7 --------------------------------------------------------------------------------
S7 = PermutationGroup([Permutation([[0, 1]], size=7), Permutation([[0, 1, 2, 3, 4, 5, 6]])])
assert not any(G21.conj(g, A) == G21.inv(A) for g in G21.els)
g7 = Permutation([[1, 6], [2, 5], [3, 4]], size=7)
assert after(g7, pa, g7 ** -1) == pa ** -1 and g7 == affine_as_perm((6, 0), 7)
P7 = PermutationGroup([pa])
P7set = set(P7.generate())
norm7 = [g for g in S7.generate() if after(g, pa, g ** -1) in P7set]
assert len(norm7) == 42
assert {tuple(g.array_form) for g in norm7} == {tuple(affine_as_perm((k, d), 7).array_form)
                                                for k in range(1, 7) for d in range(7)}
done("x.grp.zoo.small-nonabelian-semidirect-products.07")

# --- Exercise 12 -------------------------------------------------------------------------------
pairs = [(x, y) for x in range(5) for y in range(5) if x != y]
for (x1, x2), (y1, y2) in product(pairs, repeat=2):
    hits = [f for f in F20.els if apply_affine(f, x1, 5) == y1 and apply_affine(f, x2, 5) == y2]
    assert len(hits) == 1
assert len(pairs) == 20
done("x.grp.zoo.small-nonabelian-semidirect-products.12")

# --- Exercise 13 -------------------------------------------------------------------------------
subs27 = H3.subgroups()
cnt = {}
for h in subs27:
    cnt[len(h)] = cnt.get(len(h), 0) + 1
assert cnt == {1: 1, 3: 13, 9: 4, 27: 1} and len(subs27) == 19
Z3 = frozenset((0, 0, c) for c in range(3))
assert all(Z3 <= h and H3.is_normal(h) for h in subs27 if len(h) == 9)
assert all(Group(sorted(h), H3.mul).is_abelian() for h in subs27 if len(h) == 9)
assert sorted(len(h) for h in subs27 if H3.is_normal(h)) == [1, 3, 9, 9, 9, 9, 27]
done("x.grp.zoo.small-nonabelian-semidirect-products.13")

# --- Exercise 14 -------------------------------------------------------------------------------
S5 = PermutationGroup([Permutation([[0, 1]], size=5), Permutation([[0, 1, 2, 3, 4]])])
c5p = Permutation([[0, 1, 2, 3, 4]])
P5 = set(PermutationGroup([c5p]).generate())
five_cycles = [g for g in S5.generate() if g.order() == 5]
assert len(five_cycles) == 24
assert len({frozenset(PermutationGroup([g]).generate()) for g in five_cycles}) == 6
normaliser = [g for g in S5.generate() if after(g, c5p, g ** -1) in P5]
assert len(normaliser) == 20
assert {tuple(g.array_form) for g in normaliser} == {tuple(affine_as_perm(f, 5).array_form) for f in F20.els}
done("x.grp.zoo.small-nonabelian-semidirect-products.14")

# --- Exercise 15 (instances: p <= 13, every d dividing p - 1; the unit is not marked script) ----
for p in (3, 5, 7, 11, 13):
    for d in range(1, p):
        if (p - 1) % d == 0:
            GU = affine_group(p, cyclic_subgroup_of_units(p, d))
            assert len(GU.classes()) == (p - 1) // d + d
            sizes = class_sizes(GU)
            assert sizes == sorted([1] + [d] * ((p - 1) // d) + [p] * (d - 1))
print("instances only (p <= 13): x.grp.zoo.small-nonabelian-semidirect-products.15")
