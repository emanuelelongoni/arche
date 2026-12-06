"""Checks of the concrete claims in 11-simple-groups-up-to-200.md.

Run from the cluster directory: python3 checks/simple_up_to_200.py
Plain Python with sympy. Groups are permutation groups of sympy, listed element by element; they are
small (at most 360 elements), so normalisers and Sylow numbers are found by brute force.
Sympy composes permutations left to right; nothing below depends on the order of composition,
since only sets of conjugates, orders of elements and orders of subgroups are compared.
Each block names the unit whose claims it asserts and prints one line when it passes.
"""
from math import factorial, gcd
from itertools import combinations

from sympy import divisors, factorint
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import AlternatingGroup, SymmetricGroup, CyclicGroup


def done(unit, note=""):
    print("ok", unit, note)


# --------------------------------------------------------------------------- arithmetic

def p_part(n, p):
    a = factorint(n).get(p, 0)
    return a, n // p ** a


def allowed(n, p):
    """The values of n_p that the Sylow congruences allow: divisors of the p'-part that are 1 mod p."""
    _, m = p_part(n, p)
    return [d for d in divisors(m) if d % p == 1]


def is_prime_power(n):
    return n > 1 and len(factorint(n)) == 1


def twice_odd(n):
    return n % 2 == 0 and (n // 2) % 2 == 1


def forced_primes(n):
    return [p for p in sorted(factorint(n)) if allowed(n, p) == [1]]


def survivors_t4(n, p):
    """Values d > 1 allowed for n_p with n dividing d!/2."""
    return [d for d in allowed(n, p) if d > 1 and (factorial(d) // 2) % n == 0]


def first_test(n):
    """T1 prime power, T2 twice an odd number, T3 forced at some prime, T4 factorial at some prime; None if n passes."""
    if is_prime_power(n):
        return "T1"
    if twice_odd(n):
        return "T2"
    if forced_primes(n):
        return "T3"
    if any(not survivors_t4(n, p) for p in factorint(n)):
        return "T4"
    return None


def passes(n):
    return first_test(n) is None


# --------------------------------------------------------------------------- groups

def elements(G):
    return list(G.generate())


def order_of(g):
    return g.order()


def subgroup_set(G, gens):
    return frozenset(PermutationGroup(list(gens)).generate()) if gens else frozenset([G.identity])


def conjugates(G, H, elts=None):
    """The set of conjugates of the subgroup H (a frozenset of elements) under G."""
    elts = elts or elements(G)
    out = set()
    for g in elts:
        gi = g ** -1
        out.add(frozenset(gi * h * g for h in H))
    return out


def sylow_set(G, p):
    return frozenset(G.sylow_subgroup(p).generate())


def sylows(G, p, elts=None):
    return conjugates(G, sylow_set(G, p), elts)


def normaliser_order(G, H, elts=None):
    elts = elts or elements(G)
    return sum(1 for g in elts if frozenset(g ** -1 * h * g for h in H) == H)


def is_simple(G, elts=None):
    """G is simple when the normal closure of every element other than the identity is G."""
    elts = elts or elements(G)
    n = G.order()
    seen = set()
    for g in elts:
        if g.is_Identity or g in seen:
            continue
        cls = {x ** -1 * g * x for x in elts}
        seen |= cls
        if PermutationGroup(list(cls)).order() != n:
            return False
    return True


def direct_product_on_disjoint_points(G, H):
    """G x H acting on the disjoint union of their point sets."""
    a, b = G.degree, H.degree
    gens = []
    for g in G.generators:
        gens.append(Permutation(list(g.array_form) + list(range(a, a + b))))
    for h in H.generators:
        gens.append(Permutation(list(range(a)) + [a + i for i in h.array_form]))
    return PermutationGroup(gens)


# PSL_2(F_7) acting on the projective line: points 0..6 and 7 for infinity.
def mobius(f):
    return Permutation([f(x) for x in range(8)])


INF = 7


def inv7(x):
    return pow(x, 5, 7)


T = mobius(lambda x: INF if x == INF else (x + 1) % 7)
M = mobius(lambda x: INF if x == INF else (2 * x) % 7)
W = mobius(lambda x: 0 if x == INF else (INF if x == 0 else (-inv7(x)) % 7))
PSL27 = PermutationGroup([T, M, W])


def mobius_of_matrix(a, b, c, d):
    """The permutation x -> (ax + b)/(cx + d) of the projective line over F_7 (7 stands for infinity)."""
    def f(x):
        if x == INF:
            return INF if c % 7 == 0 else (a * inv7(c)) % 7
        den = (c * x + d) % 7
        if den == 0:
            return INF
        return ((a * x + b) * inv7(den)) % 7
    return mobius(f)

# F_8 = F_2[x]/(x^3 + x + 1), elements 0..7 as bit patterns.
def f8_mul(a, b):
    r = 0
    for i in range(3):
        if (b >> i) & 1:
            r ^= a << i
    for i in (4, 3):
        if (r >> i) & 1:
            r ^= 0b1011 << (i - 3)
    return r


F8_UNITS = list(range(1, 8))
GEN8 = 2  # the class of x, of order 7
TRANS = Permutation([x ^ 1 for x in range(8)])
MULT = Permutation([f8_mul(GEN8, x) for x in range(8)])
FROB = Permutation([f8_mul(x, x) for x in range(8)])
AGL18 = PermutationGroup([TRANS, MULT])
AGAML18 = PermutationGroup([TRANS, MULT, FROB])


# =========================================================================== the pair

def check_pair():
    unit = "grp.classification.pair-order-84-and-order-72"
    assert factorint(84) == {2: 2, 3: 1, 7: 1}
    assert [d for d in divisors(12) if d % 7 == 1] == [1], unit
    assert allowed(72, 3) == [1, 4], unit
    assert 72 > factorial(4) == 24, unit
    # S_4 x C_3, order 72: four Sylow 3-subgroups, and the kernel of the action on them is the C_3 factor.
    G = direct_product_on_disjoint_points(SymmetricGroup(4), CyclicGroup(3))
    E = elements(G)
    assert len(E) == 72
    S3 = sylows(G, 3, E)
    assert len(S3) == 4, unit
    kernel = [g for g in E if all(frozenset(g ** -1 * h * g for h in P) == P for P in S3)]
    assert len(kernel) == 3, unit
    assert all(g.array_form[:4] == [0, 1, 2, 3] for g in kernel), unit  # it acts only on the C_3 points
    done(unit)


# =========================================================================== filters and sieve

def check_filters_arithmetic():
    unit = "grp.classification.simple-order-filters"
    # Part 4 with k <= 4: k!/2 is 1, 3, 12.
    assert [factorial(k) // 2 for k in (2, 3, 4)] == [1, 3, 12], unit
    # Without "non-abelian": C_5 has one Sylow 5-subgroup and 1!/2 is not an integer; A_2 is trivial.
    assert len(sylows(CyclicGroup(5), 5)) == 1 and factorial(1) % 2 == 1, unit
    assert AlternatingGroup(2).order() == 1 and CyclicGroup(2).order() == 2, unit
    done(unit, "(instances only: the values k!/2 used in the proofs; the witnesses C_5 and C_2)")


def check_sieve_table():
    unit = "grp.classification.eg-sieve-table"
    rows = {"T2": [], "T3": [], "T4": [], None: []}
    composite = [n for n in range(2, 201) if len(factorint(n)) >= 2]
    assert len(composite) == 139, unit
    for n in composite:
        rows[first_test(n)].append(n)
    assert rows["T2"] == [n for n in range(6, 201, 4)], unit
    assert len(rows["T2"]) == 49, unit
    assert rows["T4"] == [12, 24, 36, 48, 72, 80, 96, 108, 112, 160, 192], unit
    assert len(rows["T3"]) == 71, unit
    assert rows["T3"] == [15, 20, 21, 28, 33, 35, 39, 40, 44, 45, 51, 52, 55, 57, 63, 65, 68, 69, 75, 76,
                          77, 84, 85, 87, 88, 91, 92, 93, 95, 99, 100, 104, 111, 115, 116, 117, 119, 123,
                          124, 129, 133, 135, 136, 140, 141, 143, 145, 147, 148, 152, 153, 155, 156, 159,
                          161, 164, 165, 171, 172, 175, 176, 177, 183, 184, 185, 187, 188, 189, 195, 196,
                          200], unit
    assert rows[None] == [56, 60, 105, 120, 132, 144, 168, 180], unit
    A5 = AlternatingGroup(5)
    EA = elements(A5)
    assert [len(sylows(A5, p, EA)) for p in (2, 3, 5)] == [5, 10, 6], unit
    # The values left for each prime at the survivors from 60 on, as printed under the table.
    left = {
        60: {2: [5, 15], 3: [10], 5: [6]},
        105: {3: [7], 5: [21], 7: [15]},
        120: {2: [15], 3: [10, 40], 5: [6]},
        132: {2: [11, 33], 3: [22], 11: [12]},
        144: {2: [9], 3: [16]},
        168: {2: [7, 21], 3: [7, 28], 7: [8]},
        180: {2: [9, 15, 45], 3: [10], 5: [6, 36]},
    }
    for n, d in left.items():
        assert {p: survivors_t4(n, p) for p in factorint(n)} == d, (unit, n)
    # Prime powers up to 200: 14 that are not prime, 46 primes.
    assert sum(1 for n in range(2, 201) if is_prime_power(n) and len(divisors(n)) > 2) == 14
    assert sum(1 for n in range(2, 201) if len(divisors(n)) == 2) == 46
    done(unit)


# =========================================================================== main theorem, the hand cases

def check_hand_cases():
    unit = "grp.classification.simple-up-to-200.proof-sieve-then-hand-cases"
    # 105
    assert allowed(105, 7) == [1, 15] and allowed(105, 5) == [1, 21], unit
    assert 15 * 6 + 21 * 4 == 174 > 105, unit
    # 132
    assert allowed(132, 11) == [1, 12] and allowed(132, 3) == [1, 4, 22], unit
    assert (factorial(4) // 2) % 132 != 0, unit
    assert 12 * 10 + 22 * 2 == 164 > 132, unit
    # 168 and 60 exist: A_5 and PSL_2(F_7) are simple of these orders.
    A5 = AlternatingGroup(5)
    assert A5.order() == 60 and is_simple(A5), unit
    E = elements(PSL27)
    assert len(E) == 168 and is_simple(PSL27, E), unit
    done(unit, "(instances: the counts at 105 and 132; A_5 and PSL_2(F_7) simple)")


def check_120():
    unit = "grp.classification.no-simple-of-order-120"
    assert allowed(120, 5) == [1, 6], unit
    A6 = AlternatingGroup(6)
    E = elements(A6)
    assert len(E) == 360 and 360 // 120 == 3, unit
    assert sum(1 for g in E if g.order() == 5) == 144, unit
    assert is_simple(A6, E), unit
    # An element of order 5 acting on 3 points acts trivially: S_3 has no element of order 5.
    assert all(g.order() in (1, 2, 3) for g in elements(SymmetricGroup(3))), unit
    done(unit, "(instances used by both proofs: |A_6| = 360, 144 elements of order 5, A_6 simple)")


def check_144():
    unit = "grp.classification.eg-order-144"
    assert allowed(144, 3) == [1, 4, 16] and allowed(144, 2) == [1, 3, 9], unit
    assert survivors_t4(144, 3) == [16] and survivors_t4(144, 2) == [9], unit
    assert (16 - 1) % 9 != 0, unit
    assert 9 * 9 // 3 == 27, unit
    assert [d for d in divisors(144) if d % 9 == 0 and d >= 27] == [36, 72, 144], unit
    assert all((factorial(144 // d) // 2) % 144 != 0 for d in (36, 72)), unit
    done(unit, "(instances: the arithmetic of the argument)")


def check_180():
    unit = "grp.classification.no-simple-of-order-180"
    assert allowed(180, 5) == [1, 6, 36], unit
    assert allowed(180, 3) == [1, 4, 10] and survivors_t4(180, 3) == [10], unit
    assert 360 // 180 == 2, unit
    A6 = AlternatingGroup(6)
    assert sum(1 for g in elements(A6) if g.order() % 2 == 1) == 225 > 180, unit
    assert 36 * 4 == 144 and 144 + 10 * 8 == 224 > 180, unit
    assert [d for d in divisors(180) if d % 9 == 0 and d >= 27] == [36, 45, 90, 180], unit
    assert all((factorial(180 // d) // 2) % 180 != 0 for d in (36, 45, 90)), unit
    done(unit, "(instances: the arithmetic of the proof and the 225 elements of odd order in A_6)")


def check_168_example():
    unit = "grp.classification.eg-order-168-sylow-numbers"
    assert allowed(168, 7) == [1, 8], unit
    assert allowed(168, 3) == [1, 4, 7, 28] and survivors_t4(168, 3) == [7, 28], unit
    assert allowed(168, 2) == [1, 3, 7, 21] and survivors_t4(168, 2) == [7, 21], unit
    assert 8 * 6 == 48, unit
    # The realisation: SL_2(F_7) acts on the projective line with kernel {I, -I}, the three maps come from
    # matrices of determinant 1, and they generate the whole image, of order 168.
    SL = [(a, b, c, d) for a in range(7) for b in range(7) for c in range(7) for d in range(7)
          if (a * d - b * c) % 7 == 1]
    assert len(SL) == 336, unit
    image = {mobius_of_matrix(*m) for m in SL}
    kernel = [m for m in SL if mobius_of_matrix(*m).is_Identity]
    assert sorted(kernel) == [(1, 0, 0, 1), (6, 0, 0, 6)], unit
    assert len(image) == 168, unit
    for m, g in (((1, 1, 0, 1), T), ((4, 0, 0, 2), M), ((0, 6, 1, 0), W)):
        assert (m[0] * m[3] - m[1] * m[2]) % 7 == 1 and mobius_of_matrix(*m) == g, unit
    E = elements(PSL27)
    assert set(E) == image, unit
    assert len(sylows(PSL27, 7, E)) == 8, unit
    assert len(sylows(PSL27, 3, E)) == 28, unit
    assert len(sylows(PSL27, 2, E)) == 21, unit
    counts = {}
    for g in E:
        counts[g.order()] = counts.get(g.order(), 0) + 1
    assert counts == {1: 1, 2: 21, 3: 56, 4: 42, 7: 48}, (unit, counts)
    done(unit, "(the PSL_2(F_7) values 8, 28, 21 and its order statistics; the arithmetic)")


# =========================================================================== false statements

def check_false_statements():
    unit = "grp.classification.false-unforced-means-simple"
    def unforced(n):
        return len(factorint(n)) >= 2 and all(len(allowed(n, p)) > 1 for p in factorint(n))
    assert allowed(12, 2) == [1, 3] and allowed(12, 3) == [1, 4], unit
    assert [n for n in range(2, 13) if unforced(n)] == [12], unit
    # the sentence as written: every n with 1 < n < 12 is a prime power or is forced at some prime
    assert all(is_prime_power(n) or forced_primes(n) for n in range(2, 12)), unit
    assert not is_prime_power(12) and forced_primes(12) == [], unit
    assert (factorial(3) // 2) % 12 != 0, unit
    done(unit)

    unit = "grp.classification.false-filters-suffice"
    assert allowed(56, 7) == [1, 8] and allowed(56, 2) == [1, 7], unit
    assert factorial(8) // 2 == 20160 and factorial(7) // 2 == 2520, unit
    assert 20160 % 56 == 0 and 2520 % 56 == 0, unit
    assert not is_prime_power(56) and not twice_odd(56), unit
    assert [n for n in range(2, 60) if passes(n)] == [56], unit
    done(unit)

    unit = "grp.classification.false-simple-order-divisible-by-5"
    # (marked none in the lesson: minimality rests on the main theorem; these are instances)
    assert PSL27.order() == 168 and 168 % 5 != 0 and is_simple(PSL27), unit
    assert [n for n in range(60, 201) if passes(n) and n % 5 != 0] == [132, 144, 168], unit
    done(unit)

    unit = "grp.classification.false-simple-order-not-prime-power"
    C5 = CyclicGroup(5)
    assert C5.order() == 5 and is_simple(C5), unit
    C2 = CyclicGroup(2)
    assert is_simple(C2) and twice_odd(2), unit
    done(unit)


# =========================================================================== exercises

def check_exercises():
    unit = "x.grp.classification.simple-groups-up-to-200.01"
    expected = {88: [11], 126: [7], 140: [5, 7], 156: [13], 175: [5, 7], 200: [5]}
    for n, ps in expected.items():
        assert forced_primes(n) == ps, (unit, n, forced_primes(n))
    assert allowed(88, 2) == [1, 11] and allowed(88, 11) == [1], unit
    assert allowed(156, 2) == [1, 3, 13, 39] and allowed(175, 5) == [1] and allowed(175, 7) == [1], unit
    assert allowed(140, 5) == [1] and allowed(140, 7) == [1] and allowed(126, 7) == [1], unit
    assert allowed(156, 13) == [1] and allowed(200, 5) == [1], unit
    assert allowed(126, 3) == [1, 7] and allowed(126, 2) == [1, 3, 7, 9, 21, 63], unit
    assert allowed(156, 3) == [1, 4, 13, 52] and allowed(200, 2) == [1, 5, 25], unit
    assert allowed(140, 2) == [1, 5, 7, 35], unit
    # the closing sentence: none of the six orders is prime (abelian groups of these orders are not simple)
    assert all(len(divisors(n)) > 2 for n in expected), unit
    done(unit)

    unit = "x.grp.classification.simple-groups-up-to-200.02"
    assert allowed(56, 7) == [1, 8] and 8 * 6 == 48 and 56 - 48 == 8, unit
    # D_28 (order 56): seven Sylow 2-subgroups, any two of which meet in the rotations of order dividing 4.
    n = 28
    r = Permutation([(i + 1) % n for i in range(n)])
    s = Permutation([(-i) % n for i in range(n)])
    D = PermutationGroup([r, s])
    E = elements(D)
    assert len(E) == 56, unit
    S2 = list(sylows(D, 2, E))
    assert len(S2) == 7, unit
    rot4 = frozenset([r ** 0, r ** 7, r ** 14, r ** 21])
    assert all(P & Q == rot4 for P, Q in combinations(S2, 2)), unit
    done(unit, "(instances: the counts and the witness D_28)")

    unit = "x.grp.classification.simple-groups-up-to-200.03"
    assert 16 * 8 == 128 and 144 - 128 == 16 and 2 ** 4 == 16, unit
    done(unit, "(instances: the arithmetic)")

    unit = "x.grp.classification.simple-groups-up-to-200.04"
    A5 = AlternatingGroup(5)
    assert {g.order() for g in elements(A5)} == {1, 2, 3, 5}, unit
    assert all((factorial(k) // 2) % 168 != 0 for k in range(2, 7)), unit
    assert (factorial(7) // 2) % 168 == 0, unit
    done(unit, "(instances: element orders of A_5; k!/2 against 168)")

    unit = "x.grp.classification.simple-groups-up-to-200.05"
    assert max(factorial(k) // 2 for k in (2, 3, 4)) == 12 and AlternatingGroup(5).order() == 60, unit
    done(unit, "(instances)")

    unit = "x.grp.classification.simple-groups-up-to-200.06"
    assert allowed(280, 7) == [1, 8] and allowed(280, 5) == [1, 56], unit
    assert 8 * 6 + 56 * 4 == 272 and 280 - 272 == 8, unit
    assert (factorial(8) // 2) == 20160 == 72 * 280, unit  # line X is false
    assert allowed(280, 2) == [1, 5, 7, 35], unit           # line Y is false
    done(unit, "(instances: the arithmetic of the lines)")

    unit = "x.grp.classification.simple-groups-up-to-200.07"
    G = direct_product_on_disjoint_points(AlternatingGroup(5), CyclicGroup(3))
    E = elements(G)
    assert len(E) == 180, unit
    S5 = sylows(G, 5, E)
    assert len(sylows(G, 2, E)) == 5 and len(sylows(G, 3, E)) == 10 and len(S5) == 6, unit
    kernel = [g for g in E if all(frozenset(g ** -1 * h * g for h in P) == P for P in S5)]
    assert len(kernel) == 3, unit
    A5 = AlternatingGroup(5)
    EA = elements(A5)
    counts = {}
    for g in EA:
        ct = tuple(sorted(len(c) for c in g.cyclic_form))
        counts[ct] = counts.get(ct, 0) + 1
    assert counts[(5,)] == 24 and counts[(3,)] == 20 and counts[(2, 2)] == 15, unit
    assert [len(sylows(A5, p, EA)) for p in (5, 3, 2)] == [6, 10, 5], unit
    # the Sylow 2-subgroups of A_5 are exactly the five V_i: e and the double transpositions fixing i
    V = [frozenset(g for g in EA if g.is_Identity or (g.order() == 2 and g(i) == i)) for i in range(5)]
    assert all(len(Vi) == 4 for Vi in V) and len(set(V)) == 5, unit
    assert sylows(A5, 2, EA) == set(V), unit
    # the image of G acting on its six Sylow 5-subgroups: 60 even permutations, index 6 in A_6
    S5l = list(S5)
    image = set()
    for g in E:
        perm = [S5l.index(frozenset(g ** -1 * h * g for h in P)) for P in S5l]
        image.add(tuple(perm))
    assert len(image) == 60 and all(Permutation(list(q)).is_even for q in image), unit
    # the image is isomorphic to A_5: the A_5 factor (elements fixing the points 5, 6, 7 of C_3) acts
    # injectively and already gives all 60 permutations of the image
    A5_part = [g for g in E if all(g(i) == i for i in (5, 6, 7))]
    A5_image = {tuple(S5l.index(frozenset(g ** -1 * h * g for h in P)) for P in S5l) for g in A5_part}
    assert len(A5_part) == 60 and A5_image == image, unit
    assert 360 // 60 == 6, unit
    done(unit)

    unit = "x.grp.classification.simple-groups-up-to-200.08"
    assert allowed(105, 3) == [1, 7] and allowed(105, 5) == [1, 21] and allowed(105, 7) == [1, 15], unit
    assert allowed(21, 7) == [1] and allowed(35, 5) == [1] and allowed(35, 7) == [1], unit
    # the two groups of order 105 that the solution names both have a normal Sylow 7-subgroup
    c7c3 = PermutationGroup([Permutation([(i + 1) % 7 for i in range(7)]),
                             Permutation([(2 * i) % 7 for i in range(7)])])
    assert c7c3.order() == 21
    H = direct_product_on_disjoint_points(c7c3, CyclicGroup(5))
    assert H.order() == 105 and len(sylows(H, 7)) == 1, unit
    assert len(sylows(CyclicGroup(105), 7)) == 1, unit
    done(unit, "(instances: the arithmetic and two groups of order 105)")

    unit = "x.grp.classification.simple-groups-up-to-200.09"
    assert allowed(60, 5) == [1, 6] and 6 * 4 == 24, unit
    for k in (30, 20, 15, 10, 5):
        assert allowed(k, 5) == [1] or k == 30, unit
    assert [d for d in divisors(60) if d % 5 == 0 and d >= 25] == [30, 60], unit
    assert [d for d in divisors(60) if d % 5 != 0 and 1 < d < 60] == [2, 3, 4, 6, 12], unit
    # a group of order 60 with six Sylow 5-subgroups, and it is simple: A_5
    assert len(sylows(AlternatingGroup(5), 5)) == 6, unit
    done(unit, "(instances)")

    unit = "x.grp.classification.simple-groups-up-to-200.10"
    E = elements(PSL27)
    S7 = list(sylows(PSL27, 7, E))
    S3 = list(sylows(PSL27, 3, E))
    for X in S3:
        fixed = [P for P in S7 if all(frozenset(x ** -1 * h * x for h in P) == P for x in X)]
        assert len(fixed) == 2, unit
    assert 8 * 7 == 56 == 28 * 2, unit
    # no element of order 21 in S_8: cycles of lengths 3 and 7 need 10 points
    assert 3 + 7 > 8, unit
    assert {g.order() for g in E} == {1, 2, 3, 4, 7}, unit
    for P in S7:
        assert normaliser_order(PSL27, P, E) == 21, unit
    done(unit, "(instances in PSL_2(F_7): each subgroup of order 3 normalises exactly two Sylow 7-subgroups)")

    unit = "x.grp.classification.simple-groups-up-to-200.11"
    # (a) F_56 x C_3: order 168, eight Sylow 7-subgroups, a normal subgroup of order 8.
    G = direct_product_on_disjoint_points(AGL18, CyclicGroup(3))
    E = elements(G)
    assert AGL18.order() == 56 and len(E) == 168, unit
    assert len(sylows(AGL18, 7)) == 8, unit
    assert len(sylows(G, 7, E)) == 8 and len(sylows(G, 3, E)) == 1, unit
    transl = frozenset(Permutation([x ^ b for x in range(8)] + [8, 9, 10]) for b in range(8))
    assert len(transl) == 8 and conjugates(G, transl, E) == {transl}, unit
    # (b) the semilinear group of F_8: order 168, n_7 = 8, n_3 = 28, translations normal.
    E2 = elements(AGAML18)
    assert len(E2) == 168, unit
    assert len(sylows(AGAML18, 7, E2)) == 8 and len(sylows(AGAML18, 3, E2)) == 28, unit
    assert len(sylows(AGAML18, 2, E2)) == 1, unit
    tr = frozenset(PermutationGroup([Permutation([x ^ b for x in range(8)]) for b in range(1, 8)]).generate())
    assert len(tr) == 8 and conjugates(AGAML18, tr, E2) == {tr}, unit
    cent = [g for g in E2 if g * FROB == FROB * g]
    assert len(cent) == 6, unit
    assert FROB.order() == 3, unit
    assert not is_simple(AGAML18, E2) and not is_simple(G, E), unit
    done(unit)

    unit = "x.grp.classification.simple-groups-up-to-200.12"
    assert [n for n in range(201, 261) if passes(n)] == [240, 252], unit
    # 240
    assert allowed(240, 5) == [1, 6, 16] and survivors_t4(240, 5) == [16], unit
    assert allowed(240, 3) == [1, 4, 10, 16, 40] and survivors_t4(240, 3) == [10, 16, 40], unit
    assert [k for k in (10, 16, 40) if 16 % k == 0] == [16], unit
    assert 16 * 4 + 16 * 8 + 16 * 2 == 224 and 240 - 224 == 16, unit
    # 252
    assert allowed(252, 7) == [1, 36] and survivors_t4(252, 3) == [7, 28], unit
    assert 36 * 6 == 216 and 252 - 216 == 36 and 7 * 8 > 35, unit
    assert [d for d in divisors(252) if d % 9 == 0 and d >= 27] == [36, 63, 126, 252], unit
    assert all((factorial(252 // d) // 2) % 252 != 0 for d in (63, 126)), unit
    # 240: eight generators of a cyclic group of order 15; the bare count of elements of prime order
    assert sum(1 for j in range(1, 16) if gcd(j, 15) == 1) == 8 and 16 * 8 == 128, unit
    assert 40 * 2 + 16 * 4 == 144 < 240, unit
    # 252: the bare count leaves room for a Sylow 3-subgroup and a Sylow 2-subgroup
    assert 252 - 36 * 6 == 36 and 9 + 4 - 1 == 12 <= 36, unit
    # beyond 260: the orders from 261 to 360 that pass, among them 280 (Exercise 6) and 360 (A_6)
    assert [n for n in range(261, 361) if passes(n)] == [264, 280, 288, 315, 336, 351, 360], unit
    done(unit, "(instances: the survivors from 201 to 260 and the arithmetic of both arguments)")


if __name__ == "__main__":
    check_pair()
    check_filters_arithmetic()
    check_sieve_table()
    check_hand_cases()
    check_120()
    check_144()
    check_180()
    check_168_example()
    check_false_statements()
    check_exercises()
