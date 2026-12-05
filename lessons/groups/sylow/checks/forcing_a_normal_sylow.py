"""Checks of the concrete claims in 07-forcing-a-normal-sylow.md.

Run from the cluster directory: python3 checks/forcing_a_normal_sylow.py
Needs sympy (pip install sympy). Points of permutation groups are numbered from 0.
"""
from itertools import product
from math import factorial, gcd

from sympy import divisors, factorint, isprime, primerange, totient
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import (AlternatingGroup, CyclicGroup, DihedralGroup,
                                              SymmetricGroup)
from sympy.combinatorics.group_constructs import DirectProduct


def done(unit):
    print("ok", unit)


# --- arithmetic ---------------------------------------------------------------------
def split(n, p):
    """Return (a, m) with n = p^a m and p not dividing m."""
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a, n


def allowed(n, p):
    """The divisors of m = n / p^a that are 1 mod p: the values of n_p the counting theorem allows."""
    _, m = split(n, p)
    return [d for d in divisors(m) if d % p == 1 % p]


def forced(n, p):
    """n is forced at p: p divides n and 1 is the only divisor of m that is 1 mod p."""
    assert n % p == 0
    return allowed(n, p) == [1]


def forced_primes(n):
    return sorted(p for p in factorint(n) if forced(n, p))


def prime_power(n):
    return len(factorint(n)) == 1


def unforced(n):
    return n > 1 and not prime_power(n) and forced_primes(n) == []


def vp(n, p):
    return split(n, p)[0]


# --- groups -------------------------------------------------------------------------
def elements(G):
    return list(G.generate())


def sylows(G, p):
    """The set of Sylow p-subgroups of G, each as a frozenset of elements (via conjugates of one)."""
    P = frozenset(G.sylow_subgroup(p).generate())
    elts = elements(G)
    return {frozenset(g * x * g ** -1 for x in P) for g in elts}


def n_p(G, p):
    return len(sylows(G, p))


def core(G, H):
    """The intersection of the conjugates of the subgroup H (a frozenset of elements)."""
    out = set(H)
    for g in elements(G):
        out &= {g * x * g ** -1 for x in H}
    return frozenset(out)


def subgroup_elements(gens):
    return frozenset(PermutationGroup(gens).generate())


def affine_group(points, add, mul, multipliers):
    """Permutations x -> a x + b of a finite ring given by its list of points, add and mul,
    with a in `multipliers` (generators) and b in `points`."""
    index = {x: i for i, x in enumerate(points)}
    gens = []
    for b in points:
        gens.append(Permutation([index[add(x, b)] for x in points]))
    for a in multipliers:
        gens.append(Permutation([index[mul(a, x)] for x in points]))
    return PermutationGroup(gens)


# F_p^k as tuples; multiplication by a matrix or by a field element given as a function.
def vec_add(p):
    return lambda x, y: tuple((u + v) % p for u, v in zip(x, y))


def poly_field(p, modulus):
    """F_{p^k} = F_p[t]/(modulus), modulus monic of degree k given by its lower coefficients
    c_0, ..., c_{k-1} (so t^k = -(c_0 + c_1 t + ...)). Elements are coefficient tuples."""
    k = len(modulus)

    def mul(x, y):
        prod = [0] * (2 * k - 1)
        for i, u in enumerate(x):
            for j, v in enumerate(y):
                prod[i + j] = (prod[i + j] + u * v) % p
        for d in range(2 * k - 2, k - 1, -1):
            c = prod[d]
            if c:
                prod[d] = 0
                for i in range(k):
                    prod[d - k + i] = (prod[d - k + i] - c * modulus[i]) % p
        return tuple(prod[:k])

    points = list(product(range(p), repeat=k))
    return points, vec_add(p), mul


def element_of_order(points, mul, one, order):
    for x in points:
        if x == tuple([0] * len(x)):
            continue
        y, k = x, 1
        while y != one:
            y, k = mul(y, x), k + 1
        if k == order:
            return x
    raise AssertionError("no element of that order")


# =====================================================================================
# grp.sylow.pair-order-15-and-order-12
assert allowed(15, 3) == [1] and allowed(15, 5) == [1]
assert allowed(12, 3) == [1, 4] and allowed(12, 2) == [1, 3]
A4, D6 = AlternatingGroup(4), DihedralGroup(6)
assert A4.order() == 12 and D6.order() == 12
assert n_p(A4, 3) == 4 and n_p(A4, 2) == 1
assert n_p(D6, 2) == 3 and n_p(D6, 3) == 1
C15 = CyclicGroup(15)
assert n_p(C15, 3) == 1 and n_p(C15, 5) == 1
done("grp.sylow.pair-order-15-and-order-12")

# grp.sylow.arithmetic-condition: the two descriptions agree (for every n <= 2000 and p | n)
for n in range(2, 2001):
    for p in factorint(n):
        a, m = split(n, p)
        no_1_plus_kp = all(m % (1 + k * p) != 0 for k in range(1, m + 1))
        assert forced(n, p) == no_1_plus_kp
assert forced_primes(15) == [3, 5] and forced_primes(12) == []
done("grp.sylow.arithmetic-condition")

# grp.sylow.index-below-p: every divisor of m is at most m < p; and the m in the list of orders
for p in primerange(2, 60):
    for m in range(1, p):
        for a in range(1, 4):
            assert forced(p ** a * m, p)
done("grp.sylow.index-below-p")

# grp.sylow.order-p-times-q-power: n_q divides p and p < q
for q in primerange(3, 60):
    for p in primerange(2, q):
        for k in range(1, 4):
            assert forced(p * q ** k, q)
done("grp.sylow.order-p-times-q-power")

# grp.sylow.normal-core-of-a-sylow: the numbers used in the text
assert vp(factorial(4), 3) == 1 and vp(factorial(4), 2) == 3
assert vp(factorial(6), 5) == 1 and vp(factorial(4), 5) == 0
done("grp.sylow.normal-core-of-a-sylow (arithmetic only)")

# --- grp.sylow.eg-order-75 --------------------------------------------------------------
assert 75 == 3 * 5 ** 2
assert allowed(75, 5) == [1] and allowed(75, 3) == [1, 25]
assert min(factorint(75)) == 3
assert n_p(CyclicGroup(75), 3) == 1  # the value n_3 = 25 is checked with Exercise 6 below
done("grp.sylow.eg-order-75")

# --- grp.sylow.eg-order-85 --------------------------------------------------------------
assert 85 == 5 * 17 and allowed(85, 17) == [1] and allowed(85, 5) == [1]
assert 16 % 5 != 0 and forced_primes(85) == [5, 17]
done("grp.sylow.eg-order-85")

# --- grp.sylow.eg-order-9982 ------------------------------------------------------------
assert 9982 == 2 * 7 * 23 * 31 and 9982 // 7 == 1426 == 2 * 23 * 31
assert divisors(1426) == [1, 2, 23, 31, 46, 62, 713, 1426]
assert [d % 7 for d in divisors(1426)] == [1, 2, 2, 3, 4, 6, 6, 5]
assert forced(9982, 7)
assert not isprime(1426) and vp(factorial(1426), 7) > 0
done("grp.sylow.eg-order-9982")

# --- grp.sylow.eg-unforced-orders -------------------------------------------------------
UNF = [n for n in range(1, 10001) if unforced(n)]
assert UNF[:7] == [12, 24, 30, 36, 48, 56, 60]
assert UNF[:12] == [12, 24, 30, 36, 48, 56, 60, 72, 80, 90, 96, 105]
assert len(UNF) == 569
assert len([n for n in UNF if n < 10000]) == 568 and 10000 in UNF
assert len([n for n in UNF if n <= 100]) == 11
assert 10000 == 2 ** 4 * 5 ** 4 and allowed(10000, 2) == [1, 5, 25, 125, 625]
assert allowed(10000, 5) == [1, 16]
odd_unforced = [n for n in UNF if n % 2 == 1]
assert odd_unforced[:3] == [105, 315, 351]
assert 7 % 3 == 1 and 21 % 5 == 1 and 15 % 7 == 1 and 5 % 2 == 1 and 16 % 5 == 1
done("grp.sylow.eg-unforced-orders")

# --- grp.sylow.eg-order-561 -------------------------------------------------------------
assert 561 == 3 * 11 * 17
assert allowed(561, 17) == [1] and allowed(561, 11) == [1] and allowed(561, 3) == [1, 187]
assert divisors(187) == [1, 11, 17, 187] and [d % 3 for d in divisors(187)] == [1, 2, 2, 1]
assert totient(187) == 160 and 160 % 3 != 0
assert 10 % 3 != 0 and 16 % 3 != 0 and 16 % 11 != 0
assert gcd(561, totient(561)) == 1
done("grp.sylow.eg-order-561")

# --- grp.sylow.false-unforced-means-not-normal ------------------------------------------
assert unforced(30) and allowed(30, 5) == [1, 6] and allowed(30, 3) == [1, 10]
assert allowed(30, 2) == [1, 3, 5, 15]
assert 6 * 4 + 10 * 2 == 44 > 30 and 4 % 3 != 0 and allowed(15, 3) == [1] and allowed(15, 5) == [1]
G30 = {"C30": CyclicGroup(30), "D15": DihedralGroup(15),
       "S3xC5": DirectProduct(SymmetricGroup(3), CyclicGroup(5)),
       "D5xC3": DirectProduct(DihedralGroup(5), CyclicGroup(3))}
n2 = {}
for name, G in G30.items():
    assert G.order() == 30
    assert n_p(G, 3) == 1 and n_p(G, 5) == 1
    n2[name] = n_p(G, 2)
assert n2 == {"C30": 1, "D15": 15, "S3xC5": 3, "D5xC3": 5}
done("grp.sylow.false-unforced-means-not-normal")

# --- grp.sylow.false-prime-factors-below-p ----------------------------------------------
assert allowed(12, 3) == [1, 4] and n_p(A4, 3) == 4
S3 = SymmetricGroup(3)
assert n_p(S3, 2) == 3  # order 6 = 2 * 3, m = 3 > p = 2
# smallest witness: below 12, p^a m with m > 1 and every prime factor of m below p forces m < p,
# and the cases are exactly 6 at 3 and 10 at 5
cases = []
for n in range(2, 12):
    for p in factorint(n):
        a, m = split(n, p)
        if m > 1 and all(r < p for r in factorint(m)):
            assert m < p
            cases.append((n, p))
assert cases == [(6, 3), (10, 5)]
done("grp.sylow.false-prime-factors-below-p")

# --- grp.sylow.false-larger-prime-to-a-power --------------------------------------------
assert 12 == 2 ** 2 * 3 and n_p(A4, 3) == 4 and n_p(S3, 2) == 3
# smallest witness: every order p^j q^k < 12 with primes p < q has j = 1
for n in range(2, 12):
    f = factorint(n)
    if len(f) == 2:
        assert f[min(f)] == 1
done("grp.sylow.false-larger-prime-to-a-power")

# --- grp.sylow.false-index-a-prime-not-smallest ----------------------------------------
H = subgroup_elements([Permutation([[0, 1]], size=3)])
assert len(H) == 2 and len(core(S3, H)) == 1 and S3.order() // len(H) == 3
t12, t13 = Permutation([[0, 1]], size=3), Permutation([[0, 2]], size=3)
assert t13 * t12 * t13 == Permutation([[1, 2]], size=3)  # (1 3)(1 2)(1 3) = (2 3), points from 0
assert gcd(6, factorial(3)) == 6 and min(factorint(6)) == 2
done("grp.sylow.false-index-a-prime-not-smallest")

# --- grp.sylow.false-factorial-converse -------------------------------------------------
C6 = CyclicGroup(6)
g = C6.generators[0]
H = subgroup_elements([g ** 3])
assert len(H) == 2 and 6 % 2 == 0 and factorial(3) % 6 == 0 and core(C6, H) == H
# smallest witness: orders 2, 3, 5 are prime (no proper non-trivial subgroup); in order 4 the index is 2
# and 4 does not divide 2!
assert all(isprime(n) for n in (2, 3, 5)) and factorial(2) % 4 != 0
done("grp.sylow.false-factorial-converse")

# =====================================================================================
# Exercises
# --- x.grp.sylow.forcing-a-normal-sylow.01 ----------------------------------------------
assert forced_primes(45) == [3, 5] and forced_primes(63) == [7]
assert forced_primes(100) == [5] and forced_primes(108) == []
assert allowed(63, 3) == [1, 7] and allowed(100, 2) == [1, 5, 25] and allowed(108, 2) == [1, 3, 9, 27]
assert allowed(108, 3) == [1, 4]
done("x.grp.sylow.forcing-a-normal-sylow.01")

# --- x.grp.sylow.forcing-a-normal-sylow.02 ----------------------------------------------
assert allowed(9982, 23) == [1] and allowed(9982, 31) == [1]
assert 9982 // 2 == 4991 == 7 * 23 * 31
assert allowed(9982, 2) == [1, 7, 23, 31, 161, 217, 713, 4991]
assert divisors(434) == [1, 2, 7, 14, 31, 62, 217, 434] and divisors(322) == [1, 2, 7, 14, 23, 46, 161, 322]
assert [d % 23 for d in divisors(434)] == [1, 2, 7, 14, 8, 16, 10, 20]
assert [d % 31 for d in divisors(322)] == [1, 2, 7, 14, 23, 15, 6, 12]
# (b): |P_7 P_23| = 161, |N| = 161 * 31 = 4991 since gcd(161, 31) = 1, index 2; orders of the generators
assert 7 * 23 == 161 and gcd(7, 23) == 1 and gcd(161, 31) == 1 and 161 * 31 == 4991
assert 9982 // 4991 == 2 and 9982 % 4991 == 0
# an instance: in Z/9982, elements of orders 7, 23 and 31 add to one of order 4991
x7, x23, x31 = 9982 // 7, 9982 // 23, 9982 // 31
order = lambda x: 9982 // gcd(x, 9982)
assert (order(x7), order(x23), order(x31)) == (7, 23, 31)
assert order((x7 + x23) % 9982) == 161 and order((x7 + x23 + x31) % 9982) == 4991
done("x.grp.sylow.forcing-a-normal-sylow.02")

# --- x.grp.sylow.forcing-a-normal-sylow.03 ----------------------------------------------
# the missing step: for primes p < q, the divisors of p are 1 and p, and 0 < p - 1 < q, so p is not 1 mod q
for q in primerange(3, 2000):
    for p in primerange(2, q):
        assert divisors(p) == [1, p] and 0 < p - 1 < q and p % q != 1
done("x.grp.sylow.forcing-a-normal-sylow.03")

# --- x.grp.sylow.forcing-a-normal-sylow.04 ----------------------------------------------
for n in range(2, 1500):
    for p in factorint(n):
        if forced(n, p):
            for d in divisors(n):
                if d % p == 0:
                    assert forced(d, p)
assert forced(15, 5) and not forced(30, 5)
done("x.grp.sylow.forcing-a-normal-sylow.04")

# --- the affine groups used in Exercises 5, 6 and 16 ------------------------------------
# F_16 = F_2[t]/(t^4 + t + 1), F_27 = F_3[t]/(t^3 - t - 1) (lower coefficients of the modulus).
F16, add16, mul16 = poly_field(2, (1, 1, 0, 0))
one16 = (1, 0, 0, 0)
z5 = element_of_order(F16, mul16, one16, 5)
G80 = affine_group(F16, add16, mul16, [z5])
F27, add27, mul27 = poly_field(3, (2, 2, 0))  # t^3 = -(2 + 2t) = 1 + t
one27 = (1, 0, 0)
z13 = element_of_order(F27, mul27, one27, 13)
G351 = affine_group(F27, add27, mul27, [z13])

# --- x.grp.sylow.forcing-a-normal-sylow.05 ----------------------------------------------
assert allowed(80, 5) == [1, 16] and 15 % 5 == 0
assert G80.order() == 80 and n_p(G80, 5) == 16 and n_p(G80, 2) == 1
# F_2[t]/(t^4 + t + 1) is a field: t^4 + t + 1 has no root in F_2, the only irreducible quadratic
# over F_2 is t^2 + t + 1, its square is t^4 + t^2 + 1, and every non-zero element is invertible
assert all((x ** 4 + x + 1) % 2 == 1 for x in (0, 1))
quads = [(c0, c1) for c0 in range(2) for c1 in range(2) if all((x * x + c1 * x + c0) % 2 for x in (0, 1))]
assert quads == [(1, 1)]
sq = [0] * 5
for i, u in enumerate((1, 1, 1)):
    for j, w in enumerate((1, 1, 1)):
        sq[i + j] = (sq[i + j] + u * w) % 2
assert sq == [1, 0, 1, 0, 1] and sq != [1, 1, 0, 0, 1]
zero16 = (0, 0, 0, 0)
assert len(F16) == 16 and all(any(mul16(x, y) == one16 for y in F16) for x in F16 if x != zero16)
done("x.grp.sylow.forcing-a-normal-sylow.05")

# --- x.grp.sylow.forcing-a-normal-sylow.06 ----------------------------------------------
F5sq = list(product(range(5), repeat=2))
A = lambda v: ((-v[1]) % 5, (v[0] - v[1]) % 5)  # the matrix with columns (0, 1), (-1, -1)
v = (1, 0)
assert A(A(A(v))) == v and A((0, 1)) == (4, 4) and A(A(A((0, 1)))) == (0, 1)
assert [w for w in F5sq if A(w) == w] == [(0, 0)]
G75 = affine_group(F5sq, vec_add(5), lambda a, x: a(x), [A])
assert G75.order() == 75
assert n_p(G75, 3) == 25 and n_p(G75, 5) == 1  # also grp.sylow.eg-order-75: n_3 = 25 happens
P5 = next(iter(sylows(G75, 5)))
assert all(x ** 5 == Permutation(list(range(25))) for x in P5)  # the Sylow 5-subgroup has exponent 5
assert (0 - 1) % 5 == 4 and (1 - 1 + 1) % 5 == 1  # x^2 + x + 1 has no root mod 5
assert [x for x in range(5) if (x * x + x + 1) % 5 == 0] == []
done("x.grp.sylow.forcing-a-normal-sylow.06")

# --- x.grp.sylow.forcing-a-normal-sylow.07 ----------------------------------------------
assert totient(25) == 20 and 20 % 3 != 0 and allowed(75, 5) == [1]
done("x.grp.sylow.forcing-a-normal-sylow.07 (arithmetic only)")

# --- x.grp.sylow.forcing-a-normal-sylow.08 ----------------------------------------------
assert allowed(45, 3) == [1] and allowed(45, 5) == [1]
done("x.grp.sylow.forcing-a-normal-sylow.08 (arithmetic only)")

# --- x.grp.sylow.forcing-a-normal-sylow.09 ----------------------------------------------
C3A4 = DirectProduct(CyclicGroup(3), AlternatingGroup(4))
assert C3A4.order() == 36 and n_p(C3A4, 3) == 4
S = next(iter(sylows(C3A4, 3)))
assert len(S) == 9 and len(core(C3A4, S)) == 3
assert factorial(4) == 24 and 36 % 24 != 0 and gcd(36, 24) == 12
done("x.grp.sylow.forcing-a-normal-sylow.09")

# --- x.grp.sylow.forcing-a-normal-sylow.10 ----------------------------------------------
# line C fails for m = 4, p = 7 (m < p but m does not divide p - 1); p does not divide m! when m < p;
# line H: [G : K] = m and n_p = 1 differ exactly when m > 1
assert 4 < 7 and 6 % 4 != 0
for p in primerange(2, 200):
    for m in range(1, p):
        assert factorial(m) % p != 0
# an instance with m = 4 > 1: in C_28 at p = 7, K = S has index 4 while n_7 = 1
C28 = CyclicGroup(28)
S = next(iter(sylows(C28, 7)))
assert len(S) == 7 and core(C28, S) == S and 28 // len(core(C28, S)) == 4 and n_p(C28, 7) == 1
done("x.grp.sylow.forcing-a-normal-sylow.10")

# --- x.grp.sylow.forcing-a-normal-sylow.11 ----------------------------------------------
assert 108 == 4 * 27 and vp(factorial(4), 3) == 1 and 108 % 24 != 0
C3sqA4 = DirectProduct(CyclicGroup(3), CyclicGroup(3), AlternatingGroup(4))
assert C3sqA4.order() == 108 and n_p(C3sqA4, 3) == 4
S = next(iter(sylows(C3sqA4, 3)))
assert len(S) == 27 and len(core(C3sqA4, S)) == 9
C108 = CyclicGroup(108)
S = next(iter(sylows(C108, 3)))
assert len(core(C108, S)) == 27
done("x.grp.sylow.forcing-a-normal-sylow.11")

# --- x.grp.sylow.forcing-a-normal-sylow.12 ----------------------------------------------
assert allowed(48, 2) == [1, 3] and 48 % factorial(3) == 0 and 48 % 16 == 0
S4C2 = DirectProduct(SymmetricGroup(4), CyclicGroup(2))
assert S4C2.order() == 48 and n_p(S4C2, 2) == 3
Ps = list(sylows(S4C2, 2))
inter = Ps[0] & Ps[1] & Ps[2]
assert len(inter) == 8 and core(S4C2, Ps[0]) == inter
# GL_2(F_3) acting on the 8 non-zero vectors of F_3^2
vecs = [w for w in product(range(3), repeat=2) if w != (0, 0)]
idx = {w: i for i, w in enumerate(vecs)}


def matperm(a, b, c, d):
    return Permutation([idx[((a * x + b * y) % 3, (c * x + d * y) % 3)] for x, y in vecs])


GL23 = PermutationGroup([matperm(1, 1, 0, 1), matperm(0, 1, 1, 0), matperm(2, 0, 0, 1)])
assert GL23.order() == 48 and n_p(GL23, 2) == 3
Ps = list(sylows(GL23, 2))
assert len(Ps[0] & Ps[1] & Ps[2]) == 8
done("x.grp.sylow.forcing-a-normal-sylow.12")

# --- x.grp.sylow.forcing-a-normal-sylow.13 ----------------------------------------------
assert allowed(33, 3) == [1] and allowed(33, 11) == [1]
assert allowed(51, 3) == [1] and allowed(51, 17) == [1]
assert totient(187) == 10 * 16 == 160 and 160 % 3 != 0
assert 11 % 3 == 2 and 3 % 11 != 1 and 17 % 3 == 2 and 3 % 17 != 1
assert 561 // 17 == 33 and 561 // 11 == 51 and 561 // 187 == 3
done("x.grp.sylow.forcing-a-normal-sylow.13 (arithmetic only)")

# --- x.grp.sylow.forcing-a-normal-sylow.14 ----------------------------------------------
for p in primerange(2, 20000):
    vals = [d for d in divisors(4 * p + 1) if d % p == 1 % p]
    if p == 2:
        assert vals == [1, 3, 9]
    else:
        assert vals == [1, 4 * p + 1]
assert (2 + 1) ** 2 == 4 * 2 + 1
D9, S3C3, C18 = DihedralGroup(9), DirectProduct(SymmetricGroup(3), CyclicGroup(3)), CyclicGroup(18)
assert D9.order() == S3C3.order() == C18.order() == 18
assert n_p(D9, 2) == 9 and n_p(S3C3, 2) == 3 and n_p(C18, 2) == 1
G39 = affine_group(list(range(13)), lambda x, y: (x + y) % 13, lambda a, x: (a * x) % 13, [3])
assert G39.order() == 39 and n_p(G39, 3) == 13 and pow(3, 3, 13) == 1
assert isprime(13) and 4 * 3 + 1 == 13
# order 105: n_5 in {1, 21}, n_7 in {1, 15}; both large would need 21*4 + 15*6 elements
assert allowed(105, 5) == [1, 21] and allowed(105, 7) == [1, 15] and allowed(105, 3) == [1, 7]
assert 21 * 4 + 15 * 6 == 174 > 105
assert allowed(35, 5) == [1] and allowed(35, 7) == [1] and min(factorint(105)) == 3
done("x.grp.sylow.forcing-a-normal-sylow.14")

# --- x.grp.sylow.forcing-a-normal-sylow.15 ----------------------------------------------
assert UNF[0] == 12 and all(prime_power(n) or forced_primes(n) for n in range(2, 12))
assert 4 * 2 == 8 and 12 - 8 == 4
S4 = SymmetricGroup(4)
assert n_p(S4, 2) == 3 and n_p(S4, 3) == 4
assert all(prime_power(n) or forced_primes(n) for n in range(2, 24) if n != 12)
assert not prime_power(12) and forced_primes(12) == []
done("x.grp.sylow.forcing-a-normal-sylow.15")

# --- x.grp.sylow.forcing-a-normal-sylow.16 ----------------------------------------------
# instances of the construction F_{q^j} x| C_{p^a} (x C_{q^(b-j)}): the Sylow p-subgroup is not normal
assert n_p(G351, 13) == 27 and G351.order() == 351 and allowed(351, 13) == [1, 27]
assert n_p(G80, 5) == 16
assert n_p(A4, 3) == 4 and n_p(S3C3, 2) == 3
# p = 2, q = 3, a = j = 1: F_3 x| C_2 with the generator acting by -1 is the affine group x -> +-x + b
# on Z/3, which has order 6 and is not abelian, so it is S_3; times C_3 it is S_3 x C_3
F3aff = affine_group(list(range(3)), lambda x, y: (x + y) % 3, lambda a, x: (a * x) % 3, [2])
assert F3aff.order() == 6 and not F3aff.is_abelian
assert n_p(DirectProduct(F3aff, CyclicGroup(3)), 2) == 3
# a case with a = 2: C_3 x| C_4, the generator of C_4 acting by inversion, on the pairs (x, y) in Z/3 x Z/4
pairs = list(product(range(3), range(4)))
pidx = {w: i for i, w in enumerate(pairs)}
t = Permutation([pidx[((x + 1) % 3, y)] for x, y in pairs])
c = Permutation([pidx[((-x) % 3, (y + 1) % 4)] for x, y in pairs])
Dic3 = PermutationGroup([t, c])
assert Dic3.order() == 12 and c.order() == 4 and n_p(Dic3, 2) == 3
# the converse fails for m = 6 (order 30, p = 5): see the false statement above
for p in primerange(2, 40):
    for q in primerange(2, 40):
        if q == p:
            continue
        for b in range(1, 4):
            m = q ** b
            j = next((j for j in range(1, b + 1) if q ** j % p == 1), None)
            assert forced(p * m, p) == (j is None)
done("x.grp.sylow.forcing-a-normal-sylow.16")
