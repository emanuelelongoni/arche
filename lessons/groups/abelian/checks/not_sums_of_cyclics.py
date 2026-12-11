"""Checks of the concrete claims in 12-not-sums-of-cyclics.md.

Run from the cluster directory: python3 checks/not_sums_of_cyclics.py
Plain Python; no sympy needed.

The groups of this lesson are infinite. Rationals are exact Fractions. An element of the product of the
groups Z/p over all primes is cut off at the primes below 200 and stored as a dict {p: residue}; a sequence
of integers is cut off at 12 terms. Each such check is a check of instances only, and the lesson marks the
unit `check=none` unless every concrete claim of the unit is reached here.
"""
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, factorial
import random

random.seed(12)


def done(unit, note=""):
    print("ok", unit + (f" ({note})" if note else ""))


def cls(x):
    """The class of the rational x in Q/Z, as a Fraction in [0, 1)."""
    x = F(x)
    return x - (x.numerator // x.denominator)


def is_int(x):
    return F(x).denominator == 1


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


PRIMES = [p for p in range(2, 200) if all(p % d for d in range(2, int(p ** 0.5) + 1))]

# ---------------------------------------------------------------------------
# grp.abelian.pair-any-two-rationals-in-one-cyclic-group
assert F(2, 3) == 8 * F(1, 12) and F(5, 4) == 15 * F(1, 12)
for a, b, c, d in product(range(-6, 7), range(1, 7), range(-6, 7), range(1, 7)):
    assert F(a, b) == a * d * F(1, b * d) and F(c, d) == b * c * F(1, b * d)
assert cls(F(2, 3) + F(3, 4)) == F(5, 12) and F(2, 3) + F(3, 4) == 1 + F(5, 12)
assert [cls(x).denominator for x in (F(5, 12), F(2, 3), F(3, 4))] == [12, 3, 4]
for n in range(2, 31):
    for a in range(1, n):
        if gcd(a, n) == 1:                       # c = a/n has order n; y = a/n^2 satisfies n y = c
            assert cls(n * F(a, n * n)) == cls(F(a, n)) and cls(n * F(a, n)) == 0
assert cls(2 * F(1, 4)) == F(1, 2)
assert not is_int(F(1, 2))                       # x/2 is not an integer multiple of x (x = 1)
done("grp.abelian.pair-any-two-rationals-in-one-cyclic-group")

# ---------------------------------------------------------------------------
# grp.abelian.properties-of-sums-of-cyclics, part 2, instances only (unit stays check=none):
# in Z/4 x Z/6 x Z/9 a non-zero element is not divisible by the order of a summand in which its
# component is not zero.
mods = (4, 6, 9)
elements = list(product(*[range(m) for m in mods]))
for a in elements:
    for i, m in enumerate(mods):
        if a[i] != 0:
            multiples = {tuple((m * b[j]) % mods[j] for j in range(3)) for b in elements}
            assert a not in multiples
# in Z, c is not divisible by |c| + 1, and not by p^(v_p(c) + 1)
for c in list(range(-40, 0)) + list(range(1, 41)):
    assert c % (abs(c) + 1) != 0
    for p in (2, 3, 5):
        assert c % p ** (vp(c, p) + 1) != 0
done("grp.abelian.properties-of-sums-of-cyclics", "instances of part 2 only")

# ---------------------------------------------------------------------------
# grp.abelian.finitely-generated-subgroups-of-q, parts 1 and 2, instances only.
def generator(fracs):
    b = reduce(lambda u, v: u * v // gcd(u, v), [f.denominator for f in fracs], 1)
    g = reduce(gcd, [int(f * b) for f in fracs], 0)
    return F(g, b)


for _ in range(300):
    fr = [F(random.randint(-30, 30), random.randint(1, 30)) for _ in range(random.randint(1, 4))]
    g = generator(fr)
    if g == 0:
        assert all(f == 0 for f in fr)
        continue
    assert all(is_int(f / g) for f in fr)        # every generator is a multiple of g
    # g is an integer combination of the generators: the integers f/g have gcd 1
    assert reduce(gcd, [int(f / g) for f in fr], 0) == 1
for a, b, c, d in product([-5, -2, 1, 3, 7], [1, 2, 9], [-4, 1, 6], [1, 5, 8]):
    assert a * c == b * c * F(a, b) == a * d * F(c, d) and a * c != 0      # part 2
done("grp.abelian.finitely-generated-subgroups-of-q", "instances of parts 1 and 2 only")

# ---------------------------------------------------------------------------
# grp.abelian.eg-subgroups-of-q-not-isomorphic: the table, on a finite sample of each Z[1/m].
def in_Zm(x, m):
    """x in Z[1/m]: every prime of the reduced denominator divides m."""
    return all(m % p == 0 for p in prime_factors(F(x).denominator))


table = {1: (2, 3, 5), 2: (1, 3, 5), 3: (2, 1, 5), 6: (1, 1, 5)}
for m, orders in table.items():
    sample = [F(a, m ** k) for a in range(-12, 13) for k in range(0, 4)]
    for p, expected in zip((2, 3, 5), orders):
        if m % p == 0:
            assert all(in_Zm(x / p, m) for x in sample)                     # pA = A on the sample
            assert expected == 1
        else:
            assert not in_Zm(F(1, p), m)                                    # 1 is not in pA
            rho = lambda x: (x.numerator * pow(x.denominator, -1, p)) % p   # A -> Z/p
            assert all((rho(x) == 0) == in_Zm(x / p, m) for x in sample)    # kernel is pA
            assert all(rho(x + y) == (rho(x) + rho(y)) % p for x in sample[::7] for y in sample[::5])
            assert {rho(x) for x in sample} == set(range(p)) and expected == p
assert not in_Zm(F(1, 2), 3) and all(in_Zm(F(a, 2 ** k) / 2, 2) for a in range(-9, 10) for k in range(5))
done("grp.abelian.eg-subgroups-of-q-not-isomorphic", "finite samples only")

# ---------------------------------------------------------------------------
# The product P of the groups Z/p, cut off at the primes below 200.
def support(x):
    return {p for p in PRIMES if x[p] % p}


def order_cut(x):
    return reduce(lambda u, v: u * v, sorted(support(x)), 1)   # each non-zero coordinate has order p


def divide_mod_T(x, n):
    """The y of part 3: y_p = n^(-1) x_p if p does not divide n, and 0 otherwise."""
    return {p: (pow(n, -1, p) * x[p]) % p if n % p else 0 for p in PRIMES}


def minus(x, n, y):
    return {p: (x[p] - n * y[p]) % p for p in PRIMES}


u = {p: 1 for p in PRIMES}

# grp.abelian.eg-dividing-modulo-finite-support
y = divide_mod_T(u, 6)
assert [y[p] for p in (2, 3, 5, 7, 11, 13, 17)] == [0, 0, 1, 6, 2, 11, 3]
assert [(6 * v) % p for v, p in ((1, 5), (6, 7), (2, 11), (11, 13), (3, 17))] == [1] * 5
assert (36, 12, 66, 18) == (5 * 7 + 1, 11 + 1, 5 * 13 + 1, 17 + 1)
r = minus(u, 6, y)
assert support(r) == {2, 3} and r[2] == 1 and r[3] == 1 and order_cut(r) == 6
assert all(u[p] != 0 for p in PRIMES)            # u is not p times anything: (p y)_p = 0
done("grp.abelian.eg-dividing-modulo-finite-support", "primes below 200")

# grp.abelian.torsion-need-not-split, instances only (unit stays check=none).
for n in range(1, 31):
    for _ in range(5):
        x = {p: random.randrange(p) for p in PRIMES}
        assert support(minus(x, n, divide_mod_T(x, n))) <= set(prime_factors(n))     # part 3
for p in PRIMES:                                 # part 2: p times anything is 0 at p
    assert all((p * v) % p == 0 for v in range(p))
for q in PRIMES[:10]:                            # Proof B: q y = u - e, and (q r)_q = 0
    yq = {p: pow(q, -1, p) if p != q else 0 for p in PRIMES}
    assert all((q * yq[p]) % p == (0 if p == q else 1) for p in PRIMES)
for m in range(1, 60):                           # part 1: m x = 0 forces x_p = 0 for p not dividing m
    assert all((m * v) % p != 0 for p in PRIMES if m % p for v in range(1, p))
done("grp.abelian.torsion-need-not-split", "instances of parts 1 to 3 and of Proof B only")

# ---------------------------------------------------------------------------
# grp.abelian.baer-specker, instances only (unit stays check=none). Sequences cut off at N = 12 terms.
N = 12


def E(k, x):
    return {n for n in range(1, N + 1) if x[n - 1] % 2 ** k}


for _ in range(200):
    # a sample element of S, cut off: the n-th term is a multiple of 2^(n // 3)
    x = [random.randint(-9, 9) * 2 ** (n // 3) for n in range(1, N + 1)]
    s = [v if v % 2 else 0 for v in x]
    yy = [(v - w) // 2 for v, w in zip(x, s)]
    assert all(v == w + 2 * z for v, w, z in zip(x, s, yy))
    assert all(E(k, yy) <= E(k + 1, x) for k in range(0, 6))
for eps in product((0, 1), repeat=N):
    if sum(eps) % 5:                             # a sample of the 4096 sequences
        continue
    x2 = [e * 2 ** n for n, e in enumerate(eps, start=1)]
    assert all(E(k, x2) <= set(range(1, k)) for k in range(0, N + 1))      # x^eps lies in S
    xf = [e * factorial(n) for n, e in enumerate(eps, start=1)]            # Proof B, Step 4
    for n in range(1, N + 1):
        assert all(xf[j - 1] % n == 0 for j in range(n, N + 1))
assert all(factorial(j) % n == 0 for n in range(1, 30) for j in range(n, 30))
done("grp.abelian.baer-specker", "instances of S = Sigma + 2S and of Step 4 of Proof B only")

# ---------------------------------------------------------------------------
# x.grp.abelian.not-sums-of-cyclics.01
assert generator([F(3, 4), F(5, 6)]) == F(1, 12) and F(5, 6) - F(3, 4) == F(1, 12)
assert (F(3, 4), F(5, 6)) == (F(9, 12), F(10, 12))
assert generator([F(4, 3), F(10, 9)]) == F(2, 9) and F(4, 3) - F(10, 9) == F(2, 9)
assert F(4, 3) == 6 * F(2, 9) and F(10, 9) == 5 * F(2, 9)
assert generator([F(6, 35), F(9, 14), F(5, 7)]) == F(1, 70)
assert (F(6, 35), F(9, 14), F(5, 7)) == (F(12, 70), F(45, 70), F(50, 70)) and gcd(gcd(12, 45), 50) == 1
assert 5 * F(50, 70) - 5 * F(45, 70) - 2 * F(12, 70) == F(1, 70)
assert F(1, 8) / F(1, 12) == F(3, 2) and not is_int(F(1, 8) / F(1, 12))
done("x.grp.abelian.not-sums-of-cyclics.01")

# x.grp.abelian.not-sums-of-cyclics.02
def killed(mods_, d):
    return sum(1 for g in product(*[range(m) for m in mods_]) if all((d * c) % m == 0 for c, m in zip(g, mods_)))


G1, G2, G3 = (12, 18, 20), (4, 4, 2, 3, 9, 5), (2, 12, 180)
assert 12 * 18 * 20 == 4320 == 4 * 4 * 2 * 3 * 9 * 5 == 2 * 12 * 180
assert (12, 18, 20) == (4 * 3, 2 * 9, 4 * 5) and (180, 12) == (4 * 9 * 5, 4 * 3)
assert 12 % 2 == 0 and 180 % 12 == 0             # 2 | 12 | 180
divisors = [d for d in range(1, 181) if 180 % d == 0]
assert [killed(G1, d) for d in divisors] == [killed(G2, d) for d in divisors] == [killed(G3, d) for d in divisors]
assert killed(G1, 2) == 8 and killed(G1, 180) == 4320
assert all(killed((m,), 2) <= 2 for m in range(1, 200))      # a cyclic group has at most two such elements
done("x.grp.abelian.not-sums-of-cyclics.02")

# x.grp.abelian.not-sums-of-cyclics.04
x4 = {p: (2 if p != 2 else 1) for p in PRIMES}
y4 = {p: (pow(5, -1, p) if p not in (2, 5) else 0) for p in PRIMES}
assert [y4[p] for p in (3, 7, 11, 13)] == [2, 3, 9, 8]
assert (10, 15, 45, 40) == (3 * 3 + 1, 2 * 7 + 1, 4 * 11 + 1, 3 * 13 + 1)
r4 = minus(x4, 10, y4)
assert support(r4) == {2, 5} and r4[2] == 1 and r4[5] == 2 and order_cut(r4) == 10
done("x.grp.abelian.not-sums-of-cyclics.04", "primes below 200")

# x.grp.abelian.not-sums-of-cyclics.12, on a sample (unit stays check=none).
def coprime_part(n):
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    return n


assert [coprime_part(n) for n in (2, 3, 4, 5, 10, 35, 36)] == [1, 1, 1, 5, 5, 35, 1]
sample6 = [F(a, 6 ** k) for a in range(-40, 41) for k in range(0, 3)]
for n1 in (5, 35, 7, 11):
    rho = lambda x: (x.numerator * pow(x.denominator, -1, n1)) % n1
    assert all((rho(x) == 0) == in_Zm(x / n1, 6) for x in sample6)          # kernel of A -> Z/n' is n'A
    assert {rho(F(c)) for c in range(n1)} == set(range(n1))
    assert all(rho(x + z) == (rho(x) + rho(z)) % n1 for x in sample6[::11] for z in sample6[::13])
assert all(in_Zm(x / 2, 6) and in_Zm(x / 3, 6) for x in sample6)
done("x.grp.abelian.not-sums-of-cyclics.12", "sample only")

# x.grp.abelian.not-sums-of-cyclics.14, cut off at n <= 12 (unit stays check=none).
M = 12
x14 = [2 ** (n // 2) % 2 ** n for n in range(1, M + 1)]
assert x14[:7] == [1, 2, 2, 4, 4, 8, 8]
for n in range(1, M + 1):
    o = next(k for k in range(1, 2 ** n + 1) if (k * x14[n - 1]) % 2 ** n == 0)
    assert o == 2 ** (n - n // 2) and 2 * (n - n // 2) >= n
    assert all((2 ** n * v) % 2 ** n == 0 for v in range(2 ** min(n, 8)))    # Step 1
for k in range(1, 7):
    y14 = [2 ** (n // 2 - k) if n >= 2 * k else 0 for n in range(1, M + 1)]
    assert all((x14[n - 1] - 2 ** k * y14[n - 1]) % 2 ** n == 0 for n in range(2 * k, M + 1))
assert all((2 * 2 ** (n - 1)) % 2 ** n == 0 for n in range(1, M + 1))        # (1, 2, 4, ...) has order 2
done("x.grp.abelian.not-sums-of-cyclics.14", "cut off at n <= 12")

# x.grp.abelian.not-sums-of-cyclics.17 (b), by search; "infinity" means "at least CAP" (unit stays check=none).
CAP = 25
squarefree = lambda n: all(n % (p * p) for p in range(2, int(n ** 0.5) + 1))
member = {
    "Z": lambda x: F(x).denominator == 1,
    "Z[1/2]": lambda x: in_Zm(x, 2),
    "R": lambda x: squarefree(F(x).denominator),
    "Q": lambda x: True,
}


def height(name, a, p):
    k = 0
    while k < CAP and member[name](F(a) / p ** (k + 1)):
        k += 1
    return k


ps = (2, 3, 5, 7, 11)
assert [height("Z", 12, p) for p in ps] == [2, 1, 0, 0, 0]
assert [height("Z[1/2]", 12, p) for p in ps] == [CAP, 1, 0, 0, 0]
assert [height("R", 1, p) for p in ps] == [1, 1, 1, 1, 1]
assert [height("Q", 1, p) for p in ps] == [CAP] * 5
for a in range(1, 40):
    for m in range(1, 40):
        for p in (2, 3, 5):
            assert height("Z", m * a, p) == height("Z", a, p) + vp(m, p)
            assert height("R", m * a, p) == height("R", a, p) + vp(m, p)
# R is closed under addition on a sample, and 1/p is not p times an element of R
smp = [F(a, b) for a in range(-6, 7) for b in range(1, 31) if squarefree(b)]
assert all(member["R"](x + z) for x in smp for z in smp[::9])
assert all(not member["R"](F(1, p * p)) for p in ps)
done("x.grp.abelian.not-sums-of-cyclics.17", "part (b) by search; the formula of (c) in Z and in R on a range")

# x.grp.abelian.not-sums-of-cyclics.18 (a), Step 3, for n <= 12 (unit stays check=none).
for n in range(1, 13):
    s_n = pow(2 ** n, -1, 3 ** n)
    t_n = (1 - s_n * 2 ** n) // 3 ** n
    assert s_n * 2 ** n + t_n * 3 ** n == 1
    for xn in range(-20, 21):
        assert xn == 2 ** n * (s_n * xn) + 3 ** n * (t_n * xn)
done("x.grp.abelian.not-sums-of-cyclics.18", "Step 3 of part (a) for n <= 12")

print("all checks passed")
