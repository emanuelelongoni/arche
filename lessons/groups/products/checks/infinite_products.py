"""Checks of the concrete claims in 06-infinite-products-and-direct-sums.md.

Run from the cluster directory: python3 checks/infinite_products.py
Plain Python. The lesson is about infinite products and sums; a script can only look at
finitely many coordinates. Each check below says which finite truncation, or which exact
computation, stands in for the claim in the lesson. Permutations are tuples p with p[i]
the image of i; points are numbered from 0 here and from 1 in the lesson. Products compose
right to left, as in the lesson: mul(p, q) applies q first.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm, prod


def done(unit):
    print("ok", unit)


def mul(p, q):
    """The product p q: apply q first, then p."""
    return tuple(p[q[i]] for i in range(len(q)))


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def cycle(n, *pts):
    """The cycle (pts[0] pts[1] ...) on points 1..n, written with the lesson's numbering."""
    img = list(range(n))
    for a, b in zip(pts, pts[1:] + pts[:1]):
        img[a - 1] = b - 1
    return tuple(img)


def order_perm(p):
    e = tuple(range(len(p)))
    k, q = 1, p
    while q != e:
        q, k = mul(p, q), k + 1
    return k


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


# --- grp.products.pair-binary-sequences -------------------------------------------------
# Truncation: subsets of {1, ..., n} for n <= 10. The code S -> sum of 2^(i-1) over i in S
# is a bijection onto {0, ..., 2^n - 1}, and symmetric difference becomes XOR.
for n in range(0, 11):
    subsets = [frozenset(c) for k in range(n + 1) for c in combinations(range(1, n + 1), k)]
    code = {S: sum(2 ** (i - 1) for i in S) for S in subsets}
    assert sorted(code.values()) == list(range(2 ** n))
    for S in subsets[:40]:
        for T in subsets[:40]:
            assert code[S ^ T] == code[S] ^ code[T]
# Codes of the subsets with elements 1, 3 and with element 4, used in the text.
assert sum(2 ** (i - 1) for i in (1, 3)) == 5 and sum(2 ** (i - 1) for i in (4,)) == 8
# The diagonal sequence differs from each listed sequence at the diagonal place
# (checked on 200 pseudo-random lists of 30 sequences, truncated to 30 places).
seed = 7
for trial in range(200):
    rows = []
    for r in range(30):
        row = []
        for c in range(30):
            seed = (seed * 1103515245 + 12345) % 2 ** 31
            row.append(seed % 2)
        rows.append(row)
    diag = [1 - rows[k][k] for k in range(30)]
    assert all(diag != rows[k] for k in range(30))
done("grp.products.pair-binary-sequences")


# --- grp.products.eg-functions-into-a-group ----------------------------------------------
# G = S_3 and X = {1, 2}: the 36 functions X -> S_3 under pointwise product form a group,
# and f -> (f(1), f(2)) is an isomorphism onto S_3 x S_3.
S3 = list(permutations(range(3)))
e3 = tuple(range(3))
funcs = [dict(zip((1, 2), v)) for v in product(S3, repeat=2)]
assert len(funcs) == 36


def pmul(f, g):
    return {x: mul(f[x], g[x]) for x in f}


const_e = {1: e3, 2: e3}
for f in funcs:
    assert pmul(f, const_e) == f == pmul(const_e, f)
    finv = {x: inv(f[x]) for x in f}
    assert pmul(f, finv) == const_e
    for g in funcs[:12]:
        h = pmul(f, g)
        assert (h[1], h[2]) == (mul(f[1], g[1]), mul(f[2], g[2]))
        for k in funcs[:6]:
            assert pmul(pmul(f, g), k) == pmul(f, pmul(g, k))
done("grp.products.eg-functions-into-a-group")


# --- grp.products.eg-supports -------------------------------------------------------------
v = (0, 4, 5, 0)
assert {i + 1 for i, x in enumerate(v) if x != 0} == {2, 3}
# Truncation to positions 1..200 of the two sequences of non-zero rationals.
N = 200
a = {k: Fraction(k) if k % 2 == 0 else Fraction(1) for k in range(1, N + 1)}
b = {k: Fraction(1) for k in range(1, N + 1)}
b[3], b[5] = Fraction(2), Fraction(3)
assert [b[k] for k in range(1, 8)] == [1, 1, 2, 1, 3, 1, 1]
assert {k for k in a if a[k] != 1} == {k for k in range(1, N + 1) if k % 2 == 0}
assert {k for k in b if b[k] != 1} == {3, 5}
ab = {k: a[k] * b[k] for k in a}
assert [ab[k] for k in range(1, 7)] == [1, 2, 2, 4, 3, 6]
assert {k for k in ab if ab[k] != 1} == {k for k in range(1, N + 1) if k % 2 == 0} | {3, 5}
binv = {k: 1 / b[k] for k in b}
assert binv[3] == Fraction(1, 2) and binv[5] == Fraction(1, 3)
assert {k for k in binv if binv[k] != 1} == {3, 5}
done("grp.products.eg-supports")


# --- grp.products.eg-roots-of-unity --------------------------------------------------------
# Roots of unity are written as fractions x in [0, 1), standing for exp(2 pi i x).
# The instance in the text: 1/12 = 3/4 + 1/3 modulo 1, with 3/4 of order 4 and 1/3 of order 3.
assert (Fraction(3, 4) + Fraction(1, 3)) % 1 == Fraction(1, 12)
assert Fraction(3, 4).denominator == 4 and Fraction(1, 3).denominator == 3
# For every root of unity of order n <= 60: exactly one way to write it as a sum of
# roots of unity of p-power order, one for each prime p dividing n (exact arithmetic).
for n in range(1, 61):
    ps = [p for p in primes_upto(n) if n % p == 0]
    pp = {p: p ** max(k for k in range(1, 8) if n % p ** k == 0) for p in ps}
    for k in range(n):
        if gcd(k, n) != 1:
            continue
        x = Fraction(k, n)
        choices = [[Fraction(j, pp[p]) for j in range(pp[p])] for p in ps]
        sols = [c for c in product(*choices) if sum(c, Fraction(0)) % 1 == x]
        assert len(sols) == 1
        # each part has order exactly the full prime power, since x has order n
        assert all(Fraction(s).denominator == pp[p] for s, p in zip(sols[0], ps))
done("grp.products.eg-roots-of-unity")


# --- grp.products.false-sum-is-coproduct-of-groups ----------------------------------------
c123 = cycle(3, 1, 2, 3)
t12 = cycle(3, 1, 2)
assert order_perm(c123) == 3 and order_perm(t12) == 2
assert mul(c123, t12) == cycle(3, 1, 3)
assert mul(t12, c123) == cycle(3, 2, 3)
assert mul(c123, t12) != mul(t12, c123)
# S_3 has no element of order 6, so no element generates a cyclic group containing both.
assert max(order_perm(p) for p in S3) == 3
# (1 2 3) and (1 2) generate S_3.
gen = {e3}
while True:
    bigger = gen | {mul(g, h) for g in gen for h in (c123, t12)}
    if bigger == gen:
        break
    gen = bigger
assert gen == set(S3)
# In C_3 x C_2, written additively, (1, 1) has order 6, so C_3 x C_2 is cyclic.
assert min(m for m in range(1, 7) if (m * 1) % 3 == 0 and (m * 1) % 2 == 0) == 6
done("grp.products.false-sum-is-coproduct-of-groups")


# --- grp.products.false-product-of-torsion-is-torsion --------------------------------------
# The element (1, 1, 1, ...) of the product of Z/n, n >= 1: its m-th multiple has entry
# m mod (m + 1) = m != 0 in place m + 1 (checked for m up to 5000).
for m in range(1, 5001):
    assert m % (m + 1) != 0
done("grp.products.false-product-of-torsion-is-torsion")


# --- x.grp.products.infinite-products-and-direct-sums.04 ------------------------------------
# The product of Z/n, n >= 1, truncated to n <= 400.
M = 400
x = {n: (1 % n if n in (2, 3, 4) else 0) for n in range(1, M + 1)}
y = {n: (n // 2 if n % 2 == 0 else 0) for n in range(1, M + 1)}
z = {n: 1 % n for n in range(1, M + 1)}
assert {n for n in x if x[n]} == {2, 3, 4}
assert {n for n in y if y[n]} == {n for n in range(2, M + 1) if n % 2 == 0}
assert {n for n in z if z[n]} == set(range(2, M + 1))


def order_of(seq, bound):
    for m in range(1, bound + 1):
        if all((m * seq[n]) % n == 0 for n in seq):
            return m
    return None


assert order_of(x, 100) == 12 == lcm(2, 3, 4)
assert order_of(y, 100) == 2
assert order_of(z, M - 1) is None  # on the truncation, no m < 400 kills z
done("x.grp.products.infinite-products-and-direct-sums.04")


# --- x.grp.products.infinite-products-and-direct-sums.12 ------------------------------------
# Part (b): for f in the product of Z/p over primes p and n >= 1, put g(p) = f(p)/n mod p
# when p does not divide n, and g(p) = 0 otherwise. Then n g - f vanishes at every p not
# dividing n. Checked on primes p < 200 for n <= 60 and pseudo-random f.
P = primes_upto(200)
seed = 11
for n in range(1, 61):
    seed = (seed * 1103515245 + 12345) % 2 ** 31
    f = {p: (seed // p) % p for p in P}
    g = {p: (f[p] * pow(n, -1, p)) % p if n % p else 0 for p in P}
    d = {p: (n * g[p] - f[p]) % p for p in P}
    assert {p for p in P if d[p]} <= {p for p in P if n % p == 0}
# Part (a): an element supported on a finite set S of primes has order the product of S.
for S in [(2,), (2, 3), (3, 5, 7), (2, 3, 5, 7, 11)]:
    elt = {p: (1 if p in S else 0) for p in P}
    assert order_of(elt, 3000) == prod(S)
done("x.grp.products.infinite-products-and-direct-sums.12")


# --- x.grp.products.infinite-products-and-direct-sums.14 ------------------------------------
# Every element of A_5 is a commutator x y x^-1 y^-1 with x, y in A_5.
def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j, length = p[j], length + 1
            s *= (-1) ** (length - 1)
    return s


A5 = [p for p in permutations(range(5)) if sign(p) == 1]
assert len(A5) == 60
comms = {mul(mul(a_, b_), mul(inv(a_), inv(b_))) for a_ in A5 for b_ in A5}
assert comms == set(A5)
done("x.grp.products.infinite-products-and-direct-sums.14")


# --- x.grp.products.infinite-products-and-direct-sums.18 ------------------------------------
# Truncation to the first n coordinates, n <= 12, over F_2 (vectors as bit masks):
# a_i = bit i-1; b_1 = a_1 and b_i = a_(i-1) + a_i.
for n in range(1, 13):
    A = [1 << (i - 1) for i in range(1, n + 1)]
    B = [A[0]] + [A[i - 2] ^ A[i - 1] for i in range(2, n + 1)]
    # a_m = b_1 + ... + b_m
    acc = 0
    for m in range(1, n + 1):
        acc ^= B[m - 1]
        assert acc == A[m - 1]
    # every non-empty sum of distinct b's is non-zero, and has a 1 in place max(T)
    if n <= 10:
        for mask in range(1, 2 ** n):
            T = [i for i in range(n) if mask >> i & 1]
            s = 0
            for i in T:
                s ^= B[i]
            assert s != 0 and (s >> max(T)) & 1
# <b_2> = {0, a_1 + a_2} is not <a_i> for any i.
assert (1 | 2) not in [1 << i for i in range(12)]
done("x.grp.products.infinite-products-and-direct-sums.18")


# --- x.grp.products.infinite-products-and-direct-sums.20 ------------------------------------
# For 2 <= n <= 6 the squares in S_n generate a subgroup of index 2, so S_n has exactly two
# homomorphisms to C_2; and all transpositions of S_n are conjugate.
def closure(gens, n):
    e = tuple(range(n))
    sub, frontier = {e}, [e]
    while frontier:
        new = []
        for s in frontier:
            for g in gens:
                t = mul(s, g)
                if t not in sub:
                    sub.add(t)
                    new.append(t)
        frontier = new
    return sub


for n in range(2, 7):
    Sn = list(permutations(range(n)))
    sq = closure({mul(p, p) for p in Sn}, n)
    assert len(sq) * 2 == len(Sn)
    transp = [cycle(n, i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1)]
    t0 = transp[0]
    assert {mul(mul(g, t0), inv(g)) for g in Sn} == set(transp)
done("x.grp.products.infinite-products-and-direct-sums.20")


# --- grp.products.eg-dropping-hypotheses-of-internal-sum ------------------------------------
# In S_3 with H = A_3 (normal) and L = <(1 2)> (not normal), every element is h k in exactly
# one way with h in A_3 and k in L, in that fixed order; but the order-free reduced expressions
# are not unique. For h in A_3 and l = (1 2),
# both non-identity, h l = l (l^-1 h l) with l^-1 h l a different non-identity element of A_3.
A3 = [e3, cycle(3, 1, 2, 3), cycle(3, 1, 3, 2)]
fixed_order = [mul(h, k) for h in A3 for k in (e3, t12)]
assert len(set(fixed_order)) == 6 == len(set(permutations(range(3))))
assert set(fixed_order) == set(permutations(range(3)))
# <(1 2)> is not normal: (1 2 3)(1 2)(1 2 3)^-1 is not in it.
assert mul(mul(cycle(3, 1, 2, 3), t12), inv(cycle(3, 1, 2, 3))) not in (e3, t12)
for h in A3[1:]:
    conj = mul(mul(inv(t12), h), t12)
    assert conj in A3 and conj != e3 and conj != h
    assert mul(h, t12) == mul(t12, conj)
# The instance in the text: (1 3) = (1 2 3)(1 2) = (1 2)(1 3 2).
assert mul(cycle(3, 1, 2, 3), t12) == cycle(3, 1, 3) == mul(t12, cycle(3, 1, 3, 2))
done("grp.products.eg-dropping-hypotheses-of-internal-sum")


# --- x.grp.products.infinite-products-and-direct-sums.16, part (b) ---------------------------
# Instance only (the unit is not marked script): the code c(w) = 2^n + sum w_k 2^(k-1) of a
# 0-1 string of length n is injective (all strings of length <= 12), and for two sequences that
# first differ in place m, the codes of their beginnings (lengths 1..L, L = 20) share exactly
# m - 1 values (pseudo-random sequences).
def code01(w):
    return 2 ** len(w) + sum(b << k for k, b in enumerate(w))


codes = [code01(w) for n in range(0, 13) for w in product((0, 1), repeat=n)]
assert len(codes) == len(set(codes))
seed = 5
for trial in range(300):
    seq = []
    for k in range(20):
        seed = (seed * 1103515245 + 12345) % 2 ** 31
        seq.append((seed >> 7) % 2)
    m = 1 + trial % 20
    other = seq[:m - 1] + [1 - seq[m - 1]] + seq[m:]
    A_s = {code01(seq[:n]) for n in range(1, 21)}
    A_t = {code01(other[:n]) for n in range(1, 21)}
    assert len(A_s) == 20 and len(A_s & A_t) == m - 1
print("ok (instance) x.grp.products.infinite-products-and-direct-sums.16")
