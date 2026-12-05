"""Checks of the concrete claims in 01-exponent.md.

Run from the cluster directory: python3 checks/exponent.py
Plain Python; sympy is used only for the list of primes.

Models used here, all brute force:
- C_{n1} x ... x C_{nk} as tuples of residues, written additively in the script; the lesson writes
  the same groups multiplicatively, (g^a, h^b) in the lesson being (a, b) here.
- permutations of {1, ..., n} as tuples p with p[i - 1] = image of i, composed right to left as in the
  lesson: (s t)(i) = s(t(i)).
- Q_8 as the eight quaternions +-1, +-i, +-j, +-k with Hamilton's multiplication.
- the unit groups (Z/n)* as lists of residues.
"""
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd, lcm

from sympy import primerange


def done(unit):
    print("ok", unit)


# ---------------------------------------------------------------------------
# Generic finite groups: a group is (elements, mul, identity).

def order(g, mul, e):
    k, x = 1, g
    while x != e:
        x, k = mul(x, g), k + 1
    return k


def orders(G):
    elts, mul, e = G
    return {g: order(g, mul, e) for g in elts}


def exponent(G):
    return reduce(lcm, orders(G).values(), 1)


def largest_order(G):
    return max(orders(G).values())


def order_counts(G):
    out = {}
    for o in orders(G).values():
        out[o] = out.get(o, 0) + 1
    return out


def power(g, k, mul, e):
    x = e
    for _ in range(k):
        x = mul(x, g)
    return x


def abelian(*ns):
    elts = list(product(*[range(n) for n in ns]))
    mul = lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns))
    return elts, mul, tuple(0 for _ in ns)


def compose(s, t):
    """(s t)(i) = s(t(i)), points numbered from 1."""
    return tuple(s[t[i] - 1] for i in range(len(t)))


def cyc(n, *cycles):
    p = list(range(1, n + 1))
    for c in cycles:
        for a, b in zip(c, c[1:] + c[:1]):
            p[a - 1] = b
    return tuple(p)


def sign(p):
    n, seen, s = len(p), set(), 1
    for i in range(1, n + 1):
        if i in seen:
            continue
        j, length = i, 0
        while j not in seen:
            seen.add(j)
            j, length = p[j - 1], length + 1
        s *= (-1) ** (length - 1)
    return s


def generated(gens, mul, e):
    elts, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in elts:
                    elts.add(y)
                    new.append(y)
        frontier = new
    return elts


def sym(n):
    return list(permutations(range(1, n + 1))), compose, tuple(range(1, n + 1))


S3, S4 = sym(3), sym(4)
A4 = ([p for p in S4[0] if sign(p) == 1], compose, S4[2])
D4 = (sorted(generated([cyc(4, [1, 2, 3, 4]), cyc(4, [2, 4])], compose, S4[2])), compose, S4[2])
assert len(D4[0]) == 8 and len(A4[0]) == 12

# Quaternions as (sign, unit) with unit in '1ijk'.
QTAB = {('1', x): (1, x) for x in '1ijk'}
QTAB.update({(x, '1'): (1, x) for x in '1ijk'})
QTAB.update({('i', 'i'): (-1, '1'), ('j', 'j'): (-1, '1'), ('k', 'k'): (-1, '1'),
             ('i', 'j'): (1, 'k'), ('j', 'k'): (1, 'i'), ('k', 'i'): (1, 'j'),
             ('j', 'i'): (-1, 'k'), ('k', 'j'): (-1, 'i'), ('i', 'k'): (-1, 'j')})


def qmul(a, b):
    s, u = QTAB[(a[1], b[1])]
    return (a[0] * b[0] * s, u)


Q8 = ([(s, u) for s in (1, -1) for u in '1ijk'], qmul, (1, '1'))


def units(n):
    elts = [a for a in range(1, n) if gcd(a, n) == 1] if n > 1 else [0]
    return elts, (lambda a, b: a * b % n), 1 % n


# --- grp.abelian.pair-c4-x-c6-and-s3 -------------------------------------------------
G = abelian(4, 6)
assert order_counts(G) == {1: 1, 2: 3, 3: 2, 4: 4, 6: 6, 12: 8}
assert exponent(G) == 12 and largest_order(G) == 12
assert order((1, 1), G[1], G[2]) == 12          # (g, h)
assert order((1, 0), G[1], G[2]) == 4 and order((0, 1), G[1], G[2]) == 6
assert order((0, 2), G[1], G[2]) == 3            # (e, h^2)
assert order((1, 2), G[1], G[2]) == 12           # (g, h^2)
assert order_counts(S3) == {1: 1, 2: 3, 3: 2}
assert exponent(S3) == 6 and largest_order(S3) == 3
a, b = cyc(3, [1, 2, 3]), cyc(3, [1, 2])
assert compose(a, b) == cyc(3, [1, 3]) and order(compose(a, b), compose, S3[2]) == 2
assert compose(b, a) == cyc(3, [2, 3])
assert compose(a, b) != compose(b, a)
done("grp.abelian.pair-c4-x-c6-and-s3")

# --- grp.abelian.maximal-order-and-exponent --------------------------------------------
# For finite groups: exponent = lcm of orders, the largest order divides it, the exponent divides
# lcm(1..m) and |G|.
for name, H in [("C4xC6", abelian(4, 6)), ("S3", S3), ("S4", S4), ("A4", A4), ("D4", D4), ("Q8", Q8)]:
    elts, mul, e = H
    ex, m = exponent(H), largest_order(H)
    assert all(power(g, ex, mul, e) == e for g in elts)
    assert all(not all(power(g, k, mul, e) == e for g in elts) for k in range(1, ex))
    assert ex % m == 0 and reduce(lcm, range(1, m + 1), 1) % ex == 0 and len(elts) % ex == 0
# S_3: the largest order 3 is not the exponent 6; the exponent equals |S_3|.
assert (largest_order(S3), exponent(S3), len(S3[0])) == (3, 6, 6)
done("grp.abelian.maximal-order-and-exponent")

# --- grp.abelian.element-of-lcm-order: the recipe m', n' ---------------------------------
def split(m, n):
    """m' | m, n' | n, coprime, with m' n' = lcm(m, n): each prime goes to the larger power, ties to m."""
    mp = npr = 1
    for p in primerange(2, max(m, n) + 1):
        vm = vn = 0
        while m % p ** (vm + 1) == 0:
            vm += 1
        while n % p ** (vn + 1) == 0:
            vn += 1
        if vm >= vn:
            mp *= p ** vm
        else:
            npr *= p ** vn
    return mp, npr


for m in range(1, 40):
    for n in range(1, 40):
        mp, npr = split(m, n)
        assert m % mp == 0 and n % npr == 0 and gcd(mp, npr) == 1 and mp * npr == lcm(m, n)
        # in C_m x C_n, a = (1, 0), b = (0, 1): a^(m/m') b^(n/n') has order lcm(m, n)
        if m * n <= 400:
            H = abelian(m, n)
            c = ((m // mp) % m, (n // npr) % n)
            assert order(c, H[1], H[2]) == lcm(m, n)
# the worked instance in the lesson: m = 12, n = 18 gives m' = 4, n' = 9
assert split(12, 18) == (4, 9)
H = abelian(12, 18)
assert order((3, 0), H[1], H[2]) == 4 and order((0, 2), H[1], H[2]) == 9 and order((3, 2), H[1], H[2]) == 36
done("grp.abelian.element-of-lcm-order")

# --- grp.abelian.exponent: every abelian group C_n1 x ... x C_nk of order <= 64 -------------
def factor_lists(limit):
    out = []

    def rec(prefix, prod_, start):
        if prefix:
            out.append(tuple(prefix))
        for n in range(start, limit + 1):
            if prod_ * n <= limit:
                rec(prefix + [n], prod_ * n, n)
    rec([], 1, 2)
    return out


count = 0
for ns in factor_lists(64):
    H = abelian(*ns)
    od = orders(H)
    m = max(od.values())
    assert all(m % o == 0 for o in od.values())
    assert m == exponent(H) == reduce(lcm, ns, 1)
    count += 1
assert count > 100
done("grp.abelian.exponent")

# --- grp.abelian.exponent.proof-larger-element: the worked instance in C_4 x C_6 ---------------
G = abelian(4, 6)
a, b = (0, 1), (1, 0)          # a = (e, h) of order 6 = 2 * 3, b = (g, e) of order 4 = 2^2
assert order(a, G[1], G[2]) == 6 and order(b, G[1], G[2]) == 4
a2 = power(a, 2, G[1], G[2])   # a^(p^j) with p = 2, j = 1
assert a2 == (0, 2) and order(a2, G[1], G[2]) == 3
assert order(G[1](a2, b), G[1], G[2]) == 12 > 6
done("grp.abelian.exponent.proof-larger-element")

# --- grp.abelian.finite-subgroup-of-field-cyclic, grp.abelian.eg-units-mod-11 ---------------
for p in primerange(2, 200):
    U = units(p)
    assert largest_order(U) == p - 1 == exponent(U)
U11 = units(11)
od = orders(U11)
assert od[2] == 10
assert {g for g, o in od.items() if o == 10} == {2, 6, 7, 8}
assert order_counts(U11) == {1: 1, 2: 1, 5: 4, 10: 4}
assert [pow(2, k, 11) for k in range(10)] == [1, 2, 4, 8, 5, 10, 9, 7, 3, 6]
done("grp.abelian.finite-subgroup-of-field-cyclic")
done("grp.abelian.eg-units-mod-11")

# --- grp.abelian.product-of-all-elements ---------------------------------------------------
def product_all(H, elts=None):
    elts_, mul, e = H
    return reduce(mul, elts if elts is not None else elts_, e)


for ns in factor_lists(48):
    H = abelian(*ns)
    od = orders(H)
    invol = [g for g, o in od.items() if o == 2]
    assert product_all(H) == product_all(H, invol)
for n in range(2, 80):
    U = units(n)
    od = orders(U)
    assert product_all(U) == product_all(U, [g for g, o in od.items() if o == 2])
done("grp.abelian.product-of-all-elements")

# --- grp.abelian.eg-infinite-exponent-no-largest-order ---------------------------------------
# In Q/Z the class of a/b in lowest terms has order b: check for b <= 40.
for bb in range(1, 41):
    for aa in range(bb):
        if gcd(aa, bb) == 1:
            x = Fraction(aa, bb)
            k = 1
            while (k * x).denominator != 1:
                k += 1
            assert k == bb
# The finite pieces of the infinite example of exponent 6: C_2^r x C_3 has exponent 6 and an element of order 6.
for r in range(1, 5):
    H = abelian(*([2] * r + [3]))
    assert exponent(H) == 6 == largest_order(H)
done("grp.abelian.eg-infinite-exponent-no-largest-order")

# --- grp.abelian.false-exponent-attained-without-commuting -------------------------------------
# S_3 is the witness; groups of order 1 to 5 (cyclic, and V_4) have largest order = exponent.
for ns in [(1,), (2,), (3,), (4,), (2, 2), (5,)]:
    H = abelian(*ns)
    assert largest_order(H) == exponent(H)
# The step of Proof A in S_3: a = (1 2 3), b = (1 2); p = 2, j = 0, u = 3, i = 1, v = 1.
a, b = cyc(3, [1, 2, 3]), cyc(3, [1, 2])
assert order(a, compose, S3[2]) == 3 and order(b, compose, S3[2]) == 2
assert order(compose(a, b), compose, S3[2]) == 2
done("grp.abelian.false-exponent-attained-without-commuting")

# --- grp.abelian.false-order-of-product-is-lcm --------------------------------------------------
C2 = abelian(2)
assert order((1,), C2[1], C2[2]) == 2 and C2[1]((1,), (1,)) == (0,)
C4 = abelian(4)
assert order(C4[1]((1,), (1,)), C4[1], C4[2]) == 2       # g g = g^2 has order 2, lcm(4, 4) = 4
assert order(C4[1]((1,), (3,)), C4[1], C4[2]) == 1       # g g^-1 = e
done("grp.abelian.false-order-of-product-is-lcm")

# --- grp.abelian.false-finite-unit-group-of-ring-cyclic -----------------------------------------
U8 = units(8)
assert U8[0] == [1, 3, 5, 7] and all(x * x % 8 == 1 for x in U8[0])
assert exponent(U8) == 2 and largest_order(U8) == 2
assert [x for x in range(8) if (x * x - 1) % 8 == 0] == [1, 3, 5, 7]
assert (3 - 1) * (3 + 1) % 8 == 0 and (3 - 1) % 8 != 0 and (3 + 1) % 8 != 0
done("grp.abelian.false-finite-unit-group-of-ring-cyclic")

# --- grp.abelian.false-finite-subgroup-of-division-ring-cyclic ----------------------------------
assert all(power(g, 4, qmul, Q8[2]) == Q8[2] for g in Q8[0])          # 8 roots of x^4 = 1
assert order_counts(Q8) == {1: 1, 2: 1, 4: 6} and exponent(Q8) == 4
assert sum(1 for g in Q8[0] if qmul(g, g) == (-1, '1')) == 6         # 6 roots of x^2 = -1
assert qmul((1, 'i'), (1, 'j')) != qmul((1, 'j'), (1, 'i'))


# full real quaternions as 4-tuples (1, i, j, k coefficients), to check (j - i)(j + i) = -2k
def hq(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


I_, J_, K_ = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
assert hq(I_, J_) == K_ and hq(J_, K_) == I_ and hq(K_, I_) == J_ and hq(I_, I_) == (-1, 0, 0, 0)
sub = lambda x, y: tuple(p - q for p, q in zip(x, y))
add = lambda x, y: tuple(p + q for p, q in zip(x, y))
assert hq(sub(J_, I_), add(J_, I_)) == (0, 0, 0, -2)
assert add(hq(J_, J_), (1, 0, 0, 0)) == (0, 0, 0, 0)
done("grp.abelian.false-finite-subgroup-of-division-ring-cyclic")

# --- grp.abelian.false-subgroup-of-field-cyclic-infinite: Q* ------------------------------------
# -1 has order 2; an infinite cyclic group has no element of order 2 (checked on the powers g^k, k != 0,
# of a model Z: k + k = 0 only for k = 0).
assert (-1) * (-1) == 1 and all(2 * k != 0 for k in range(-50, 51) if k != 0)
done("grp.abelian.false-subgroup-of-field-cyclic-infinite")

# --- grp.abelian.false-product-of-all-elements-nonabelian ---------------------------------------
one, mone = (1, '1'), (-1, '1')
i_, j_, k_ = (1, 'i'), (1, 'j'), (1, 'k')
neg = lambda x: (-x[0], x[1])
order1 = [one, mone, i_, neg(i_), j_, neg(j_), k_, neg(k_)]
order2 = [one, i_, j_, k_, mone, neg(i_), neg(j_), neg(k_)]
assert sorted(order1) == sorted(order2) == sorted(Q8[0])
assert reduce(qmul, order1, one) == mone
assert reduce(qmul, order2, one) == one
assert [g for g in Q8[0] if order(g, qmul, one) == 2] == [mone]
results = {reduce(qmul, perm, one) for perm in permutations(Q8[0])}
assert results == {one, mone}
done("grp.abelian.false-product-of-all-elements-nonabelian")

# --- x.grp.abelian.exponent.01 ------------------------------------------------------------------
assert (exponent(abelian(6, 10)), largest_order(abelian(6, 10))) == (30, 30)
assert (exponent(D4), largest_order(D4)) == (4, 4)
assert (exponent(A4), largest_order(A4)) == (6, 3)
assert (exponent(S4), largest_order(S4)) == (12, 4)
assert sorted(set(orders(A4).values())) == [1, 2, 3]
assert sorted(set(orders(S4).values())) == [1, 2, 3, 4]
assert sorted(set(orders(D4).values())) == [1, 2, 4]
done("x.grp.abelian.exponent.01")

# --- x.grp.abelian.exponent.02 ------------------------------------------------------------------
for n, invol, prod_ in [(9, [8], 8), (15, [4, 11, 14], 1), (8, [3, 5, 7], 1)]:
    U = units(n)
    od = orders(U)
    assert sorted(g for g, o in od.items() if o == 2) == invol
    assert product_all(U) == prod_
assert units(9)[0] == [1, 2, 4, 5, 7, 8] and units(15)[0] == [1, 2, 4, 7, 8, 11, 13, 14]
assert 4 * 11 % 15 == 14 and 14 * 14 % 15 == 1
done("x.grp.abelian.exponent.02")

# --- x.grp.abelian.exponent.03 (fill-step, instance) ----------------------------------------------
for m in range(1, 60):
    for d in range(1, m + 1):
        if m % d == 0:
            assert m // gcd(m, m // d) == d
done("x.grp.abelian.exponent.03")

# --- x.grp.abelian.exponent.04 ------------------------------------------------------------------
# (a) true: every pair of elements of orders 4 and 6 in the abelian groups below has product of order 12.
# (b) false: a = b^3 in C_6. (c) false: S_3. (d) false: C_30, a = g^5, b = g^3.
pairs_seen = 0
for ns in [(12,), (4, 6), (2, 12), (4, 12), (12, 6), (2, 2, 12), (4, 3, 2)]:
    H = abelian(*ns)
    od = orders(H)
    for x in H[0]:
        for y in H[0]:
            if od[x] == 4 and od[y] == 6:
                assert od[H[1](x, y)] == 12
                pairs_seen += 1
assert pairs_seen > 100
C6 = abelian(6)
b6 = (1,)
a6 = power(b6, 3, C6[1], C6[2])
assert order(a6, C6[1], C6[2]) == 2 and order(C6[1](a6, b6), C6[1], C6[2]) == 3
assert 6 not in orders(S3).values() and {2, 3} <= set(orders(S3).values())
C30 = abelian(30)
assert order((5,), C30[1], C30[2]) == 6 and order((3,), C30[1], C30[2]) == 10
assert order((8,), C30[1], C30[2]) == 15
done("x.grp.abelian.exponent.04")

# --- x.grp.abelian.exponent.05 ------------------------------------------------------------------
assert largest_order(S3) < exponent(S3)
assert len(S3[0]) == 6
done("x.grp.abelian.exponent.05")

# --- x.grp.abelian.exponent.06: two reflections of the line ---------------------------------------
s = lambda x: -x
t = lambda x: 1 - x
for x in range(-20, 21):
    assert s(s(x)) == x and t(t(x)) == x and t(s(x)) == x + 1
    assert s(x) != x or x == 0
    assert t(x) != x
# (ts)^k sends 0 to k, so no positive power of ts is the identity
y = 0
for k in range(1, 50):
    y = t(s(y))
    assert y == k
# the matrix pair: a of order 4, b of order 3, ab = [[1, 1], [0, 1]]
def mm(X, Y):
    return tuple(tuple(sum(X[r][q] * Y[q][c] for q in range(2)) for c in range(2)) for r in range(2))
I2 = ((1, 0), (0, 1))
A_ = ((0, -1), (1, 0))
B_ = ((0, 1), (-1, -1))
assert mm(mm(A_, A_), mm(A_, A_)) == I2 and mm(A_, A_) != I2
assert mm(B_, mm(B_, B_)) == I2 and B_ != I2
assert mm(A_, B_) == ((1, 1), (0, 1))
# both lie in SL_2(Z) (added after attack round 2)
det = lambda X: X[0][0] * X[1][1] - X[0][1] * X[1][0]
assert det(A_) == 1 and det(B_) == 1
done("x.grp.abelian.exponent.06")

# --- x.grp.abelian.exponent.07 (find-flaw witness) --------------------------------------------------
G = abelian(4)
x, y = (1,), (3,)
k = order(G[1](x, y), G[1], G[2])
assert k == 1 and power(x, k, G[1], G[2]) != G[2]
done("x.grp.abelian.exponent.07")

# --- x.grp.abelian.exponent.09 ------------------------------------------------------------------
assert exponent(S3) == len(S3[0]) and largest_order(S3) < len(S3[0])
for ns in factor_lists(64):
    H = abelian(*ns)
    n = len(H[0])
    cyclic = largest_order(H) == n
    assert cyclic == (exponent(H) == n) == all(gcd(ns[i], ns[j]) == 1 for i in range(len(ns))
                                               for j in range(i + 1, len(ns)))
done("x.grp.abelian.exponent.09")

# --- x.grp.abelian.exponent.10: Wilson's theorem ------------------------------------------------------
from math import factorial
for p in primerange(2, 200):
    assert (factorial(p - 1) + 1) % p == 0
    assert [x for x in range(1, p) if x * x % p == 1] == sorted({1, p - 1})
for n in range(4, 60):
    if not all(n % q for q in range(2, n)):
        assert (factorial(n - 1) + 1) % n != 0
done("x.grp.abelian.exponent.10")

# --- x.grp.abelian.exponent.11 ------------------------------------------------------------------
# C_4 and H = <g^2>: exp H = 2, exp G/H = 2, exp G = 4. G/H is modelled as C_4 / {0, 2}.
G = abelian(4)
H = [(0,), (2,)]
assert exponent((H, G[1], G[2])) == 2
cosets = {frozenset(G[1](g, h) for h in H) for g in G[0]}
assert len(cosets) == 2
for c in cosets:
    g = next(iter(c))
    assert frozenset(G[1](G[1](g, g), h) for h in H) == frozenset(H)    # (gH)^2 = H
assert exponent(G) == 4 != lcm(2, 2) and (2 * 2) % 4 == 0
# S_3 with H = A_3: exp(H) exp(G/H) = 3 * 2 = 6 = exp(S_3); C_2 x C_2 with H = C_2 x 1: lcm attained
assert exponent(S3) == 6
# Where else (added after attack round 1, extended in round 2): for a, b in an abelian group with
# |a| = m, |b| = n, K = <a, b> is the set of products a^i b^j; lcm(m, n) divides |K|, and |K| divides
# m n (|K| = m |K/<a>|, the product formula is asserted as a cross-check); the exponent of K is lcm(m, n).
for ns in [(12,), (4, 6), (2, 4), (2, 2, 6), (3, 9)]:
    Gx = abelian(*ns)
    mul, e = Gx[1], Gx[2]
    for a in Gx[0]:
        m = order(a, mul, e)
        A = {power(a, i, mul, e) for i in range(m)}
        for b in Gx[0]:
            n = order(b, mul, e)
            B = {power(b, j, mul, e) for j in range(n)}
            sub = {mul(x, y) for x in A for y in B}
            assert len(sub) % lcm(m, n) == 0 and (m * n) % len(sub) == 0
            assert len(sub) * len(A & B) == m * n
            assert exponent((list(sub), mul, e)) == lcm(m, n)
done("x.grp.abelian.exponent.11")

# --- x.grp.abelian.exponent.12 ------------------------------------------------------------------
U13 = units(13)
od = orders(U13)
assert sorted(g for g, o in od.items() if o == 12) == [2, 6, 7, 11]
assert [pow(2, k, 13) for k in range(12)] == [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7]
assert sorted(pow(2, k, 13) for k in (1, 5, 7, 11)) == [2, 6, 7, 11]
assert od[3] == 3 and od[5] == 4 and od[4] == 6 and od[12] == 2
done("x.grp.abelian.exponent.12")

# --- x.grp.abelian.exponent.13 ------------------------------------------------------------------
table7 = [sum(1 for x in range(1, 7) if pow(x, n, 7) == 1) for n in range(1, 13)]
assert table7 == [1, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6]
table13 = [sum(1 for x in range(1, 13) if pow(x, n, 13) == 1) for n in range(1, 13)]
assert table13 == [1, 2, 3, 4, 1, 6, 1, 4, 3, 2, 1, 12]
for p in primerange(2, 60):
    for n in range(1, 40):
        assert sum(1 for x in range(1, p) if pow(x, n, p) == 1) == gcd(n, p - 1)
# composite modulus: x^2 = 1 mod 8 has 4 solutions, more than gcd(2, phi(8)) = 2
assert sum(1 for x in units(8)[0] if x * x % 8 == 1) == 4
done("x.grp.abelian.exponent.13")

# --- x.grp.abelian.exponent.14 ------------------------------------------------------------------
for p in primerange(2, 300):
    U = units(p)
    gens = [g for g, o in orders(U).items() if o == p - 1]
    pr = reduce(lambda x, y: x * y % p, gens, 1)
    if p > 3:
        assert pr == 1
assert reduce(lambda x, y: x * y % 3, [2], 1) == 2 and units(2)[0] == [1]
for n in range(3, 200):
    assert sum(k for k in range(1, n + 1) if gcd(k, n) == 1) == n * sum(1 for k in range(1, n + 1) if gcd(k, n) == 1) // 2
done("x.grp.abelian.exponent.14")

# --- x.grp.abelian.exponent.15 ------------------------------------------------------------------
for ns in factor_lists(48) + [(2, 6, 12), (3, 9, 6)]:
    H = abelian(*ns)
    elts, mul, e = H
    od = orders(H)
    ex = max(od.values())
    top = [g for g in elts if od[g] == ex]
    assert len(generated(top, mul, e)) == len(elts)
    # the argument: with a of order ex, for every g some k makes a^k g of order ex
    a = top[0]
    for g in elts:
        assert any(od[mul(power(a, k, mul, e), g)] == ex for k in range(ex))
done("x.grp.abelian.exponent.15")

# --- x.grp.abelian.exponent.08 and .16 are proof exercises without concrete claims beyond the above.
print("all checks of 01-exponent.md passed")
