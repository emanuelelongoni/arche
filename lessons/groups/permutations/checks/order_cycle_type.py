"""Checks of the concrete claims in 02-order-and-cycle-type.md.

Run from the cluster directory: python3 checks/order_cycle_type.py
Plain Python, no sympy. Points are numbered 1..n as in the lesson.

Convention, as in the lesson: permutations compose right to left,
(s t)(i) = s(t(i)). A permutation of {1..n} is stored as a tuple p of
length n + 1 with p[0] = 0 and p[i] the image of i.
"""
from collections import Counter
from itertools import permutations
from math import comb, factorial, gcd, lcm, prod


# --- the permutation toolkit -------------------------------------------------------

def identity(n):
    return tuple(range(n + 1))


def from_cycles(cycles, n):
    """The product of the given disjoint or overlapping cycles, the last applied first."""
    p = identity(n)
    for c in reversed(cycles):
        q = list(identity(n))
        for i, a in enumerate(c):
            q[a] = c[(i + 1) % len(c)]
        p = compose(tuple(q), p)
    return p


def compose(s, t):
    """The product s t: apply t first, then s."""
    return tuple(s[t[i]] for i in range(len(t)))


def inverse(p):
    q = [0] * len(p)
    for i in range(len(p)):
        q[p[i]] = i
    return tuple(q)


def power(p, m):
    n = len(p) - 1
    if m < 0:
        p, m = inverse(p), -m
    out = identity(n)
    for _ in range(m):
        out = compose(p, out)
    return out


def cycles_of(p):
    """The cycles of p of length at least 2, each starting at its least point, sorted."""
    seen, out = set(), []
    for i in range(1, len(p)):
        if i in seen:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = p[j]
        if len(c) > 1:
            out.append(tuple(c))
    return sorted(out)


def cycle_type(p):
    """The partition of n given by the cycle lengths, fixed points as parts 1, largest first."""
    seen, out = set(), []
    for i in range(1, len(p)):
        if i in seen:
            continue
        k, j = 0, i
        while j not in seen:
            seen.add(j)
            k += 1
            j = p[j]
        out.append(k)
    return tuple(sorted(out, reverse=True))


def order(p):
    """The order, found by powering (not from the cycle type)."""
    n = len(p) - 1
    e, q, m = identity(n), p, 1
    while q != e:
        q, m = compose(p, q), m + 1
    return m


def same(p, cycles):
    return p == from_cycles(cycles, len(p) - 1)


def sym(n):
    return [(0,) + t for t in permutations(range(1, n + 1))]


def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def class_size(part):
    """n! / prod i^(m_i) m_i! for the partition `part`."""
    n, m = sum(part), Counter(part)
    return factorial(n) // prod(i ** mi * factorial(mi) for i, mi in m.items())


def landau(n):
    return max(lcm(*p) for p in partitions(n))


def done(unit):
    print("ok", unit)


# --- the convention, checked by hand --------------------------------------------------
# (1 2)(1 3): apply (1 3) first. 1 -> 3 -> 3, 3 -> 1 -> 2, 2 -> 2 -> 1. So (1 3 2).
t12, t13 = from_cycles([(1, 2)], 3), from_cycles([(1, 3)], 3)
assert compose(t12, t13) == (0, 3, 1, 2)
assert compose(t12, t13) == from_cycles([(1, 3, 2)], 3)
assert from_cycles([(1, 2), (1, 3)], 3) == from_cycles([(1, 3, 2)], 3)
done("convention: (1 2)(1 3) = (1 3 2), right to left")

# --- grp.permutations.pair-order-powers-return ---------------------------------------
s = from_cycles([(1, 2, 3), (4, 5)], 5)
expected = {1: [(1, 2, 3), (4, 5)], 2: [(1, 3, 2)], 3: [(4, 5)], 4: [(1, 2, 3)], 5: [(1, 3, 2), (4, 5)], 6: []}
for m, cyc in expected.items():
    assert same(power(s, m), cyc), m
assert all(power(s, m) != identity(5) for m in range(1, 6)) and order(s) == 6
t = from_cycles([(1, 2, 3, 4), (5, 6)], 6)
expected = {1: [(1, 2, 3, 4), (5, 6)], 2: [(1, 3), (2, 4)], 3: [(1, 4, 3, 2), (5, 6)], 4: []}
for m, cyc in expected.items():
    assert same(power(t, m), cyc), m
assert order(t) == 4 and 4 * 2 == 8
# the first power fixing each point: 3 on the 3-cycle, 2 on the 2-cycle; 4 and 2 for t
first_fix = lambda p, x: next(m for m in range(1, 100) if power(p, m)[x] == x)
assert [first_fix(s, x) for x in range(1, 6)] == [3, 3, 3, 2, 2]
assert [first_fix(t, x) for x in range(1, 7)] == [4, 4, 4, 4, 2, 2]
assert lcm(3, 2) == 6 and lcm(4, 2) == 4
done("grp.permutations.pair-order-powers-return")

# --- grp.permutations.cycle-type ------------------------------------------------------
p = from_cycles([(1, 7, 3, 9), (2, 5), (4, 8), (6, 11, 10)], 12)
assert cycle_type(p) == (4, 3, 2, 2, 1)
assert p[12] == 12 and sum(cycle_type(p)) == 12
assert cycle_type(identity(5)) == (1, 1, 1, 1, 1)
assert cycle_type(from_cycles([(1, 2, 3)], 5)) == (3, 1, 1)
assert cycle_type(from_cycles([(1, 2, 3)], 3)) == (3,)
done("grp.permutations.cycle-type")

# --- grp.permutations.power-of-a-cycle (instances only) ------------------------------
for k in range(1, 13):
    c = from_cycles([tuple(range(1, k + 1))], k) if k > 1 else identity(1)
    assert order(c) == k
    for m in range(-2 * k, 2 * k + 1):
        d = gcd(k, m) if m != 0 else k
        cm = power(c, m)
        # c^m sends i to i + m modulo k (points 1..k)
        assert all(cm[i] == (i - 1 + m) % k + 1 for i in range(1, k + 1))
        assert cycle_type(cm) == (k // d,) * d, (k, m)
        # the cycle through a_j is a_j, a_{j+m}, ... ; the d cycles start at a_1 .. a_d
        starts = sorted(min(cyc) for cyc in cycles_of(cm)) if k // d > 1 else []
        if k // d > 1:
            assert starts == list(range(1, d + 1))
# part 3: the type of sigma^m read off cycle by cycle, for every element of S_7 and m up to 13
for g in sym(7):
    ct = cycle_type(g)
    for m in range(0, 14):
        predicted = []
        for L in ct:
            dd = gcd(L, m) if m else L
            predicted += [L // dd] * dd
        assert cycle_type(power(g, m)) == tuple(sorted(predicted, reverse=True))
        # part 3: each cycle of sigma^m lies inside the support of one cycle of sigma
        supports = [set(cy) for cy in cycles_of(g)]
        for cy in cycles_of(power(g, m)):
            assert any(set(cy) <= sup for sup in supports)
print("instances only: grp.permutations.power-of-a-cycle (k <= 12, all m in [-2k, 2k]; all of S_7, m <= 13)")

# --- grp.permutations.order-from-cycle-type (instances only) ------------------------
for n in range(1, 8):
    for g in sym(n):
        assert order(g) == lcm(*cycle_type(g))
print("instances only: grp.permutations.order-from-cycle-type (all of S_1 .. S_7)")

# --- grp.permutations.order-from-cycle-type.proof-which-powers-fix-a-point ------------
# the comparison paragraph: three commuting elements of order 2 in S_4 whose cyclic
# subgroups meet pairwise only in e, with product e (so the order is not the lcm 2)
vx = from_cycles([(1, 2), (3, 4)], 4)
vy = from_cycles([(1, 3), (2, 4)], 4)
vz = from_cycles([(1, 4), (2, 3)], 4)
vs = (vx, vy, vz)
assert all(compose(u, w) == compose(w, u) for u in vs for w in vs)
assert all(order(u) == 2 for u in vs) and len(set(vs)) == 3
cyc_sub = [{identity(4), u} for u in vs]
assert all(cyc_sub[i] & cyc_sub[j] == {identity(4)} for i in range(3) for j in range(3) if i != j)
assert compose(vx, compose(vy, vz)) == identity(4) and lcm(2, 2, 2) == 2
# ... and the condition is not necessary: x = (1 2 3 4)(5 6), y = x^2 = (1 3)(2 4) commute,
# <y> lies inside <x>, and still |xy| = |x^3| = 4 = lcm(4, 2)
nx = from_cycles([(1, 2, 3, 4), (5, 6)], 6)
ny = power(nx, 2)
assert ny == from_cycles([(1, 3), (2, 4)], 6) and compose(nx, ny) == compose(ny, nx)
assert ny in {power(nx, j) for j in range(4)} and ny != identity(6)
assert compose(nx, ny) == power(nx, 3) and order(nx) == 4 and order(ny) == 2
assert order(compose(nx, ny)) == 4 == lcm(4, 2)
done("grp.permutations.order-from-cycle-type.proof-which-powers-fix-a-point (comparison witnesses)")

# --- grp.permutations.count-by-cycle-type (instances only) --------------------------
for n in range(1, 8):
    cnt = Counter(cycle_type(g) for g in sym(n))
    assert set(cnt) == set(partitions(n))
    for part in partitions(n):
        assert cnt[part] == class_size(part), (n, part)
    for k in range(2, n + 1):
        assert sum(v for part, v in cnt.items() if part.count(1) == n - k and k in part) == comb(n, k) * factorial(k - 1)
    assert cnt[(n,)] == factorial(n - 1)
print("instances only: grp.permutations.count-by-cycle-type (all of S_1 .. S_7, and k-cycles)")

# --- grp.permutations.squares-in-sn (instances only) --------------------------------
def is_square_by_rule(part):
    m = Counter(part)
    return all(v % 2 == 0 for L, v in m.items() if L % 2 == 0)


for n in range(1, 8):
    squares = {compose(g, g) for g in sym(n)}
    for g in sym(n):
        assert (g in squares) == is_square_by_rule(cycle_type(g)), g
print("instances only: grp.permutations.squares-in-sn (all of S_1 .. S_7)")

# --- grp.permutations.landau-function -------------------------------------------------
values = {1: 1, 2: 2, 3: 3, 4: 4, 5: 6, 6: 6, 7: 12, 8: 15, 9: 20, 10: 30, 11: 30, 12: 60}
for n, v in values.items():
    assert landau(n) == v, n
# brute force agrees where feasible
for n in range(1, 8):
    assert max(order(g) for g in sym(n)) == values[n]
done("grp.permutations.landau-function")

# --- grp.permutations.eg-order-census-s4-s5 ---------------------------------------
c4 = Counter(cycle_type(g) for g in sym(4))
assert c4 == {(1, 1, 1, 1): 1, (2, 1, 1): 6, (2, 2): 3, (3, 1): 8, (4,): 6}
assert Counter(order(g) for g in sym(4)) == {1: 1, 2: 9, 3: 8, 4: 6}
c5 = Counter(cycle_type(g) for g in sym(5))
assert c5 == {(1,) * 5: 1, (2, 1, 1, 1): 10, (2, 2, 1): 15, (3, 1, 1): 20, (3, 2): 20, (4, 1): 30, (5,): 24}
assert Counter(order(g) for g in sym(5)) == {1: 1, 2: 25, 3: 20, 4: 30, 5: 24, 6: 20}
for part in c5:
    assert class_size(part) == c5[part]
# the arithmetic in the text: 5!/(2*3) = 20 for type 3,2; 5!/(2^2 * 2!) = 15
assert 120 // (3 * 2) == 20 and 120 // (4 * 2) == 15 and 120 // 4 == 30 and 120 // 5 == 24
assert 120 // (6 * 2) == 10 == class_size((2, 1, 1, 1)) and 120 // (2 * 3) == 20 == class_size((3, 1, 1))
done("grp.permutations.eg-order-census-s4-s5")

# --- grp.permutations.eg-order-powers-of-a-6-cycle ------------------------------------
c = from_cycles([(1, 2, 3, 4, 5, 6)], 6)
expected = {1: [(1, 2, 3, 4, 5, 6)], 2: [(1, 3, 5), (2, 4, 6)], 3: [(1, 4), (2, 5), (3, 6)],
            4: [(1, 5, 3), (2, 6, 4)], 5: [(1, 6, 5, 4, 3, 2)], 6: []}
for m, cyc in expected.items():
    assert same(power(c, m), cyc), m
assert [gcd(6, m) for m in range(1, 7)] == [1, 2, 3, 2, 1, 6]
done("grp.permutations.eg-order-powers-of-a-6-cycle")

# --- grp.permutations.eg-order-square-roots ----------------------------------------
target = from_cycles([(1, 2), (3, 4)], 4)
roots = [g for g in sym(4) if compose(g, g) == target]
assert sorted(roots) == sorted([from_cycles([(1, 3, 2, 4)], 4), from_cycles([(1, 4, 2, 3)], 4)])
# (1 2)(3 4)(5 6) is a square in no S_n with n from 6 to 8; (1 2)(3 4)(5 6)(7 8) is a square in S_8
for n in (6, 7, 8):
    tgt = from_cycles([(1, 2), (3, 4), (5, 6)], n)
    assert all(compose(g, g) != tgt for g in sym(n))
t8 = from_cycles([(1, 2), (3, 4), (5, 6), (7, 8)], 8)
r = from_cycles([(1, 3, 2, 4), (5, 7, 6, 8)], 8)
assert compose(r, r) == t8
assert cycle_type(from_cycles([(1, 2), (3, 4), (5, 6)], 8)) == (2, 2, 2, 1, 1)
done("grp.permutations.eg-order-square-roots")

# --- grp.permutations.eg-order-landau-table ---------------------------------------
attaining = {1: (1,), 2: (2,), 3: (3,), 4: (4,), 5: (3, 2), 6: (3, 2, 1), 7: (4, 3), 8: (5, 3), 9: (5, 4),
             10: (5, 3, 2), 11: (6, 5), 12: (5, 4, 3)}
for n, part in attaining.items():
    assert sum(part) == n and lcm(*part) == values[n], n
assert lcm(6) == 6 and lcm(5, 3, 2, 1) == 30
# n = 6: both 6 and 3,2,1 give 6; no partition of 6 gives more
assert sorted({lcm(*q) for q in partitions(6)}) == [1, 2, 3, 4, 5, 6]
assert [n for n in range(1, 13) if values[n] > n] == [5, 7, 8, 9, 10, 11, 12]
done("grp.permutations.eg-order-landau-table")

# --- grp.permutations.eg-order-no-element-of-order-6-in-s4 -------------------------
assert 24 % 6 == 0 and all(order(g) != 6 for g in sym(4))
assert sorted({lcm(*q) for q in partitions(4)}) == [1, 2, 3, 4]
done("grp.permutations.eg-order-no-element-of-order-6-in-s4")

# --- false statements -----------------------------------------------------------------
g = from_cycles([(1, 2), (3, 4)], 4)
assert order(g) == 2 and 2 * 2 == 4
done("grp.permutations.false-order-is-product-of-lengths")

g = from_cycles([(1, 2, 3), (4, 5)], 5)
assert order(g) == 6 > 5
for n in range(1, 5):
    assert all(order(h) <= n for h in sym(n))
assert all(order(h) <= 6 for h in sym(6))
done("grp.permutations.false-order-at-most-n")

assert from_cycles([(1, 2), (2, 3)], 3) == from_cycles([(1, 2, 3)], 3)
assert order(from_cycles([(1, 2), (2, 3)], 3)) == 3 and lcm(2, 2) == 2
assert from_cycles([(1, 2, 3), (3, 4, 5)], 5) == from_cycles([(1, 2, 3, 4, 5)], 5)
done("grp.permutations.false-lcm-for-overlapping-cycles")

a, b = from_cycles([(1, 2)], 4), from_cycles([(1, 2), (3, 4)], 4)
assert order(a) == order(b) == 2 and cycle_type(a) != cycle_type(b)
for n in range(1, 4):
    by_order = {}
    for h in sym(n):
        by_order.setdefault(order(h), set()).add(cycle_type(h))
    assert all(len(v) == 1 for v in by_order.values())
done("grp.permutations.false-same-order-same-type")

c = from_cycles([(1, 2, 3, 4)], 4)
assert same(power(c, 2), [(1, 3), (2, 4)])
done("grp.permutations.false-power-of-a-cycle-is-a-cycle")

assert all(compose(h, h) != from_cycles([(1, 2)], 2) for h in sym(2))
sq4 = {compose(h, h) for h in sym(4)}
nonsq = {cycle_type(h) for h in sym(4) if h not in sq4}
assert nonsq == {(2, 1, 1), (4,)}
done("grp.permutations.false-every-permutation-is-a-square")

# --- exercises --------------------------------------------------------------------------
# 01
p = (0, 3, 7, 5, 8, 1, 6, 2, 4)
assert same(p, [(1, 3, 5), (2, 7), (4, 8)]) and order(p) == 6
q = from_cycles([(1, 2, 3), (3, 4, 5)], 5)
assert same(q, [(1, 2, 3, 4, 5)]) and order(q) == 5
r = from_cycles([(1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 6)
assert same(r, [(1, 2, 3, 4, 5, 6)]) and order(r) == 6
m3 = (0,) + tuple(3 * i % 11 for i in range(1, 11))
assert same(m3, [(1, 3, 9, 5, 4), (2, 6, 7, 10, 8)]) and order(m3) == 5
done("x.grp.permutations.order-and-cycle-type.01")

# 02
c = from_cycles([(1, 3, 2, 4)], 4)
for m, cyc in {1: [(1, 3, 2, 4)], 2: [(1, 2), (3, 4)], 3: [(1, 4, 2, 3)], 4: []}.items():
    assert same(power(c, m), cyc), m
c = from_cycles([(1, 4, 2, 5, 3)], 5)
for m, cyc in {1: [(1, 4, 2, 5, 3)], 2: [(1, 2, 3, 4, 5)], 3: [(1, 5, 4, 3, 2)], 4: [(1, 3, 5, 2, 4)], 5: []}.items():
    assert same(power(c, m), cyc), m
assert power(c, 4) == inverse(c)
done("x.grp.permutations.order-and-cycle-type.02")

# 03 (instances of the formulas, and the numbers)
assert comb(5, 3) * 2 == 20 == Counter(cycle_type(g) for g in sym(5))[(3, 1, 1)]
assert comb(6, 4) * 6 == 90 == Counter(cycle_type(g) for g in sym(6))[(4, 1, 1)]
assert factorial(5) == 120 == Counter(cycle_type(g) for g in sym(6))[(6,)]
assert comb(7, 7) * factorial(6) == 720 == Counter(cycle_type(g) for g in sym(7))[(7,)]
assert class_size((3, 3)) == 40 == Counter(cycle_type(g) for g in sym(6))[(3, 3)]
assert class_size((2, 2, 2)) == 15 and class_size((2, 2, 2, 2)) == 105
assert class_size((2, 2, 1, 1)) == 45
for mm in range(1, 6):
    assert class_size((2,) * mm) == prod(range(1, 2 * mm, 2))
print("instances only: x.grp.permutations.order-and-cycle-type.03")

# 04
c6 = Counter(order(g) for g in sym(6))
assert c6 == {1: 1, 2: 75, 3: 80, 4: 180, 5: 144, 6: 240}
assert class_size((2, 1, 1, 1, 1)) == 15 and class_size((2, 2, 1, 1)) == 45 and class_size((2, 2, 2)) == 15
assert class_size((3, 1, 1, 1)) == 40 and class_size((3, 3)) == 40
assert class_size((4, 1, 1)) == 90 and class_size((4, 2)) == 90
assert class_size((5, 1)) == 144
assert class_size((6,)) == 120 and class_size((3, 2, 1)) == 120
done("x.grp.permutations.order-and-cycle-type.04")

# 05
for g in sym(6):
    # (a) sigma^12 = e and sigma^18 = e imply sigma^6 = e
    if power(g, 12) == identity(6) and power(g, 18) == identity(6):
        assert power(g, 6) == identity(6)
assert {cycle_type(g) for g in sym(7) if order(g) == 10} == {(5, 2)}
c5 = from_cycles([(1, 2, 3, 4, 5)], 6)
assert cycle_type(power(c5, 5)) != cycle_type(c5)
assert all(cycle_type(power(g, 7)) == cycle_type(g) for g in sym(6))
for n in range(1, 8):
    for g in sym(n):
        if order(g) == 4:
            assert 4 in cycle_type(g)
        # (f) same type as sigma^m iff gcd(m, order) = 1, for m up to 12
        for m in range(1, 13):
            assert (cycle_type(power(g, m)) == cycle_type(g)) == (gcd(m, order(g)) == 1)
g = from_cycles([(1, 2, 3), (4, 5)], 5)
assert order(g) == 6 and 6 not in cycle_type(g)
print("instances only: x.grp.permutations.order-and-cycle-type.05")

# 06
def least_degree(m):
    return next(n for n in range(1, 40) if any(lcm(*q) == m for q in partitions(n)))


for m, n in {6: 5, 10: 7, 12: 7, 15: 8, 30: 10, 9: 9}.items():
    assert least_degree(m) == n, m
assert lcm(3, 2) == 6 and lcm(5, 2) == 10 and lcm(4, 3) == 12 and lcm(5, 3) == 15 and lcm(5, 3, 2) == 30
done("x.grp.permutations.order-and-cycle-type.06")

# 07: g(10) = 30, by partitions and by the reduction to powers of distinct primes
assert landau(10) == 30
prime_powers = [2, 4, 8, 3, 9, 5, 7]
best = 0
from itertools import combinations
for r in range(0, 5):
    for S in combinations(prime_powers, r):
        primes = [min(pp for pp in (2, 3, 5, 7) if x % pp == 0) for x in S]
        if len(set(primes)) == len(S) and sum(S) <= 10:
            best = max(best, prod(S))
assert best == 30
done("x.grp.permutations.order-and-cycle-type.07")

# 08 (instances only): elements of prime order
for n in range(1, 8):
    for p_ in (2, 3, 5, 7):
        els = [g for g in sym(n) if order(g) == p_]
        assert all(set(cycle_type(g)) <= {1, p_} for g in els)
        assert len(els) == sum(factorial(n) // (p_ ** rr * factorial(rr) * factorial(n - p_ * rr))
                               for rr in range(1, n // p_ + 1))
        assert (len(els) > 0) == (p_ <= n)
        if n < 2 * p_:
            assert all(cycle_type(g).count(p_) == 1 for g in els)
        for g in els:
            if 1 not in cycle_type(g):
                assert n % p_ == 0
print("instances only: x.grp.permutations.order-and-cycle-type.08")

# 09 (instances only): c^m is a k-cycle iff gcd(k, m) = 1
for k in range(2, 13):
    c = from_cycles([tuple(range(1, k + 1))], k)
    for m in range(1, 3 * k):
        assert (cycle_type(power(c, m)) == (k,)) == (gcd(k, m) == 1)
print("instances only: x.grp.permutations.order-and-cycle-type.09")

# 10: the commuting pair sigma, sigma^-1 and (1 2 3), (4 5)
s3 = from_cycles([(1, 2, 3)], 5)
assert compose(s3, inverse(s3)) == identity(5) and order(s3) == 3
a, b = from_cycles([(1, 2)], 4), from_cycles([(1, 2), (3, 4)], 4)
assert compose(a, b) == compose(b, a) and order(compose(a, b)) == 2 and lcm(order(a), order(b)) == 2
assert compose(a, b) == from_cycles([(3, 4)], 4)
s32, t3 = from_cycles([(1, 2, 3), (4, 5)], 5), from_cycles([(1, 3, 2)], 5)
assert compose(s32, t3) == compose(t3, s32) and compose(s32, t3) == from_cycles([(4, 5)], 5)
assert order(s32) == 6 and order(t3) == 3 and order(compose(s32, t3)) == 2
done("x.grp.permutations.order-and-cycle-type.10")

# 11 (instance of the count): 4-cycles in S_4 written with 1 first
four = [g for g in sym(4) if cycle_type(g) == (4,)]
assert len(four) == 6 == factorial(3)
assert sorted(four) == sorted(from_cycles([(1,) + o], 4) for o in permutations((2, 3, 4)))
for n in range(2, 8):
    assert prod(range(1, n)) == factorial(n - 1) == sum(1 for g in sym(n) if cycle_type(g) == (n,))
print("instances only: x.grp.permutations.order-and-cycle-type.11")

# 12: if sigma^m is an n-cycle then sigma is an n-cycle (the claim, on S_2 .. S_7),
# and the witnesses against candidates (i) and (iii)
for n in range(2, 8):
    for g in sym(n):
        og = order(g)
        for m in range(og):   # sigma^m depends only on m modulo the order
            h = power(g, m)
            if cycle_type(h) == (n,):
                assert cycle_type(g) == (n,)
                # candidate (ii): each sigma^(im)(y) lies in the cycle of sigma through y
                for y in range(1, n + 1):
                    orbit = {power(g, j)[y] for j in range(og)}
                    assert {power(h, i)[y] for i in range(n)} <= orbit
w = from_cycles([(1, 2, 3), (4, 5)], 6)
assert order(w) == 6 and cycle_type(w) != (6,)                # against (i)
assert len({power(w, j) for j in range(6)}) == 6            # against (iii)
done("x.grp.permutations.order-and-cycle-type.12")

# 13
s = from_cycles([(1, 2, 3, 4, 5, 6, 7), (8, 9, 10, 11), (12, 13, 14)], 14)
assert order(s) == 84 and 100 % 84 == 16
assert same(power(s, 100), [(1, 3, 5, 7, 2, 4, 6), (12, 13, 14)])
assert power(s, 100) == power(s, 16)
assert same(inverse(s), [(1, 7, 6, 5, 4, 3, 2), (8, 11, 10, 9), (12, 14, 13)])
assert 100 % 7 == 2 and 100 % 4 == 0 and 100 % 3 == 1
assert same(power(s, -100), [(1, 6, 4, 2, 7, 5, 3), (12, 14, 13)])
assert (-100) % 7 == 5 and (-100) % 3 == 2
done("x.grp.permutations.order-and-cycle-type.13")

# 14: solutions of x^2 = e
t = [sum(1 for g in sym(n) if compose(g, g) == identity(n)) for n in range(1, 8)]
assert t == [1, 2, 4, 10, 26, 76, 232]
tt = [None, 1, 2]
for n in range(3, 11):
    tt.append(tt[-1] + (n - 1) * tt[-2])
assert tt[1:8] == t
for n in range(1, 11):
    assert tt[n] == sum(factorial(n) // (2 ** r * factorial(r) * factorial(n - 2 * r)) for r in range(n // 2 + 1))
    if n >= 2:
        assert tt[n] % 2 == 0
assert tt[8] == 764 and tt[9] == 2620 and tt[10] == 9496
print("instances only: x.grp.permutations.order-and-cycle-type.14")

# 15 (instances only): exponent of S_n is lcm(1..n)
for n in range(1, 8):
    assert lcm(*[order(g) for g in sym(n)]) == lcm(*range(1, n + 1))
assert lcm(*range(1, 8)) == 420
assert lcm(*range(1, 5)) == 12 and landau(4) == 4
print("instances only: x.grp.permutations.order-and-cycle-type.15")

# 16: the out-shuffle of 52 cards (positions 0..51)
shuffle = {i: (2 * i if i <= 25 else 2 * i - 51) for i in range(52)}
assert sorted(shuffle.values()) == list(range(52))
assert all(shuffle[i] == (2 * i) % 51 for i in range(51)) and shuffle[51] == 51
sh = tuple([0] + [shuffle[i - 1] + 1 for i in range(1, 53)])   # positions shifted to 1..52
assert cycle_type(sh) == (8,) * 6 + (2, 1, 1)
assert order(sh) == 8
assert pow(2, 8, 51) == 1 and pow(2, 4, 51) != 1
assert pow(2, 4, 17) == 16 and pow(2, 8, 17) == 1 and pow(2, 2, 3) == 1
# the 2-cycle is {17, 34}; the fixed positions are 0 and 51
assert shuffle[17] == 34 and shuffle[34] == 17 and shuffle[0] == 0
units = [x for x in range(1, 51) if gcd(x, 51) == 1]
assert len(units) == 32
done("x.grp.permutations.order-and-cycle-type.16")

# 17
assert {order(g) for g in sym(4)} == {1, 2, 3, 4}
assert [d for d in range(1, 25) if 24 % d == 0] == [1, 2, 3, 4, 6, 8, 12, 24]
assert sum(1 for g in sym(4) if order(g) == 3) // 2 == 4
assert sum(1 for g in sym(5) if order(g) == 5) // 4 == 6
assert sum(1 for g in sym(4) if order(g) == 4) // 2 == 3
cyc3 = {frozenset([identity(4), g, compose(g, g)]) for g in sym(4) if order(g) == 3}
assert len(cyc3) == 4
cyc4 = {frozenset(power(g, i) for i in range(4)) for g in sym(4) if order(g) == 4}
assert len(cyc4) == 3
done("x.grp.permutations.order-and-cycle-type.17")

# 18 (instances only): cubes
def is_cube_by_rule(part):
    m = Counter(part)
    return all(v % 3 == 0 for L, v in m.items() if L % 3 == 0)


for n in range(1, 8):
    cubes = {compose(g, compose(g, g)) for g in sym(n)}
    for g in sym(n):
        assert (g in cubes) == is_cube_by_rule(cycle_type(g))
print("instances only: x.grp.permutations.order-and-cycle-type.18")

# 19: the number of square roots, by the formula, against brute force on S_1 .. S_8
def double_fact(m):  # (m-1)!! pairings of m objects, m even
    return factorial(m) // (2 ** (m // 2) * factorial(m // 2))


def roots_by_formula(part):
    out = 1
    for L, m in Counter(part).items():
        if L % 2 == 0:
            out *= double_fact(m) * L ** (m // 2) if m % 2 == 0 else 0
        else:
            out *= sum(comb(m, 2 * j) * double_fact(2 * j) * L ** j for j in range(m // 2 + 1))
    return out


for n in range(1, 9):
    sq = Counter(compose(g, g) for g in sym(n))
    for part in partitions(n):
        # a representative of the type
        cyc, start = [], 1
        for L in part:
            cyc.append(tuple(range(start, start + L)))
            start += L
        rep = from_cycles([cc for cc in cyc if len(cc) > 1], n)
        assert sq[rep] == roots_by_formula(part), (n, part)
assert roots_by_formula((2, 2, 2, 2)) == 12
assert roots_by_formula((3, 3)) == 3 + 1
assert roots_by_formula((1,) * 6) == 76
assert roots_by_formula((2, 2)) == 2
tgt = from_cycles([(1, 2, 3), (4, 5, 6)], 6)
listed = [from_cycles(c, 6) for c in ([(1, 3, 2), (4, 6, 5)], [(1, 4, 2, 5, 3, 6)], [(1, 5, 2, 6, 3, 4)], [(1, 6, 2, 4, 3, 5)])]
assert sorted(g for g in sym(6) if compose(g, g) == tgt) == sorted(listed)
print("instances only: x.grp.permutations.order-and-cycle-type.19")

# 20: for which n does S_n have an element of order greater than n
big = [n for n in range(1, 61) if landau(n) > n]
assert big == [5] + list(range(7, 61))
for n in range(7, 200):
    if n % 2 == 1:
        part = (2, n - 2)
    elif n % 3 != 0:
        part = (3, n - 3)
    elif n % 5 != 0:
        part = (5, n - 5)
    else:
        part = (2, 3, n - 5)
    assert sum(part) == n and lcm(*part) > n, n
    if n % 30 == 0:
        assert lcm(*part) == 6 * (n - 5)
assert [landau(n) for n in range(1, 7)] == [1, 2, 3, 4, 6, 6]
print("instances only: x.grp.permutations.order-and-cycle-type.20")

# 21: powers of a 10-cycle and the five transpositions
sig = from_cycles([(1, 2), (3, 4), (5, 6), (7, 8), (9, 10)], 10)
sig2 = from_cycles([(1, 2), (3, 4), (5, 6), (7, 8)], 10)
tau = from_cycles([(1, 3, 5, 7, 9, 2, 4, 6, 8, 10)], 10)
assert cycle_type(tau) == (10,) and order(tau) == 10
assert power(tau, 5) == sig
assert [k for k in range(1, 61) if power(tau, k) == sig] == [5, 15, 25, 35, 45, 55]
assert [k for k in range(1, 61) if cycle_type(power(tau, k)) == (2,) * 5] == [k for k in range(1, 61) if gcd(10, k) == 5]
assert all(power(tau, k) == identity(10) or all(power(tau, k)[i] != i for i in range(1, 11)) for k in range(10))
# (b): for every 10-cycle tau (written with 1 first) and 1 <= k <= 9, tau^k moves the point 9,
# which sigma' fixes; and tau^k = e for k divisible by 10, while sigma' is not e
assert sig2[9] == 9 and sig2 != identity(10)
for rest in permutations(range(2, 11)):
    a = (1,) + rest
    img = [0] * 11
    for i in range(10):
        img[a[i]] = a[(i + 1) % 10]
    y = 9
    for k in range(1, 10):
        y = img[y]
        assert y != 9
    assert img[y] == 9   # the tenth step returns
done("x.grp.permutations.order-and-cycle-type.21")
