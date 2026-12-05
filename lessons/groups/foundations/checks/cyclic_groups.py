"""Checks of the concrete claims in 10-cyclic-groups.md.

Run from anywhere: python3 lessons/groups/foundations/checks/cyclic_groups.py
Needs sympy (pip install sympy) for the exact roots of unity in Exercise 2(d).
Claims about infinite groups, and general statements, are tested on finite ranges only;
those tests are instances and do not earn the mark `script` in the lesson.
"""
from itertools import combinations, permutations, product
from math import gcd

import sympy


def done(unit):
    print("ok", unit)


def instance(unit):
    print("ok (instances only)", unit)


# ---------------------------------------------------------------------------
# Helpers: a finite group is (elements, mul, e).

def units(n):
    """The residues modulo n coprime to n (for n = 1 the single residue 0, which is 1)."""
    if n == 1:
        return [0]
    return [a for a in range(1, n) if gcd(a, n) == 1]


def unit_group(n):
    return (units(n), lambda x, y: x * y % n, 1 % n)


def cyclic_add(n):
    return (list(range(n)), lambda x, y: (x + y) % n, 0)


V4 = ([0, 1, 2, 3], lambda x, y: x ^ y, 0)  # e, a, b, ab as bit patterns 00, 01, 10, 11


def order(G, g):
    elems, mul, e = G
    k, x = 1, g
    while x != e:
        x, k = mul(x, g), k + 1
        assert k <= len(elems) + 1
    return k


def powers(G, g):
    """The list g, g^2, ..., up to and including e."""
    elems, mul, e = G
    out, x = [g], g
    while x != e:
        x = mul(x, g)
        out.append(x)
    return out


def generated(G, gens):
    elems, mul, e = G
    S, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return S  # in a finite group positive words suffice


def is_cyclic(G):
    return any(len(generated(G, [g])) == len(G[0]) for g in G[0])


def generators(G):
    return sorted(g for g in G[0] if len(generated(G, [g])) == len(G[0]))


def is_iso_map(G, H, f):
    (eg, mg, _), (eh, mh, _) = G, H
    if sorted(f[x] for x in eg) != sorted(eh):
        return False
    return all(f[mg(x, y)] == mh(f[x], f[y]) for x in eg for y in eg)


def isomorphic(G, H):
    eg, eh = G[0], H[0]
    if len(eg) != len(eh):
        return False
    return any(is_iso_map(G, H, dict(zip(eg, im))) for im in permutations(eh))


def order_counts(G):
    counts = {}
    for g in G[0]:
        d = order(G, g)
        counts[d] = counts.get(d, 0) + 1
    return counts


def all_group_tables(n):
    """Every group operation on {0, ..., n-1} with identity 0, as a dict table."""
    others = list(range(1, n))
    cells = [(i, j) for i in others for j in others]
    tables = []
    for values in product(range(n), repeat=len(cells)):
        t = {}
        for x in range(n):
            t[(0, x)] = x
            t[(x, 0)] = x
        t.update(zip(cells, values))
        # Latin square: each row and column a permutation
        if any(len({t[(i, j)] for j in range(n)}) != n for i in range(n)):
            continue
        if any(len({t[(i, j)] for i in range(n)}) != n for j in range(n)):
            continue
        if all(t[(t[(a, b)], c)] == t[(a, t[(b, c)])] for a in range(n) for b in range(n) for c in range(n)):
            tables.append(t)
    return tables


def table_group(t, n):
    return (list(range(n)), lambda x, y, t=t: t[(x, y)], 0)


SMALL_GROUPS = {n: [table_group(t, n) for t in all_group_tables(n)] for n in range(1, 5)}


# ---------------------------------------------------------------------------
# Examples

unit = "grp.foundations.eg-cyclic-groups-matched-by-exponents"
assert [pow(3, k, 7) for k in range(1, 7)] == [3, 2, 6, 4, 5, 1]
assert units(9) == [1, 2, 4, 5, 7, 8]
assert [pow(2, k, 9) for k in range(1, 7)] == [2, 4, 8, 7, 5, 1]
assert sorted(pow(3, k, 7) for k in range(6)) == units(7)
assert sorted(pow(2, k, 9) for k in range(6)) == units(9)
assert [pow(3, k, 7) for k in range(6)] == [1, 3, 2, 6, 4, 5]
assert [pow(2, k, 9) for k in range(6)] == [1, 2, 4, 8, 7, 5]
Z6, U7, U9 = cyclic_add(6), unit_group(7), unit_group(9)
f = {k: pow(3, k, 7) for k in range(6)}
g = {pow(3, k, 7): pow(2, k, 9) for k in range(6)}
assert is_iso_map(Z6, U7, f) and is_iso_map(U7, U9, g)
assert 2 * 4 % 7 == 1 and f[2] == 2 and f[4] == 4 and (2 + 4) % 6 == 0
assert g[2] == 4 and g[4] == 7 and 4 * 7 % 9 == 1
Z4, Z3 = cyclic_add(4), cyclic_add(3)
assert [order(Z4, k) for k in range(4)] == [1, 4, 2, 4]
assert [4 // gcd(4, k) for k in range(4)] == [1, 4, 2, 4]
assert 3 not in order_counts(Z4) and order_counts(Z3)[3] == 2
assert not isomorphic(Z3, Z4)
done(unit)

unit = "grp.foundations.eg-cyclic-or-not-units-mod-5-and-15"
U5, U15 = unit_group(5), unit_group(15)
assert U5[0] == [1, 2, 3, 4] and powers(U5, 2) == [2, 4, 3, 1] and order(U5, 2) == 4
assert generators(U5) == [2, 3] and pow(2, 3, 5) == 3 and order(U5, 4) == 2
assert U15[0] == [1, 2, 4, 7, 8, 11, 13, 14]
assert order_counts(U15) == {1: 1, 2: 3, 4: 4}
assert not is_cyclic(U15) and max(order(U15, x) for x in U15[0]) == 4
done(unit)

unit = "grp.foundations.eg-generators-of-c5-and-c4"
Z5 = cyclic_add(5)
assert powers(Z5, 2) == [2, 4, 1, 3, 0]  # a^2, a^4, a^6 = a, a^8 = a^3, a^10 = e
assert generators(Z5) == [1, 2, 3, 4]
assert powers(Z4, 2) == [2, 0] and generated(Z4, [2]) == {0, 2}
assert powers(Z4, 3) == [3, 2, 1, 0] and generators(Z4) == [1, 3]
done(unit)
for n in range(1, 31):
    assert generators(cyclic_add(n)) == [k for k in range(n) if gcd(k, n) == 1]
instance("grp.foundations.eg-generators-of-c5-and-c4 (rule for n <= 30)")


class Symbols:
    """The group C_n built from symbols ('a', i), 0 <= i < n, with the rule of the lesson."""

    def __init__(self, n):
        self.n = n
        self.elements = [("a", i) for i in range(n)]
        self.e = ("a", 0)

    def mul(self, x, y):
        return ("a", (x[1] + y[1]) % self.n)

    def inv(self, x):
        return ("a", 0) if x[1] == 0 else ("a", self.n - x[1])

    def power(self, x, k):
        """The k-th power computed with the group operations only (integer powers)."""
        if k < 0:
            return self.inv(self.power(x, -k))
        out = self.e
        for _ in range(k):
            out = self.mul(out, x)
        return out


unit = "grp.foundations.eg-exponent-arithmetic-in-c6"
C6 = Symbols(6)
assert 24 % 6 == 0 and (-10) % 6 == 2 and -10 == (-2) * 6 + 2
assert C6.mul(("a", 24 % 6), ("a", (-10) % 6)) == ("a", 2)
assert ("a", (24 - 10) % 6) == ("a", 2)
assert C6.power(("a", 1), 10) == ("a", 4) and C6.inv(("a", 4)) == ("a", 2)
assert C6.power(("a", 1), -10) == ("a", 2)
done(unit)

for n in range(1, 13):
    C = Symbols(n)
    E = C.elements
    assert all(C.mul(C.mul(x, y), z) == C.mul(x, C.mul(y, z)) for x in E for y in E for z in E)
    assert all(C.mul(C.e, x) == x == C.mul(x, C.e) for x in E)
    assert all(C.mul(x, C.inv(x)) == C.e == C.mul(C.inv(x), x) for x in E)
    for k in range(-60, 61):  # a^1 is the symbol a^(1 mod n), which is a^0 for n = 1
        assert C.power(("a", 1 % n), k) == ("a", k % n)
    for j in range(-20, 21):
        for k in range(-20, 21):
            assert C.mul(("a", j % n), ("a", k % n)) == ("a", (j + k) % n)
for k in range(-60, 61):  # C_infinity modelled by the integers: the k-th power of a^1 by repeated products
    p = 0
    for _ in range(abs(k)):
        p = p + (1 if k > 0 else -1)
    assert p == k
instance("grp.foundations.cyclic-group-on-symbols (n <= 12, |k| <= 60)")

# ---------------------------------------------------------------------------
# False statements

unit = "grp.foundations.false-abelian-is-cyclic"
assert all(V4[1](x, y) == V4[1](y, x) for x in V4[0] for y in V4[0])
assert all(order(V4, x) <= 2 for x in V4[0]) and not is_cyclic(V4)
for n in (1, 2, 3):
    assert SMALL_GROUPS[n] and all(is_cyclic(G) for G in SMALL_GROUPS[n])
done(unit)

unit = "grp.foundations.false-same-order-isomorphic"
assert order(Z4, 1) == 4 and 4 not in order_counts(V4) and not isomorphic(Z4, V4)
for n in (1, 2, 3):
    assert all(isomorphic(G, cyclic_add(n)) for G in SMALL_GROUPS[n])
assert all(isomorphic(G, Z4) or isomorphic(G, V4) for G in SMALL_GROUPS[4])
done(unit)

unit = "grp.foundations.false-cyclic-unique-generator"
Z12 = cyclic_add(12)
assert generated(Z3, [2]) == {0, 1, 2} and powers(Z3, 2) == [2, 1, 0]
assert len(generators(Z12)) == 4
for n in range(1, 60):
    assert (len(generators(cyclic_add(n))) == 1) == (n <= 2)
instance(unit + " (n < 60)")

unit = "grp.foundations.false-two-generators-not-cyclic"
Z6 = cyclic_add(6)
assert generated(Z6, [2, 3]) == set(range(6))
assert generated(Z6, [2]) == {0, 2, 4} and generated(Z6, [3]) == {0, 3}
assert is_cyclic(Z6)
for n in range(1, 6):
    C = cyclic_add(n)
    for x, y in combinations(C[0], 2):
        if len(generated(C, [x, y])) == n:
            assert len(generated(C, [x])) == n or len(generated(C, [y])) == n
assert [sorted(generated(Z4, [x])) for x in range(4)] == [[0], [0, 1, 2, 3], [0, 2], [0, 1, 2, 3]]
for n in range(1, 6):
    subs = [set(S) for r in range(1, n + 1) for S in combinations(range(n), r)
            if 0 in S and all((x + y) % n in S for x in S for y in S)]
    assert all(A <= B or B <= A for A in subs for B in subs)
    if sympy.isprime(n):
        assert sorted(map(len, subs)) == [1, n]
assert sorted(map(sorted, [set(S) for r in range(1, 5) for S in combinations(range(4), r)
                           if 0 in S and all((x + y) % 4 in S for x in S for y in S)])) == [[0], [0, 1, 2, 3], [0, 2]]
done(unit)

unit = "grp.foundations.false-order-preserving-bijection-is-isomorphism"
fz = {0: 0, 1: 2, 2: 1, 3: 3, 4: 4}
assert all(order(Z5, fz[x]) == order(Z5, x) for x in range(5))
assert fz[(1 + 1) % 5] == 1 and (fz[1] + fz[1]) % 5 == 4 and not is_iso_map(Z5, Z5, fz)
for n in range(1, 5):
    for G in SMALL_GROUPS[n]:
        for im in permutations(G[0]):
            f = dict(zip(G[0], im))
            if all(order(G, f[x]) == order(G, x) for x in G[0]):
                assert is_iso_map(G, G, f)
done(unit)

unit = "grp.foundations.false-product-respecting-map-keeps-orders"
for j in range(-30, 31):
    for k in range(-30, 31):
        assert (j + k) % 2 == ((j % 2) + (k % 2)) % 2
assert order(cyclic_add(2), 1 % 2) == 2 and 2 % 2 == 0 % 2
for im in permutations(V4[0]):
    f = dict(zip(Z4[0], im))
    assert order(V4, f[1]) <= 2 < order(Z4, 1)
instance(unit + " (sums for |j|, |k| <= 30)")

# ---------------------------------------------------------------------------
# Exercises

unit = "x.grp.foundations.cyclic-groups.01"
C8 = Symbols(8)
assert C8.mul(("a", 5), ("a", 6)) == ("a", 3)
assert C8.inv(("a", 3)) == ("a", 5) and C8.mul(("a", 3), ("a", 5)) == ("a", 0)
assert C8.power(("a", 1), -13) == ("a", 3) and -13 == (-2) * 8 + 3
assert 100 % 8 == 4 and (-37) % 8 == 3 and 100 == 12 * 8 + 4 and -37 == (-5) * 8 + 3
assert C8.mul(("a", 100 % 8), ("a", (-37) % 8)) == ("a", 7) and 63 % 8 == 7
a6 = C8.power(("a", 1), 6)
assert order((C8.elements, C8.mul, C8.e), a6) == 4 == 8 // gcd(8, 6)
assert [C8.power(a6, k) for k in range(1, 5)] == [("a", 6), ("a", 4), ("a", 2), ("a", 0)]
assert -3 + 7 == 4  # C_infinity: a^-3 a^7 = a^4
done(unit)

unit = "x.grp.foundations.cyclic-groups.02"
assert generators(Z12) == [1, 5, 7, 11]
assert powers(U7, 3) == [3, 2, 6, 4, 5, 1] and generators(U7) == [3, 5] and pow(3, 5, 7) == 5
U11 = unit_group(11)
assert powers(U11, 2) == [2, 4, 8, 5, 10, 9, 7, 3, 6, 1]
assert generators(U11) == [2, 6, 7, 8]
assert [pow(2, k, 11) for k in (1, 3, 7, 9)] == [2, 8, 7, 6]
z = (1 + sympy.I) / sympy.sqrt(2)
zp = [sympy.simplify(sympy.expand(z ** k)) for k in range(8)]
assert sympy.simplify(sympy.expand(z ** 8) - 1) == 0
assert all(sympy.simplify(zp[i] - zp[j]) != 0 for i in range(8) for j in range(i))
gens8 = [k for k in range(8) if all(sympy.simplify(sympy.expand(zp[k] ** m) - 1) != 0 for m in range(1, 8))]
assert gens8 == [1, 3, 5, 7]
want = {sympy.simplify((s1 + s2 * sympy.I) / sympy.sqrt(2)) for s1 in (1, -1) for s2 in (1, -1)}
assert {zp[k] for k in gens8} == want
assert all(sympy.simplify(zp[k] - (sympy.cos(k * sympy.pi / 4) + sympy.I * sympy.sin(k * sympy.pi / 4))) == 0 for k in range(8))
done(unit)

unit = "x.grp.foundations.cyclic-groups.03"
U8, U12, U10 = unit_group(8), unit_group(12), unit_group(10)
assert not isomorphic(Z4, V4)
assert all(x * x % 8 == 1 for x in U8[0]) and U12[0] == [1, 5, 7, 11] and all(x * x % 12 == 1 for x in U12[0])
assert (3 * 5 % 8, 3 * 7 % 8, 5 * 7 % 8) == (7, 5, 3) and (5 * 7 % 12, 5 * 11 % 12, 7 * 11 % 12) == (11, 7, 5)
assert is_iso_map(U8, U12, {1: 1, 3: 5, 5: 7, 7: 11})
assert U10[0] == [1, 3, 7, 9] and powers(U10, 3) == [3, 9, 7, 1]
assert is_iso_map(U5, U10, {1: 1, 2: 3, 4: 9, 3: 7})
assert order(U5, 2) == 4 and all(order(U8, x) <= 2 for x in U8[0]) and not isomorphic(U5, U8)
assert isomorphic(U7, Z6)
done(unit)

unit = "x.grp.foundations.cyclic-groups.05"
assert {k: pow(3, k, 7) for k in range(6)} == {0: 1, 1: 3, 2: 2, 3: 6, 4: 4, 5: 5}
assert [x for x in range(0, 60) if pow(3, x, 7) == 5] == [x for x in range(0, 60) if x % 6 == 5]
assert sorted(y for y in range(7) if y * y % 7 == 2) == [3, 4]
assert sorted(k for k in range(6) if 2 * k % 6 == 2) == [1, 4] and pow(3, 4, 7) == 4
assert sorted(y for y in range(7) if pow(y, 3, 7) == 6) == [3, 5, 6]
assert sorted(k for k in range(6) if 3 * k % 6 == 3) == [1, 3, 5] and [pow(3, k, 7) for k in (1, 3, 5)] == [3, 6, 5]
assert (27 % 7, 216 % 7, 125 % 7) == (6, 6, 6)
assert pow(0, 2, 7) == 0 and pow(0, 3, 7) == 0  # x.grp.foundations.cyclic-groups.05 (c): the residue 0 is no solution
assert [y for y in range(7) if pow(y, 3, 7) == 2] == [] and {3 * k % 6 for k in range(6)} == {0, 3}
done(unit)

unit = "x.grp.foundations.cyclic-groups.06"
cyclic_table = {5: (4, 2), 7: (6, 3), 9: (6, 2), 10: (4, 3), 11: (10, 2), 13: (12, 2),
                14: (6, 3), 17: (16, 3), 18: (6, 5), 19: (18, 2)}
checks_listed = {5: {2: 4}, 7: {2: 6, 3: 2}, 9: {2: 8, 3: 4}, 10: {2: 9}, 11: {2: 10, 5: 4},
                 13: {2: 12, 3: 3}, 14: {2: 13, 3: 9}, 17: {2: 16}, 18: {2: 17, 3: 7}, 19: {2: 18, 3: 7}}
for n, (N, g) in cyclic_table.items():
    assert len(units(n)) == N and order(unit_group(n), g) == N
    primes = sorted(sympy.primefactors(N))
    assert sorted(checks_listed[n]) == primes
    for p in primes:
        v = pow(g, N // p, n)
        assert v != 1 and v == checks_listed[n][p]
assert (pow(3, 2, 17), pow(3, 4, 17), pow(3, 8, 17)) == (9, 13, 16) and 169 % 17 == 16
assert units(2) == [1] and is_cyclic(unit_group(2))
for n in (3, 4, 6):
    assert units(n) == [1, n - 1] and generators(unit_group(n)) == [n - 1]
largest = {8: 2, 12: 2, 15: 4, 16: 4, 20: 4}
for n, m in largest.items():
    G = unit_group(n)
    assert all(pow(x, m, n) == 1 for x in G[0]) and max(order(G, x) for x in G[0]) == m < len(G[0])
assert [x * x % 15 for x in units(15)] == [1, 4, 1, 4, 4, 1, 4, 1] and order(U15, 2) == 4
assert [x * x % 16 for x in units(16)] == [1, 9, 9, 1, 1, 9, 9, 1] and order(unit_group(16), 3) == 4
assert units(20) == [1, 3, 7, 9, 11, 13, 17, 19] and [x * x % 20 for x in units(20)] == [1, 9, 9, 1, 1, 9, 9, 1]
assert order(unit_group(20), 3) == 4 and 81 % 16 == 1 and 81 % 20 == 1
cyc = [n for n in range(2, 21) if is_cyclic(unit_group(n))]
assert cyc == [2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19]
done(unit)

unit = "x.grp.foundations.cyclic-groups.07"
counts = {n: len(generators(cyclic_add(n))) for n in range(1, 200)}
assert [n for n in counts if counts[n] == 1] == [1, 2]
assert [n for n in range(1, 13) if counts[n] == 2] == [3, 4, 6]
assert [n for n in range(1, 13) if counts[n] == 4] == [5, 8, 10, 12]
assert all(counts[n] % 2 == 0 for n in range(3, 200))
instance(unit + " (n < 200)")

unit = "x.grp.foundations.cyclic-groups.08"
assert powers(unit_group(13), 2) == [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1]
for n in range(1, 40):
    G = cyclic_add(n)
    every = all(len(generated(G, [g])) == n for g in G[0] if g != 0)
    assert every == (n == 1 or sympy.isprime(n))
neg = {0: 0, 1: 2, 2: 1}
assert is_iso_map(Z3, Z3, neg) and is_iso_map(Z3, Z3, {0: 0, 1: 1, 2: 2})
for n in range(1, 8):
    G = cyclic_add(n)
    isos = [im for im in permutations(G[0]) if is_iso_map(G, G, dict(zip(G[0], im)))]
    assert len(isos) == len(generators(G))
instance(unit + " (parts (b) and (d) for small n)")

unit = "x.grp.foundations.cyclic-groups.11"
assert all(order(V4, V4[1](x, y)) <= 2 for x in V4[0] for y in V4[0])
instance(unit + " (V_4)")

unit = "x.grp.foundations.cyclic-groups.17"
for n in range(1, 9):
    G = cyclic_add(n)
    isos = [dict(zip(G[0], im)) for im in permutations(G[0]) if is_iso_map(G, G, dict(zip(G[0], im)))]
    mk = [{x: k * x % n for x in range(n)} for k in range(n) if gcd(k, n) == 1]
    assert sorted(map(lambda d: tuple(sorted(d.items())), isos)) == sorted(map(lambda d: tuple(sorted(d.items())), mk))
    for k in range(n):
        bij = len({k * x % n for x in range(n)}) == n
        assert bij == (gcd(k, n) == 1)
assert [k for k in range(12) if gcd(k, 12) == 1] == [1, 5, 7, 11]
assert all(k * k % 12 == 1 for k in (1, 5, 7, 11))
instance(unit + " (all isomorphisms for n <= 8; the list for n = 12)")

unit = "x.grp.foundations.cyclic-groups.18"
for n in range(2, 40):
    G = unit_group(n)
    for a in G[0]:
        for b in G[0]:
            m, k = order(G, a), order(G, b)
            if gcd(m, k) == 1:
                ab = a * b % n
                assert order(G, ab) == m * k and generated(G, [a, b]) == generated(G, [ab])
instance(unit + " (all pairs in the unit groups modulo n < 40)")

unit = "x.grp.foundations.cyclic-groups.19"
cyc30 = [n for n in range(1, 31) if is_cyclic(unit_group(n))]
assert cyc30 == [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 22, 23, 25, 26, 27, 29]
assert [n for n in range(1, 31) if n not in cyc30] == [8, 12, 15, 16, 20, 21, 24, 28, 30]
for n, g in {22: 7, 23: 5, 25: 2, 26: 7, 27: 2, 29: 2}.items():
    assert order(unit_group(n), g) == len(units(n))


def conjectured(n):
    if n in (1, 2, 4):
        return True
    m = n // 2 if n % 2 == 0 and n % 4 != 0 else n
    f = sympy.factorint(m)
    return len(f) == 1 and 2 not in f


assert all(conjectured(n) == (n in cyc30) for n in range(1, 31))
sq = {n: [x for x in units(n) if x * x % n == 1] for n in (8, 12, 15, 21, 24)}
assert sq == {8: [1, 3, 5, 7], 12: [1, 5, 7, 11], 15: [1, 4, 11, 14], 21: [1, 8, 13, 20],
              24: [1, 5, 7, 11, 13, 17, 19, 23]}
for n in range(1, 31):
    s = len([x for x in units(n) if x * x % n == 1])
    if n in cyc30:
        assert s <= 2
    assert s & (s - 1) == 0  # a power of 2
done(unit)
# The construction of x in the proof, for every n < 300 not of the conjectured form.
for n in range(3, 300):
    if conjectured(n):
        continue
    s, u = 0, n
    while u % 2 == 0:
        u, s = u // 2, s + 1
    if u == 1:
        x = 2 ** (s - 1) + 1
    else:
        f = sympy.factorint(u)
        if len(f) >= 2:
            p = min(f)
            c = p ** f[p]
        else:
            assert s >= 2
            c = 2 ** s
        d = n // c
        assert gcd(c, d) == 1 and c >= 3 and d >= 3
        al, be, gg = sympy.gcdex(c, d)
        assert gg == 1
        assert al * c + be * d == 1
        x = int(be * d - al * c)
    x %= n
    assert x * x % n == 1 and x not in (1, n - 1)
instance("x.grp.foundations.cyclic-groups.19 (the third solution of x^2 = 1 for n < 300)")

print("all checks passed")
