"""Checks of the concrete claims in 11-subgroups-of-cyclic.md.

Run from anywhere: python3 lessons/groups/foundations/checks/subgroups_of_cyclic.py
Plain Python; no third-party packages.

A finite group is a triple (elements, mul, e). The cyclic group of order n is modelled
as the residues modulo n under addition, with the generator g read as the residue 1, so
that g^k is the residue k mod n. Subgroups are found by brute force, without the theorems
of the lesson: start from the cyclic subgroups of all elements and close the family under
joins of two members. Every subgroup of a finite group is the join of the cyclic subgroups
of its elements, so this lists every subgroup.

Claims about infinite groups, and general statements, are tested on finite ranges only;
those tests are instances and do not earn the mark `script` in the lesson.
"""
from itertools import permutations, product
from math import gcd, prod


def done(unit):
    print("ok", unit)


def instance(unit):
    print("ok (instances only)", unit)


def lcm(a, b):
    return 0 if a == 0 or b == 0 else a * b // gcd(a, b)


# ---------------------------------------------------------------------------
# Groups and subgroups.

def cyclic(n):
    return (list(range(n)), lambda x, y: (x + y) % n, 0)


def units(p):
    return ([a for a in range(1, p) if gcd(a, p) == 1], lambda x, y: x * y % p, 1)


V4 = ([0, 1, 2, 3], lambda x, y: x ^ y, 0)  # e, a, b, c as bit patterns


def c2_x_c4():
    els = [(a, b) for a in range(2) for b in range(4)]
    return (els, lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 4), (0, 0))


def s3():
    els = list(permutations(range(3)))
    return (els, lambda s, t: tuple(s[t[i]] for i in range(3)), (0, 1, 2))  # (st)(i) = s(t(i))


def q8():
    # Elements (sign, unit) with unit in 1, i, j, k.
    table = {("1", u): (1, u) for u in "1ijk"}
    table.update({(u, "1"): (1, u) for u in "1ijk"})
    table.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
                  ("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
                  ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})

    def mul(x, y):
        s, u = table[(x[1], y[1])]
        return (x[0] * y[0] * s, u)
    els = [(s, u) for s in (1, -1) for u in "1ijk"]
    return (els, mul, (1, "1"))


def power(G, x, k):
    els, mul, e = G
    assert k >= 0
    r = e
    for _ in range(k):
        r = mul(r, x)
    return r


def order(G, x):
    els, mul, e = G
    k, y = 1, x
    while y != e:
        y, k = mul(y, x), k + 1
        assert k <= len(els)
    return k


def closure(G, gens):
    els, mul, e = G
    S = {e} | set(gens)
    while True:
        new = {mul(a, b) for a in S for b in S} | S
        if new == S:
            return frozenset(S)
        S = new


def cyc(G, x):
    return closure(G, [x])


def all_subgroups(G):
    els = G[0]
    family = {cyc(G, x) for x in els}
    while True:
        new = set(family)
        for A in family:
            for B in family:
                new.add(closure(G, list(A | B)))
        if new == family:
            return family
        family = new


def is_cyclic(G):
    return any(len(cyc(G, x)) == len(G[0]) for x in G[0])


def covers(subs):
    """Pairs (A, B) with B covering A under inclusion."""
    out = set()
    for A in subs:
        for B in subs:
            if A < B and not any(A < C < B for C in subs):
                out.add((A, B))
    return out


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def longest_chain(subs):
    subs = sorted(subs, key=len)
    best = {}
    for A in subs:
        best[A] = max([best[B] + 1 for B in subs if B < A], default=0)
    return max(best.values())


# ---------------------------------------------------------------------------
# Pair: the subgroups of Z/12 (the Z/12 half only; the half on Z is not checked).

G12 = cyclic(12)
subs12 = all_subgroups(G12)
assert len(subs12) == 6
rows = {(1, 5, 7, 11): set(range(12)), (2, 10): {0, 2, 4, 6, 8, 10}, (3, 9): {0, 3, 6, 9},
        (4, 8): {0, 4, 8}, (6,): {0, 6}, (0,): {0}}
for rs, mult in rows.items():
    for r in rs:
        assert cyc(G12, r) == frozenset(mult)
assert {frozenset(m) for m in rows.values()} == subs12
least = {frozenset(m): min([x for x in m if x > 0], default=None) for m in rows.values()}
assert sorted(v for v in least.values() if v) == [1, 2, 3, 4, 6]
for H in subs12:
    m = least[H]
    if m:
        assert H == frozenset(k * m % 12 for k in range(12)) and 12 % m == 0
assert cyc(G12, 4) <= cyc(G12, 2) and not cyc(G12, 4) <= cyc(G12, 6)
# The label of H: the least positive integer whose residue lies in H (12 for {0}).
label = {H: min(k for k in range(1, 13) if k % 12 in H) for H in subs12}
assert label[frozenset({0})] == 12
assert all(label[H] == least[H] for H in subs12 if H != frozenset({0}))
assert sorted(label.values()) == [1, 2, 3, 4, 6, 12]
instance("grp.foundations.pair-subgroups-of-z12-and-z (the Z/12 half)")

# ---------------------------------------------------------------------------
# The theorems, as instances, for every n <= 40.

for n in range(1, 41):
    G = cyclic(n)
    subs = all_subgroups(G)
    D = divisors(n)
    # Main theorem: every subgroup cyclic, generated by g^m with m least positive exponent.
    for H in subs:
        assert any(cyc(G, x) == H for x in H)
        m = min(k for k in range(1, n + 1) if k % n in H)
        assert H == cyc(G, m % n) and n % m == 0 and len(H) == n // m
    # Exactly one subgroup of each order d | n, equal to <g^(n/d)> and to the solutions of x^d = e.
    assert sorted(len(H) for H in subs) == D
    for d in D:
        H = cyc(G, (n // d) % n)
        assert len(H) == d
        assert H == frozenset(x for x in range(n) if d * x % n == 0)
    # Lattice: containment by gcds, by orders; meets and joins.
    for a in range(-n, 2 * n):
        for b in range(0, n):
            A, B = cyc(G, a % n), cyc(G, b % n)
            assert (A <= B) == (gcd(n, a) % gcd(n, b) == 0)
    for A in subs:
        for B in subs:
            assert (A <= B) == (len(B) % len(A) == 0)
            assert len(A & B) == gcd(len(A), len(B))
            assert len(closure(G, list(A | B))) == lcm(len(A), len(B))
    for a in D:
        for b in D:
            A, B = cyc(G, a % n), cyc(G, b % n)
            assert A & B == cyc(G, lcm(a, b) % n)
            assert closure(G, list(A | B)) == cyc(G, gcd(a, b) % n)
    # Two subgroups exactly when n is prime; a chain exactly when n is a prime power.
    prime = n > 1 and all(n % p for p in range(2, n))
    assert (len(subs) == 2) == prime
    chain = all(A <= B or B <= A for A in subs for B in subs)
    prime_power = n == 1 or len({p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))}) == 1
    assert chain == prime_power
instance("grp.foundations.subgroups-of-cyclic")
instance("grp.foundations.subgroup-lattice-of-cyclic")

small = {"V4": V4, "S3": s3(), "C2xC4": c2_x_c4(), "Q8": q8()}
for name, G in small.items():
    subs = all_subgroups(G)
    chain = all(A <= B or B <= A for A in subs for B in subs)
    assert len(subs) != 2 and not chain and not is_cyclic(G), name
instance("grp.foundations.no-proper-subgroups")
instance("grp.foundations.chain-of-subgroups-cyclic")

# ---------------------------------------------------------------------------
# Example: the eight subgroups of C_24.

G = cyclic(24)
subs = all_subgroups(G)
assert len(subs) == 8 and sorted(len(H) for H in subs) == [1, 2, 3, 4, 6, 8, 12, 24]
gen = {1: 24, 2: 12, 3: 8, 4: 6, 6: 4, 8: 3, 12: 2, 24: 1}
by_order = {}
for d, c in gen.items():
    H = cyc(G, c % 24)
    assert len(H) == d and H in subs
    assert H == frozenset(x for x in range(24) if d * x % 24 == 0)
    by_order[d] = H
covered = {1: [], 2: [1], 3: [1], 4: [2], 6: [2, 3], 8: [4], 12: [4, 6], 24: [8, 12]}
cov = covers(subs)
for d, below in covered.items():
    assert sorted(len(A) for (A, B) in cov if B == by_order[d]) == below
assert all((len(B) // len(A)) in (2, 3) for (A, B) in cov)
A, B = cyc(G, 9), cyc(G, 20)
assert A == cyc(G, 3) and len(A) == 8 and B == cyc(G, 4) and len(B) == 6
assert A & B == cyc(G, 12) and closure(G, list(A | B)) == frozenset(range(24))
assert lcm(3, 4) == 12 and gcd(3, 4) == 1
top = frozenset(range(24))
assert {X for (X, Y) in cov if Y == top} == {cyc(G, 2), cyc(G, 3)}
assert {Y for (X, Y) in cov if X == frozenset({0})} == {cyc(G, 12), cyc(G, 8)}
done("grp.foundations.eg-subgroups-of-c24")

# ---------------------------------------------------------------------------
# Example: C_30 as a cube, C_32 as a chain.

G = cyclic(30)
subs = all_subgroups(G)
assert len(subs) == 8
subsets = {}
for H in subs:
    S = frozenset(p for p in (2, 3, 5) if len(H) % p == 0)
    assert len(H) == prod(S)
    subsets[H] = S
for H in subs:
    for K in subs:
        assert (H <= K) == (subsets[H] <= subsets[K])
cov = covers(subs)
for H in subs:
    if len(H) in (6, 10, 15):
        assert sorted(len(A) for (A, B) in cov if B == H) == sorted(p for p in (2, 3, 5) if len(H) % p == 0)
G = cyclic(32)
subs = all_subgroups(G)
assert len(subs) == 6 and all(A <= B or B <= A for A in subs for B in subs)
chain = [cyc(G, c % 32) for c in (32, 16, 8, 4, 2, 1)]
assert [len(H) for H in chain] == [1, 2, 4, 8, 16, 32]
assert all(chain[i] < chain[i + 1] for i in range(5))
done("grp.foundations.eg-subgroups-of-c30-and-prime-powers")

# ---------------------------------------------------------------------------
# Example: the subgroup of order 4 in the units modulo 13.

assert [pow(2, k, 13) for k in range(1, 13)] == [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1]
U13 = units(13)
assert cyc(U13, 2) == frozenset(U13[0])
H = cyc(U13, 8)
assert [pow(8, k, 13) for k in range(1, 5)] == [8, 12, 5, 1]
assert H == frozenset({1, 5, 8, 12})
assert 5 * 5 % 13 == 12 and pow(5, 4, 13) == 1
assert frozenset(x for x in U13[0] if pow(x, 4, 13) == 1) == H
assert [x for x in U13[0] if order(U13, x) == 2] == [12] and pow(2, 6, 13) == 12
done("grp.foundations.eg-subgroup-of-order-4-mod-13")

# ---------------------------------------------------------------------------
# False statement: <g^a> has order n / a.

G3 = cyclic(3)
assert order(G3, 2) == 3 == 3 // gcd(3, 2) and cyc(G3, 2) == frozenset({0, 2, 4 % 3}) == frozenset(G3[0])
G = cyclic(12)
assert order(G, 8) == 3 == 12 // gcd(12, 8)
assert cyc(G, 8) == frozenset({0, 8, 4}) == cyc(G, 4) and 16 % 12 == 4
multiples = [8 * k for k in range(4)]
assert multiples == [0, 8, 16, 24] and [m % 12 == 0 for m in multiples] == [True, False, False, True]
# (3, 2) is the smallest witness with 1 <= a <= n: none for n = 1, 2 (every such a divides n).
witnesses = [(n, a) for n in range(1, 13) for a in range(1, n + 1)
             if len(cyc(cyclic(n), a % n)) * a != n]
assert witnesses[0] == (3, 2) and all(n >= 3 for n, _ in witnesses)
assert all(n % a == 0 for n in (1, 2) for a in range(1, n + 1))
assert (12, 8) in witnesses
# Without the bound on a: n = 1, a = 2 gives <g^2> = {e} of order 1, not 1/2.
assert len(cyc(cyclic(1), 2 % 1)) == 1 and 1 / 2 != 1
done("grp.foundations.false-power-subgroup-order")

# The V_4 witnesses (false statements on abelian groups and on proper subgroups; Exercises 3(d), 6).
subs = all_subgroups(V4)
assert len(subs) == 5 and not is_cyclic(V4)
assert sorted(len(H) for H in subs) == [1, 2, 2, 2, 4]
assert all(is_cyclic((sorted(H), V4[1], 0)) for H in subs if len(H) < 4)
assert all(power(V4, x, 2) == 0 for x in V4[0])  # x^2 = e has four solutions
for p in (2, 3):  # groups of order 2 and 3 are cyclic, so V_4 is the least witness
    assert is_cyclic(cyclic(p))
A, B = [H for H in subs if len(H) == 2][:2]
assert not A <= B and not B <= A
instance("grp.foundations.false-all-proper-subgroups-cyclic")
instance("grp.foundations.false-one-subgroup-per-order-abelian")

# ---------------------------------------------------------------------------
# Exercise 1: C_18.

G = cyclic(18)
assert sorted(divisors(18)) == [1, 2, 3, 6, 9, 18]
assert {c: len(cyc(G, c % 18)) for c in divisors(18)} == {1: 18, 2: 9, 3: 6, 6: 3, 9: 2, 18: 1}
assert len(all_subgroups(G)) == 6
for k, c, d in ((12, 6, 3), (8, 2, 9), (15, 3, 6), (-3, 3, 6)):
    assert cyc(G, k % 18) == cyc(G, c) and len(cyc(G, c)) == d and gcd(18, k) == c
assert cyc(G, 10) == cyc(G, 4) == cyc(G, 2)
assert cyc(G, 10) <= cyc(G, 4)
assert not cyc(G, 15) <= cyc(G, 8)
assert cyc(G, 12) <= cyc(G, 15)
done("x.grp.foundations.subgroups-of-cyclic.01")

# Exercise 2: the units modulo 17.

assert [pow(3, k, 17) for k in range(1, 17)] == [3, 9, 10, 13, 5, 15, 11, 16, 14, 8, 7, 4, 12, 2, 6, 1]
U17 = units(17)
assert sorted(pow(3, k, 17) for k in range(1, 17)) == U17[0]
assert [13, 169 % 17, 208 % 17, 52 % 17] == [13, 16, 4, 1]
assert cyc(U17, 13) == frozenset({1, 4, 13, 16})
assert cyc(U17, 9) == frozenset({1, 2, 4, 8, 9, 13, 15, 16})
assert [pow(3, 2 * k, 17) for k in range(1, 9)] == [9, 13, 15, 16, 8, 4, 2, 1]
assert frozenset(x for x in U17[0] if pow(x, 4, 17) == 1) == cyc(U17, 13)
assert frozenset(x for x in U17[0] if pow(x, 8, 17) == 1) == cyc(U17, 9)
assert [x for x in U17[0] if order(U17, x) == 2] == [16]
assert len(all_subgroups(U17)) == 5
done("x.grp.foundations.subgroups-of-cyclic.02")

# Exercise 7: C_36.

G = cyclic(36)
subs = all_subgroups(G)
assert len(subs) == 9
assert {c: len(cyc(G, c % 36)) for c in (1, 2, 3, 4, 6, 9, 12, 18, 36)} == \
    {1: 36, 2: 18, 3: 12, 4: 9, 6: 6, 9: 4, 12: 3, 18: 2, 36: 1}
cov = covers(subs)
grid = {H: (next(i for i in range(3) if len(H) % 2 ** (i + 1)), next(j for j in range(3) if len(H) % 3 ** (j + 1)))
        for H in subs}
for (A, B) in cov:
    (i, j), (k, l) = grid[A], grid[B]
    assert (k - i, l - j) in ((1, 0), (0, 1))
assert len(cov) == 12  # the edges of a 3 x 3 grid
top, bottom = frozenset(range(36)), frozenset({0})
assert {X for (X, Y) in cov if Y == top} == {cyc(G, 2), cyc(G, 3)}
assert {Y for (X, Y) in cov if X == bottom} == {cyc(G, 18), cyc(G, 12)}
A, B = cyc(G, 8), cyc(G, 30)
assert A == cyc(G, 4) and len(A) == 9 and B == cyc(G, 6) and len(B) == 6
assert A & B == cyc(G, 12) and len(A & B) == 3
J = closure(G, list(A | B))
assert J == cyc(G, 2) and len(J) == 18
assert longest_chain(subs) == 4
assert [len(cyc(G, c % 36)) for c in (36, 18, 9, 3, 1)] == [1, 2, 4, 12, 36]
done("x.grp.foundations.subgroups-of-cyclic.07")

# Exercise 9: numbers of subgroups.

def tau(n):
    return len(divisors(n))


for n in (60, 64, 97, 100):
    assert len(all_subgroups(cyclic(n))) == tau(n)
assert [tau(n) for n in (60, 64, 97, 100)] == [12, 7, 2, 9]
for k, n0 in ((5, 16), (6, 12), (8, 24)):
    assert tau(n0) == k and all(tau(n) != k for n in range(1, n0))
    assert len(all_subgroups(cyclic(n0))) == k
assert (tau(32), tau(128), tau(30)) == (6, 8, 8)
done("x.grp.foundations.subgroups-of-cyclic.09")

# ---------------------------------------------------------------------------
# Instances for Exercises 8, 13, 15 and 17.

# Exercise 8, on a window of exponents in the infinite cyclic group (as integers).
W = range(-200, 201)


def mult(k):
    return {x for x in W if (x == 0 if k == 0 else x % k == 0)}


def join_window(j, k):
    # The join of jZ and kZ is jZ + kZ; its members in the window are found from a, b in a range.
    return {a * j + b * k for a in range(-60, 61) for b in range(-60, 61)} & set(W)


assert mult(12) & mult(18) == mult(36) and join_window(12, 18) == mult(6)
assert mult(-4) == mult(4) and mult(4) & mult(6) == mult(12) and join_window(4, 6) == mult(2)
assert mult(0) & mult(7) == mult(0) and join_window(0, 7) == mult(7)
assert [k for k in range(1, 50) if mult(12) <= mult(k)] == [1, 2, 3, 4, 6, 12]
assert [k for k in range(1, 50) if mult(36) < mult(k) < mult(6)] == [12, 18]
instance("x.grp.foundations.subgroups-of-cyclic.08")

# Exercise 13: S_3 (proper subgroups cyclic, group not), C_4 (three subgroups), smaller groups fewer.
S3 = s3()
subs = all_subgroups(S3)
assert len(subs) == 6 and not is_cyclic(S3)
assert all(any(cyc(S3, x) == H for x in H) for H in subs if len(H) < 6)
assert len(all_subgroups(cyclic(4))) == 3
assert [len(all_subgroups(cyclic(n))) for n in (1, 2, 3)] == [1, 2, 2]
instance("x.grp.foundations.subgroups-of-cyclic.13")

# Exercise 15: D(m) and D(n) order-isomorphic exactly when the exponent lists agree, n <= 100.


def exponents(n):
    out, p = [], 2
    while n > 1:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n, e = n // p, e + 1
            out.append(e)
        p += 1
    return tuple(sorted(out))


def order_isomorphic(m, n):
    P, Q = divisors(m), divisors(n)
    if len(P) != len(Q):
        return False
    below = lambda S, x: sum(1 for y in S if x % y == 0)
    above = lambda S, x: sum(1 for y in S if y % x == 0)
    P = sorted(P, key=lambda x: (below(P, x), above(P, x)))
    img = {}

    def extend(i):
        if i == len(P):
            return True
        x = P[i]
        for y in Q:
            if y in img.values() or below(Q, y) != below(P, x) or above(Q, y) != above(P, x):
                continue
            if all((x % a == 0) == (y % img[a] == 0) and (a % x == 0) == (img[a] % y == 0) for a in img):
                img[x] = y
                if extend(i + 1):
                    return True
                del img[x]
        return False
    return extend(0)


for m in range(1, 101):
    for n in range(m, 101):
        if len(divisors(m)) == len(divisors(n)):
            assert order_isomorphic(m, n) == (exponents(m) == exponents(n)), (m, n)
assert order_isomorphic(12, 18) and order_isomorphic(8, 27) and order_isomorphic(6, 10)
assert order_isomorphic(72, 200) and not order_isomorphic(24, 30) and order_isomorphic(2, 3)
instance("x.grp.foundations.subgroups-of-cyclic.15")

# Exercise 17: numbers of subgroups of C_n, n <= 200; groups with few subgroups are cyclic.
for n in range(1, 201):
    t = tau(n)
    e = exponents(n)
    if t == 3:
        assert e == (2,)
    if t == 4:
        assert e in ((3,), (1, 1))
for n in range(1, 61):
    assert len(all_subgroups(cyclic(n))) == tau(n)
for name, G in small.items():
    assert len(all_subgroups(G)) >= 5
assert len(all_subgroups(V4)) == 5
instance("x.grp.foundations.subgroups-of-cyclic.17")
