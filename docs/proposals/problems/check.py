#!/usr/bin/env python3
"""Work out again, from the definitions, the numbers in examples.yaml: python3 docs/proposals/problems/check.py"""
from collections import Counter
from math import gcd, isqrt, sqrt


def square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def two(n):
    return any(square(n - a * a) for a in range(isqrt(n) + 1))


def three(n):
    return any(two(n - a * a) for a in range(isqrt(n) + 1))


def ways(n):
    return sum((1 if n == a * a else 2) for a in range(-isqrt(n), isqrt(n) + 1) if square(n - a * a))


# The ladder
m = 9 * 7 * 11 * 19 * 23 * 31
assert m == 9388071
assert not any(two((m * m + t) // 4) for t in range(3, 32, 4))


def often(p, n):
    return 0 if n % p else 1 + often(p, n // p)


def rule(m, t):
    return any(often(p, t) % 2 and 2 * often(p, m) > often(p, t) for p in (3, 7, 11, 19, 23, 31))


assert all(rule(m, t) for t in range(3, 32, 4))
assert not any(all(rule(m // p, t) for t in range(3, 32, 4)) for p in (3, 7, 11, 19, 23, 31))
assert not any(two((207**2 + t) // 4) for t in range(3, 32, 4))
assert two(10**8) and two(10**8 + 1) and 1 + 2 * sqrt(2) * (10**8 + 1) ** 0.25 + 1 < 285
assert [n for n in range(1493, 1509) if two(n)] == [1493, 1508]
assert not any(two(n) for n in range(2988, 3016, 2)) and 30**2 + 60**2 == 4500 and 3 * 1493 < 4500 < 3 * 1508
for a in range(1, 12):
    for d in range(1, 12):
        assert sum(not two(a + k * d) for k in range(200)) > 20
assert all(two(n + i) for k in range(1, 30) for n in [4 * k**4 + 4 * k**2] for i in range(3))
assert [n for n in range(9) if two(n) and two(n + 1) and two(n + 2)] == [0, 8]
# Exactly 2027
count, seen = 0, []
around = Counter(a * a + b * b for a in range(-45, 46) for b in range(-45, 46))
for d in sorted(around):
    count += around[d]
    seen.append(count)
assert seen[:5] == [1, 5, 9, 13, 21] and 2027 not in seen
far = sorted((a - sqrt(2)) ** 2 + (b - 1 / 3) ** 2 for a in range(-45, 48) for b in range(-45, 46))
assert min(y - x for x, y in zip(far[:3000], far[1:])) > 1e-4
for q in range(1, 7):                 # a centre with two fractions always has a tie
    for r in range(q + 1):
        for s in range(q + 1):
            g = gcd(r, s)
            x, y = (s // g, -r // g) if g else (1, 0)
            assert (q * x - r) ** 2 + (q * y - s) ** 2 == (q * x + r) ** 2 + (q * y + s) ** 2
# First moves
assert not any(square(2**k - a * a - b * b) and 2**k - a * a - b * b > 0
               for k in range(1, 12) for a in range(1, 46) for b in range(1, 46))
assert ways(5**10 * 13) == 88
assert 50**2 + 1 == 49**2 + 10**2 == 2501 == 41 * 61 and gcd(2440, 2501) == 61
assert not any(three(7 * q * q) for q in range(1, 40))
# The paper
assert [n for n in range(2028, 2032) if two(n)] == [2029] and [n for n in range(2028, 2032) if three(n)] == [2028, 2029, 2030]
assert [(x, isqrt(650 - x * x)) for x in range(19) if square(650 - x * x)] == [(5, 25), (11, 23), (17, 19)]
assert (4389**2 - 1) // 4 == 4815830 and not any(two(4815830 + i) for i in range(1, 6))
fail = {n for n in range(1, 2000) if not three(n)}
pairs = [n for n in fail if n + 1 in fail]
assert min(pairs) == 111 and not any(n + 2 in fail for n in pairs) and {128 * b + 111 for b in range(14)} <= set(pairs)
assert ways(25) // 4 == 3
for n in range(1, 300):
    assert ways(n) == 4 * sum({1: 1, 3: -1}.get(d % 4, 0) for d in range(1, n + 1) if n % d == 0)
print("all numbers agree")
