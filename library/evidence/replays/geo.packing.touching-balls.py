"""Exact arithmetic behind geo.packing.space-polynomial, geo.packing.delsarte-space and geo.packing.eight-unique.

Run:  python3 library/evidence/replays/geo.packing.touching-balls.py
Only integers and fractions of the standard library are used. An inequality between a number and a
multiple of a square root is decided by squaring. Every check is an assertion, and the numbers that the
atoms print are collected in the JSON output, which is kept beside this file.
"""
import json
import platform
from fractions import Fraction as Q
from itertools import product
from math import comb, floor

out = {"python": platform.python_version()}


def legendre(n):
    """Coefficients of P_n, lowest degree first, by the recursion."""
    p, q = [Q(1)], [Q(0), Q(1)]
    for k in range(1, n):
        r = [Q(0)] + [Q(2 * k + 1, k + 1) * c for c in q]
        for i, c in enumerate(p):
            r[i] -= Q(k, k + 1) * c
        p, q = q, r
    return p if n == 0 else q


def combine(*terms):
    r = [Q(0)] * max(len(p) for _, p in terms)
    for c, p in terms:
        for i, x in enumerate(p):
            r[i] += c * x
    return r


def value(p, x):
    y = Q(0)
    for c in reversed(p):
        y = y * x + c
    return y


def times(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def bernstein(p, u, v):
    """The numbers b_i with p(t) = sum of C(n,i) b_i x^i (1-x)^(n-i), where t = u + (v-u)x."""
    n, h = len(p) - 1, v - u
    c = [Q(0)] * (n + 1)
    for k, a in enumerate(p):
        for i in range(k + 1):
            c[i] += a * comb(k, i) * u ** (k - i) * h**i
    return [sum(c[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1)) for i in range(n + 1)]


def surd_less(a, b, d):
    """a < b * sqrt(d) for a, b > 0."""
    assert a > 0 and b > 0
    return a * a < b * b * d


# ── The polynomial for space ────────────────────────────────────────────────────────────────
WEIGHTS = {0: 105, 1: 186, 2: 368, 3: 182, 4: 209, 9: 45}
F = combine(*[(c, legendre(k)) for k, c in WEIGHTS.items()])
F128 = [128 * c for c in F]
assert F128 == [-80, 3039, -29664, -149660, 117040, 810810, 0, -1158300, 0, 546975]
assert value(F, Q(1)) == 1095
g = [c * (-1) ** i for i, c in enumerate(F128)]  # 128 F(-a)
minus = lambda p: [-c for c in p]
claims = {
    "-128F": (minus(F128), [Q(-29, 41), Q(-5, 12), Q(-1, 8), Q(1, 20), Q(1, 2)]),
    "128(270 - g)": (combine((1, [Q(128 * 270)]), (-1, g)), [Q(12, 17), Q(9, 10), Q(12, 13), Q(1)]),
    "128(1950a^2 - 2225a + 599 - g)": (combine((128, [Q(599), Q(-2225), Q(1950)]), (-1, g)), [Q(12, 17), Q(9, 10), Q(12, 13), Q(1)]),
    "128(1400a^2 - 1325a + 238 - g)": (combine((128, [Q(238), Q(-1325), Q(1400)]), (-1, g)), [Q(12, 17), Q(9, 10), Q(12, 13), Q(1)]),
}
out["tables, rounded down"] = {}
for name, (p, cuts) in claims.items():
    rows = {}
    for u, v in zip(cuts, cuts[1:]):
        b = bernstein(p, u, v)
        assert min(b) > 0, (name, u, v)
        # the expansion is what it says
        for x in (Q(0), Q(1, 3), Q(5, 7), Q(1)):
            assert value(p, u + (v - u) * x) == sum(comb(9, i) * b[i] * x**i * (1 - x) ** (9 - i) for i in range(10))
        rows[f"{u} to {v}"] = [floor(10 * c) / 10 if c < 10 else floor(c) for c in b]
    out["tables, rounded down"][name] = rows
assert 2 * 29**2 > 41**2 and 2 * 12**2 < 17**2  # 12/17 < 1/sqrt(2) < 29/41

# ── The values of the two parabolas at the corners ──────────────────────────────────────────
# two points: 3148 - 2225 r2;  1950(1 + r3/4) - 2225(r6 + 3 r2)/4 + 1198;  4123 - 2225 r3
assert surd_less(Q(3148 - 270), Q(2225), 2)
assert surd_less(Q(4123 - 270), Q(2225), 3)
hi3, lo2, lo6 = Q(17321, 10000), Q(14142, 10000), Q(24494, 10000)
assert hi3**2 > 3 and lo2**2 < 2 and lo6**2 < 6
second = 1950 * (1 + hi3 / 4) - 2225 * (lo6 + 3 * lo2) / 4 + 1198
assert second < 270
# three points: 2814 - 3975/r2;  26450/9... with 17/9 and 5 r2/3;  3514 - 1325 r6
assert surd_less(Q(2814 - 270), Q(3975, 2), 2)
assert surd_less(Q(17, 9) * 1400 + 714 - 270, Q(6625, 3), 2)
assert surd_less(Q(3514 - 270), Q(1325), 6)
out["corners"] = {
    "two points": [round(3148 - 2225 * 2**0.5, 3), round(1950 * (1 + 3**0.5 / 4) - 2225 * (6**0.5 + 3 * 2**0.5) / 4 + 1198, 3), round(4123 - 2225 * 3**0.5, 3)],
    "three points": [round(2814 - 3975 / 2**0.5, 3), round(17 / 9 * 1400 + 714 - 6625 / 3 * 2**0.5, 3), round(3514 - 1325 * 6**0.5, 3)],
}

# ── What Delsarte's bound gives in space ────────────────────────────────────────────────────
f = times([Q(-1), Q(2)], times(times([Q(1), Q(3)], [Q(1), Q(3)]), times([Q(8), Q(9)], [Q(8), Q(9)])))
rest, coefficient = f[:], [Q(0)] * 6
for k in range(5, -1, -1):
    P = legendre(k)
    coefficient[k] = rest[k] / P[k]
    rest = combine((1, rest), (-coefficient[k], P))
assert all(c > 0 for c in coefficient) and not any(rest)
out["f = (2t-1)(3t+1)^2(9t+8)^2"] = {"coefficients": [str(c) for c in coefficient], "f(1)/c_0": str(value(f, Q(1)) / coefficient[0])}
assert 13 < value(f, Q(1)) / coefficient[0] < 14

points = {Q(-1): 11, Q(-19, 20): 10, Q(-9, 10): 31, Q(-17, 20): 12, Q(-1, 2): 63, Q(-9, 20): 58, Q(-1, 4): 19, Q(-1, 5): 54, Q(-3, 20): 29, Q(1, 2): 194}
assert sum(points.values()) == 481
least = None
old, new = {t: Q(1) for t in points}, {t: t for t in points}
for k in range(1, 700):
    if k > 1:
        old, new = new, {t: ((2 * k - 1) * t * new[t] - (k - 1) * old[t]) / k for t in points}
    A = 40 + sum(w * new[t] for t, w in points.items())
    assert A > 0, k
    least = min(least or (A, k), (A, k))
out["smallest 40 A_k for 1 <= k < 700"] = {"k": least[1], "value": str(least[0])}
# sum of w/sqrt(1-t^2) over t != -1 is less than 592: bound each root from below by a fraction
total = Q(0)
for t, w in points.items():
    if t != -1:
        s2 = 1 - t * t
        s = Q(floor(float(s2) ** 0.5 * 10**6) - 1, 10**6)
        assert s * s < s2
        total += w / s
assert total < 592 and Q(592) ** 2 * Q(22, 7) / 1400 < 29**2
out["sum of the weights over the sines, below"] = 592

# ── The roots of E8, and those with x7 = -x8 ────────────────────────────────────────────────
roots = [v for v in product((-2, 0, 2), repeat=8) if sum(c * c for c in v) == 8] + [v for v in product((-1, 1), repeat=8) if v.count(-1) % 2 == 0]
assert len(roots) == 240 and all(sum(a * b for a, b in zip(u, v)) % 4 == 0 for u in roots for v in roots)
simple = [(1, -1, -1, -1, -1, -1, -1, 1), (2, 2, 0, 0, 0, 0, 0, 0)] + [tuple(2 if j == i - 2 else -2 if j == i - 3 else 0 for j in range(8)) for i in range(3, 9)]
assert all(s in roots for s in simple) and all(s[6] == -s[7] for s in simple[:7]) and simple[7][6] != -simple[7][7]
out["roots of E8"], out["roots of E7"] = len(roots), sum(v[6] == -v[7] for v in roots)
assert out["roots of E7"] == 126

print(json.dumps(out, indent=1))
