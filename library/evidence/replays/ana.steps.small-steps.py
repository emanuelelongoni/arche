"""Motions calculated in small steps: every experiment quoted in the inquiry `small-steps`.

    python3 library/evidence/replays/ana.steps.small-steps.py          print the results
    python3 library/evidence/replays/ana.steps.small-steps.py --write  write them beside this file as JSON

Covers: ana.steps.one-step, ana.steps.midpoint, ana.steps.eg-growth, ana.steps.false-more-exact,
ana.steps.eg-fast-and-slow, ana.steps.oscillator, ana.steps.rounded, ana.steps.two-motions, x.ana.steps.areas.
Only the Python standard library is used. Numbers are experiments in double precision unless a
Fraction is named. They are no proofs.
"""
import json
import math
import pathlib
import sys
from fractions import Fraction

out = {"python": sys.version.split()[0]}


def euler(f, y, h):
    return [a + h * b for a, b in zip(y, f(y))]


def midpoint(f, y, h):
    half = [a + h / 2 * b for a, b in zip(y, f(y))]
    return [a + h * b for a, b in zip(y, f(half))]


def classical(f, y, h):
    k1 = f(y)
    k2 = f([a + h / 2 * k for a, k in zip(y, k1)])
    k3 = f([a + h / 2 * k for a, k in zip(y, k2)])
    k4 = f([a + h * k for a, k in zip(y, k3)])
    return [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]


# 1. y' = y from 1, up to the time 1: errors against e
rows = []
for n in (10, 20, 40, 80):
    row = {"n": n}
    for name, step in (("euler", euler), ("midpoint", midpoint), ("four stages", classical)):
        y = [1.0]
        for _ in range(n):
            y = step(lambda v: v, y, 1 / n)
        row[name] = float(f"{math.e - y[0]:.3g}")
    rows.append(row)
out["y' = y, error at the time 1"] = rows

# 2. Too many steps: Euler with six decimal digits kept after each step, that is, z + z/n rounded
#    to a whole multiple of 10^-5, the larger one if two are equally near. In whole numbers.
rounded = []
for n in (10, 100, 1000, 10000, 100000):
    y = 100000
    for _ in range(n):
        y = (2 * y * (n + 1) + n) // (2 * n)
    rounded.append({"n": n, "error": float(f"{math.e - y / 100000:.3g}")})
out["y' = y by Euler with six digits, error at the time 1"] = rounded

# 3. The two-step rule of order three, y' = y, the second value exact
def two_step(n, kind):
    h = 1 / n
    z = [1.0, math.exp(h)]
    for k in range(n - 1):
        a, b = z[k], z[k + 1]
        if kind == "wild":
            z.append(-4 * b + 5 * a + h * (4 * b + 2 * a))
        else:
            z.append(b + h * (1.5 * b - 0.5 * a))
    return z[n]
out["two-step rules, y' = y, error at the time 1"] = [
    {"n": n, "wild": float(f"{math.e - two_step(n, 'wild'):.3g}"),
     "tame": float(f"{math.e - two_step(n, 'tame'):.3g}")} for n in (5, 10, 20, 40)]

# 4. y' = -1000 (y - cos t), y(0) = 0, up to the time 1
def stiff(n, kind):
    h, y, t = 1 / n, 0.0, 0.0
    for _ in range(n):
        if kind == "explicit":
            y = y - 1000 * h * (y - math.cos(t))
        elif kind == "implicit":
            y = (y + 1000 * h * math.cos(t + h)) / (1 + 1000 * h)
        else:
            y = (y - 500 * h * (y - math.cos(t)) + 500 * h * math.cos(t + h)) / (1 + 500 * h)
        t += h
    return y
# the exact solution is a cos t + b sin t + c exp(-1000 t)
a = 1000 ** 2 / (1000 ** 2 + 1)
b = 1000 / (1000 ** 2 + 1)
exact = a * math.cos(1) + b * math.sin(1) - a * math.exp(-1000)
out["fast and slow, exact value at the time 1"] = round(exact, 8)
out["fast and slow, error at the time 1"] = [
    {"n": n, **{k: float(f"{exact - stiff(n, k):.3g}") for k in ("explicit", "implicit", "trapezium")}}
    for n in (10, 50, 100, 499, 501, 1000)]

# 5. The oscillator q' = p, p' = -q from (1, 0), ten turns with 63 steps for each unit turn of 2 pi
def oscillator(n, h):
    e, i, s = (1.0, 0.0), (1.0, 0.0), (1.0, 0.0)
    lo = hi = 1.0
    for _ in range(n):
        e = (e[0] + h * e[1], e[1] - h * e[0])
        d = 1 + h * h
        i = ((i[0] + h * i[1]) / d, (i[1] - h * i[0]) / d)
        p = s[1] - h * s[0]
        s = (s[0] + h * p, p)
        r = math.hypot(*s)
        lo, hi = min(lo, r), max(hi, r)
    return math.hypot(*e), math.hypot(*i), lo, hi
n = 628
r = oscillator(n, 0.1)
out["oscillator, h = 0.1, 628 steps: radius"] = {
    "euler": round(r[0], 3), "implicit euler": round(r[1], 4),
    "mixed, smallest": round(r[2], 4), "mixed, largest": round(r[3], 4)}

# 6. A planet: q'' = -q/|q|^3 with eccentricity 0.6, 1000 turns. Both methods ask for the force 400 times
# in each turn: leapfrog makes 400 steps, the method with four stages makes 100.
def planet(kind, per, turns=1000):
    e = 0.6
    q, p = [1 - e, 0.0], [0.0, math.sqrt((1 + e) / (1 - e))]
    h = 2 * math.pi / per

    def g(q):
        r3 = math.hypot(*q) ** 3
        return [-q[0] / r3, -q[1] / r3]

    def energy():
        return (p[0] ** 2 + p[1] ** 2) / 2 - 1 / math.hypot(*q)

    def area():
        return q[0] * p[1] - q[1] * p[0]
    e0, a0, worst, wa = energy(), area(), 0.0, 0.0
    at = {}
    for k in range(1, turns * per + 1):
        if kind == "classical":
            y = classical(lambda v: [v[2], v[3]] + g(v[:2]), q + p, h)
            q, p = y[:2], y[2:]
        else:
            f = g(q)
            p = [p[0] + h / 2 * f[0], p[1] + h / 2 * f[1]]
            q = [q[0] + h * p[0], q[1] + h * p[1]]
            f = g(q)
            p = [p[0] + h / 2 * f[0], p[1] + h / 2 * f[1]]
        worst = max(worst, abs(energy() - e0))
        wa = max(wa, abs(area() - a0))
        if k % per == 0 and k // per in (1, 10, 100, 1000):
            at[k // per] = float(f"{energy() - e0:.2g}")
    return {"energy error after turns": at, "largest energy error": float(f"{worst:.2g}"),
            "largest change of the area rate": float(f"{wa:.2g}")}
out["planet, leapfrog"] = planet("leapfrog", 400)
out["planet, classical four stages"] = planet("classical", 100)

# 7. The rounded oscillator on the grid of whole numbers, exact arithmetic
def step(q, p, h=Fraction(1, 10)):
    p = p - round(h * q)
    q = q + round(h * p)
    return q, p
def back(q, p, h=Fraction(1, 10)):
    q = q - round(h * p)
    p = p + round(h * q)
    return q, p
orbits = []
for start in ((10, 0), (100, 0), (1000, 0)):
    x, k, big = step(*start), 1, 0
    while x != start:
        x, k = step(*x), k + 1
        big = max(big, math.hypot(*x))
    orbits.append({"start": start, "steps until it returns": k, "largest radius": round(big, 2)})
out["rounded oscillator, h = 1/10"] = orbits
x = (1000, 0)
for _ in range(10000):
    x = step(*x)
for _ in range(10000):
    x = back(*x)
out["ten thousand steps and back"] = x
# ordinary oscillator, forward and back by Euler
y = [1.0, 0.0]
for _ in range(1000):
    y = euler(lambda v: [v[1], -v[0]], y, 0.01)
for _ in range(1000):
    y = euler(lambda v: [v[1], -v[0]], y, -0.01)
out["Euler, a thousand steps of 0.01 and back, from (1, 0)"] = [round(v, 4) for v in y]

# 8. Two motions in turn: A = (0 1; 0 0), B = (0 0; -1 0), n steps up to the time 1
def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def two(n, sym):
    h = 1 / n
    A = lambda s: [[1, s], [0, 1]]
    B = lambda s: [[1, 0], [-s, 1]]
    m = mul(mul(A(h / 2), B(h)), A(h / 2)) if sym else mul(A(h), B(h))
    r = [[1, 0], [0, 1]]
    for _ in range(n):
        r = mul(r, m)
    c, s = math.cos(1), math.sin(1)
    return max(abs(r[0][0] - c), abs(r[0][1] - s), abs(r[1][0] + s), abs(r[1][1] - c))
out["two motions in turn, largest error of an entry"] = [
    {"n": n, "in turn": float(f"{two(n, False):.3g}"), "symmetric": float(f"{two(n, True):.3g}")}
    for n in (10, 20, 40, 80)]

if __name__ == "__main__":
    text = json.dumps(out, indent=1, ensure_ascii=False)
    if "--write" in sys.argv:
        pathlib.Path(__file__).with_suffix(".json").write_text(text + "\n")
    print(text)
