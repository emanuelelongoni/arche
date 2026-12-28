"""Laws calculated on grids and with finite pieces: every table quoted in the inquiries `grid` and `finite-pieces`.

    python3 library/evidence/replays/ana.grid.grids-and-pieces.py          print the results
    python3 library/evidence/replays/ana.grid.grids-and-pieces.py --write  write them beside this file as JSON

Covers: ana.grid.reach, ana.grid.upwind, ana.grid.false-reach, ana.grid.waves-test, ana.grid.heat-steps,
ana.grid.heat-implicit, ana.grid.aliasing, ana.grid.no-order, x.ana.grid.parabola, ana.pieces.string-exact,
ana.pieces.layer, ana.pieces.mesh, ana.pieces.eg-squares, ana.pieces.question.
Only the Python standard library is used. Numbers are experiments in double precision unless a
Fraction is named. They are no proofs.
"""
import cmath
import json
import math
import pathlib
import struct
import sys
from fractions import Fraction

out = {"python": sys.version.split()[0]}
sig = lambda x, n=4: float(f"{float(x):.{n}g}")
single = lambda x: struct.unpack("f", struct.pack("f", x))[0]
pi = math.pi


def apply(v, w, ring=False, left=0, right=0):
    """One step with the weights (left neighbour, place, right neighbour)."""
    n = len(v)
    old = lambda i: v[i % n] if ring else left if i < 0 else right if i >= n else v[i]
    return [w[0] * old(i - 1) + w[1] * v[i] + w[2] * old(i + 1) for i in range(n)]


half = Fraction(1, 2)
LEFT, BOTH, PARABOLA = (half, half, 0), (half / 2, 1, -half / 2), (Fraction(3, 8), Fraction(3, 4), Fraction(-1, 8))
floats = lambda w: tuple(map(float, w))

# 1. A river with two columns a step
v = [1, 2, 1, 0, 0, 0, 0]
rows = [v]
for _ in range(2):
    rows.append(apply(rows[-1], (2, -1, 0)))
out["river, two columns a step"] = rows

# 2. The hump cos(pi x/0.4)^2, moved by 1/4 in n steps with r = 1/2: largest errors
hump = lambda x: math.cos(pi * x / 0.4) ** 2 if abs(x) < 0.2 else 0.0
rows = []
for n in (10, 20, 40, 80, 160):
    h, side = 0.5 / n, 4 * n
    row = {"steps": n}
    for name, w in (("left", LEFT), ("both", BOTH)):
        v = [hump(i * h) for i in range(-side, side + 1)]
        for _ in range(n):
            v = apply(v, floats(w))
        row[name] = sig(max(abs(x - hump((i - side) * h - 0.25)) for i, x in enumerate(v)), 3)
    rows.append(row)
out["hump, largest errors"] = rows

# 3. A sine and a corner on a ring of N places, N steps with r = 1/2, asking both neighbours
rows = []
for n in (100, 200, 400):
    x = [2 * pi * j / n for j in range(n)]
    truth = [math.sin(t - pi) for t in x]
    row = {"places": n}
    v = [math.sin(t) for t in x]
    for _ in range(n):
        v = apply(v, floats(BOTH), ring=True)
    row["16 digits (depends on the machine)"] = sig(max(abs(a - b) for a, b in zip(v, truth)), 2)
    v = [single(math.sin(t)) for t in x]
    for _ in range(n):
        v = [single(v[i] - single(0.25 * single(v[(i + 1) % n] - v[i - 1]))) for i in range(n)]
    row["7 digits (depends on the machine)"] = sig(max(abs(a - b) for a, b in zip(v, truth)), 2)
    g = (1 - 0.5j * math.sin(2 * pi / n)) ** n
    row["no rounding"] = sig(max(abs((g * cmath.exp(1j * t)).imag - b) for t, b in zip(x, truth)), 2)
    rows.append(row)
out["sine on a ring, asking both"] = rows
rows = {}
for n in (20, 40, 80, 100):
    corner = lambda j: abs(Fraction(2 * (j % n), n) - 1)
    v = [corner(j) for j in range(n)]
    # integers: 4 new = 4 old - right + left
    u = [int(x * n) for x in v]
    for _ in range(n):
        u = [4 * u[i] - u[(i + 1) % n] + u[i - 1] for i in range(n)]
    rows[n] = sig(max(abs(Fraction(u[j], n * 4 ** n) - corner(j - n // 2)) for j in range(n)), 2)
out["corner on a ring, asking both, exact fractions"] = rows

# 4. A rod with cold ends, a tent at the start, the middle at the time 1/10
tent = lambda m: [1 - abs(2 * j / m - 1) for j in range(m + 1)]


def new_neighbours(v, s):
    c, d, n = [0.0], [0.0], len(v) - 1
    for j in range(1, n):
        p = 1 + 2 * s - s * c[-1]
        c.append(s / p)
        d.append((v[j] + s * d[-1]) / p)
    w = [0.0] * (n + 1)
    for j in range(n - 1, 0, -1):
        w[j] = d[j] + c[j] * w[j + 1]
    return w


def old_neighbours(v, s):
    return [0.0] + [v[j] + s * (v[j - 1] - 2 * v[j] + v[j + 1]) for j in range(1, len(v) - 1)] + [0.0]


def rod(rule, m, n):
    v = tent(m)
    for _ in range(n):
        v = rule(v, 0.1 / n * m * m)
    return sig(v[m // 2])


out["rod, old neighbours"] = {f"{m} pieces, {n} steps": rod(old_neighbours, m, n) for m, n in ((10, 20), (20, 80), (100, 2000), (100, 1960))}
out["rod, new neighbours, 100 pieces"] = {n: rod(new_neighbours, 100, n) for n in (20, 100, 200)}
out["rod, true middle"] = sig(sum(8 / (pi * j) ** 2 * math.exp(-(pi * j) ** 2 / 10) for j in range(1, 60, 2)))


# 5. Waves: the slope of exp(sin x), and the function with a corner
def shares(f, n):
    return {j: sum(f(2 * pi * l / n) * cmath.exp(-2j * pi * j * l / n) for l in range(n)) / n for j in range(-(n // 2), n // 2 + 1)}


rows = []
for n in (9, 17, 33):
    f = lambda x: math.exp(math.sin(x))
    c, h = shares(f, n), 2 * pi / n
    true = [math.cos(l * h) * f(l * h) for l in range(n)]
    rows.append({"points": n,
                 "neighbours": sig(max(abs((f((l + 1) * h) - f((l - 1) * h)) / 2 / h - t) for l, t in enumerate(true)), 2),
                 "waves": sig(max(abs(sum(1j * j * g * cmath.exp(1j * j * l * h) for j, g in c.items()).real - t) for l, t in enumerate(true)), 1)})
out["slope of exp(sin x)"] = rows
rows = {}
for n in (9, 17, 33, 65):
    c = shares(lambda x: abs(x - pi), n)
    # coefficients of a real even function: a sum of cosines
    rows[n] = sig(max(abs(sum((g * cmath.exp(1j * j * x)).real for j, g in c.items()) - abs(x - pi)) for x in (2 * pi * i / 2000 for i in range(2001))), 2)
out["corner |x - pi|, largest error of the sum of waves"] = rows

# 6. A front, r = 1/2: after 8 steps, and the highest value and the number of values in (0.1, 0.9) after 40
def looks_first(v, r):
    n = len(v)
    old = lambda i: 1 if i < 0 else 0 if i >= n else v[i]

    def slope(i):
        a, b = old(i) - old(i - 1), old(i + 1) - old(i)
        return 0 if a * b <= 0 else a if abs(a) < abs(b) else b
    return [(1 - r) * v[i] + r * old(i - 1) - r * (1 - r) / 2 * (slope(i) - slope(i - 1)) for i in range(n)]


rows = {}
for name, step in (("line", lambda v: apply(v, floats(LEFT), left=1)), ("parabola", lambda v: apply(v, floats(PARABOLA), left=1)), ("looks first", lambda v: looks_first(v, 0.5))):
    v = [1.0] * 71 + [0.0] * 70
    for k in range(40):
        v = step(v)
        if k == 7:
            eight = [round(x, 2) for x in v[70:78]]
    rows[name] = {"places 0 to 7 after 8 steps": eight, "highest after 40": sig(max(v)), "between 0.1 and 0.9 after 40": sum(0.1 < x < 0.9 for x in v)}
out["front"] = rows

# 7. A current: calculated heights with m equal pieces, epsilon = 1/100, as fractions
def current(eps, m):
    h = Fraction(1, m)
    q = (2 * eps + h) / (2 * eps - h)
    return [j * h - (q ** j - 1) / (q ** m - 1) for j in range(m + 1)]


eps = Fraction(1, 100)
out["current, ten pieces, places 0.6 to 1"] = [round(float(x), 2) for x in current(eps, 10)[6:]]
out["current, two pieces, the middle"] = str(current(eps, 2)[1])

# 8. The lantern
out["lantern"] = [{"n": n, **{f"m = n^{k}": sig(2 * n * math.sin(pi / n) * math.sqrt(1 + n ** (2 * k) * (1 - math.cos(pi / n)) ** 2)) for k in (1, 2, 3)}} for n in (10, 20, 40)]
out["lantern, limit for m = n^2"] = sig(2 * pi * math.sqrt(1 + pi ** 4 / 4))

# 9. A membrane over the unit square, m x m squares with diagonals, even load
odd = range(1, 400, 2)
volume = sum(64 / (pi ** 6 * a * a * b * b * (a * a + b * b)) for a in odd for b in odd)
out["membrane, true volume"] = sig(volume, 5)
rows = []
for m in (2, 4, 8, 16, 32):
    u = [[0.0] * (m + 1) for _ in range(m + 1)]
    omega = 2 / (1 + math.sin(pi / m))
    for _ in range(12 * m + 60):
        for i in range(1, m):
            for j in range(1, m):
                mean = (u[i - 1][j] + u[i + 1][j] + u[i][j - 1] + u[i][j + 1] + 1 / m ** 2) / 4
                u[i][j] += omega * (mean - u[i][j])
    found = sum(map(sum, u)) / m ** 2
    rows.append({"m": m, "volume": sig(found), "error of the volume": sig(volume - found, 3), "error of the slopes": sig(math.sqrt(volume - found)), "middle": sig(u[m // 2][m // 2])})
out["membrane"] = rows

text = json.dumps(out, indent=1, ensure_ascii=False)
print(text)
if "--write" in sys.argv:
    pathlib.Path(__file__).with_suffix(".json").write_text(text + "\n")
