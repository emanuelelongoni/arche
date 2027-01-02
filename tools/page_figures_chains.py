"""Draw the figures of the full pages on random walks between places, into library/drills/figures.

    python3 tools/page_figures_chains.py
"""
import math

import drill_figures
from drill_figures import Fig

HERE = drill_figures.HERE
from reading_figures_triangle import DASH, MOSS, WARM  # noqa: E402

drill_figures.HERE = HERE  # the import points it at the folder of a reading

# The walk 1 -> 2 -> 3 -> 1 with 3 -> 2: where the three pairs can go.
with Fig("pairs-of-three", 150) as f:
    to = {1: [2], 2: [3], 3: [1, 2]}
    go = lambda p: {tuple(sorted((a, b))) if a != b else "met" for a in to[p[0]] for b in to[p[1]]}
    assert go((1, 2)) == {(2, 3)} and go((2, 3)) == {(1, 3), (2, 3)} and go((1, 3)) == {(1, 2), "met"}
    at = {(1, 2): (40, 34), (2, 3): (128, 34), (1, 3): (128, 118), "met": (220, 118)}
    for p, (x, y) in at.items():
        f.dot(x, y, "wash", 19)
        if p == "met":
            f.path(f"M{x - 19} {y}a19 19 0 1 0 38 0a19 19 0 1 0 -38 0", "l", MOSS)
        f.text(x, y + 5, "=" if p == "met" else f"{p[0]}{p[1]}", size=15)
    f.arrow(40, 34, 128, 34, cut=(22, 22))
    f.arrow(128, 34, 128, 118, cut=(22, 22))
    f.arrow(128, 118, 40, 34, cut=(22, 22))
    f.arrow(128, 118, 220, 118, cut=(22, 22))
    f.path("M144 22C170 4 176 52 148 46", "l")
    f.path("M155 41L147 46L156 51", "l")

# Two streets: average times from the left square, shares below.
with Fig("a-goal-by-chance", 134) as f:
    assert 2 * 0 / 4 + 1 / 2 * 1 + 1 / 4 * 4 == 3 / 2
    xs = (34, 130, 226)
    f.line(34, 82, 226, 82, "l")
    for x, n, s in zip(xs, "acb", ("¼", "½", "¼")):
        f.dot(x, 82, "wash", 14)
        if n == "a":
            f.path(f"M{x - 14} 82a14 14 0 1 0 28 0a14 14 0 1 0 -28 0", "l", MOSS)
        f.text(x, 87, f"_{n}_", size=15)
        f.text(x, 124, s, size=16)
    f.path("M40 64Q80 40 122 64", "l", WARM)
    f.text(82, 45, "1", size=14)
    f.path("M34 62Q130 -26 226 62", "l", WARM)
    f.text(130, 13, "4", size=14)

# A hundred switches: the walk of the number of switches that are on, exactly, and two bounds.
with Fig("three-bounds", 176) as f:
    n = 100
    p = [1.0] + [0.0] * n
    pi = [math.comb(n, k) / 2**n for k in range(n + 1)]
    X = lambda t: 22 + 55 * math.log10(t)
    Y = lambda d: 146 - 122 * d
    true, every, one = [], [], []
    for t in range(1, 8001):
        if t <= 1000:
            p = [p[k] / 2 + (p[k + 1] * (k + 1) / n / 2 if k < n else 0) + (p[k - 1] * (n - k + 1) / n / 2 if k else 0) for k in range(n + 1)]
            d = sum(abs(a - b) for a, b in zip(p, pi)) / 2
        else:
            d = 0
        b = 0.5 * math.sqrt(sum(math.comb(n, k) * (1 - k / n) ** (2 * t) for k in range(1, n)))if t < 1500 else 0
        c = 0.5 * math.exp(t * math.log(0.99) + 0.5 * math.log(2**n - 1))
        assert t > 1000 or d <= b + 1e-12 and b <= c * (1 + 1e-9)
        for row, v in ((true, d), (every, b), (one, c)):
            if v <= 1.06 and (t < 60 or t % 10 == 0 or t % 3 == 0 and t < 700):
                row.append(f"{X(t):.1f} {Y(v):.1f}")
    f.line(16, 146, 250, 146, "h")
    f.line(16, 24, 22, 24, "h")
    f.text(8, 29, "1", size=13)
    for k in range(5):
        f.line(22 + 55 * k, 143, 22 + 55 * k, 149, "h")
        f.text(22 + 55 * k, 168, ["1", "10", "100", "1000", "10⁴"][k], size=13)
    f.path("M" + "L".join(one), "l", DASH)
    f.path("M" + "L".join(every), "l", WARM)
    f.path("M" + "L".join(true), "l", MOSS)
