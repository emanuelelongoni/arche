"""Draw the figures of the readings on numbers. Positions and marks are computed from the numbers themselves.

    python3 tools/reading_figures_numbers.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def into(reading):
    df.HERE = READINGS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def payable(n, a, b):
    return n >= 0 and any((n - a * x) % b == 0 for x in range(n // a + 1))


# ------------------------------------------------- which numbers can be reached from two?
into("dev.nt.division.linear-equation.reached-from-two")

with Fig("first", 84) as f:
    for n in range(16):
        x, y = 23 + 30 * (n % 8), 16 + 40 * (n // 8)
        f.dot(x, y, "a" if payable(n, 3, 5) else "c", 6)
        f.text(x, y + 21, str(n), size=11.5)

with Fig("squares", 136) as f:
    a, b, s = 1071, 462, 246 / 1071
    X, Y, w, h, flip = 5, 12, a, b, False
    f.raw(f'<rect class="l" fill="none" x="{X}" y="{Y}" width="{n1(a * s)}" height="{n1(b * s)}"/>')
    x, y, k = float(X), float(Y), 0
    while w and h:                      # cut squares off the longer side
        side, k = min(w, h), k + 1
        f.raw(f'<rect class="{"wash" if k in (1, 2, 6) else "h"}" x="{n1(x)}" y="{n1(y)}" width="{n1(side * s)}" height="{n1(side * s)}"/>')
        f.raw(f'<rect class="l" fill="none" x="{n1(x)}" y="{n1(y)}" width="{n1(side * s)}" height="{n1(side * s)}"/>')
        if side > 100:
            f.text(x + side * s / 2, y + side * s / 2 + 5, str(side), size=None if side > 200 else 12)
        if w >= h:
            x, w = x + side * s, w - side
        else:
            y, h = y + side * s, h - side
    assert k == 2 + 3 + 7
    f.text(5 + 1071 * s / 2, 133, "1071", size=11.5)

with Fig("waist", 246) as f:
    at = {1: (128, 226), 3: (84, 190), 7: (172, 190), 21: (128, 146), 42: (128, 100), 63: (52, 100), 147: (204, 100), 462: (170, 34), 1071: (66, 34)}
    up = [(1, 3), (1, 7), (3, 21), (7, 21), (21, 42), (21, 63), (21, 147), (42, 462), (63, 1071)]
    for m, n in up:
        assert n % m == 0
        f.line(*at[m], *at[n], "l")
    assert 1071 % 42 and 1071 % 147 and 462 % 63 and 462 % 147
    for n, (x, y) in at.items():
        f.dot(x, y, "a" if n == 21 else "b" if n > 21 else "c", 6 if n == 21 else 4.6)
        f.text(x + (12 if x >= 128 else -12), y + 5, str(n), "start" if x >= 128 else "end")

with Fig("lines", 200) as f:
    P = lambda x, y: (116 + 18 * x, 104 - 18 * y)
    x0, y0 = P(0, 0)
    f.box(x0, 8, 256 - 6 - x0, y0 - 8, "wash", r=4)
    for c in (0, 8):
        g = lambda x: (c - 3 * x) / 5
        lo, hi = -5.9, 7.2
        f.line(*P(lo, g(lo)), *P(hi, g(hi)), "h")
    for x in range(-6, 8):
        for y in range(-5, 6):
            c = 3 * x + 5 * y
            f.dot(*P(x, y), "a" if c == 8 else "b" if c == 0 else "c", 4.6 if c in (0, 8) else 1.4)
    f.arrow(*P(1, 1), *P(6, -2), bend=-16, cut=(7, 7))
    f.text(x0 + 6, y0 - 5, "0", "start", 11.5)
    f.text(P(1, 1)[0] + 7, P(1, 1)[1] - 8, "(1, 1)", "start", 11.5)
    f.text(P(6, -2)[0] + 5, P(6, -2)[1] - 9, "(6, −2)", "middle", 11.5)

with Fig("table", 200) as f:
    W, H, X0, Y0 = 40, 28, 48, 14
    seen = set()
    for r, y in enumerate((2, 1, 0, -1, -2, -3)):
        f.text(24, Y0 + r * H + 19, f"{y}".replace("-", "−"), size=11.5)
        for x in range(5):
            n = 3 * x + 5 * y
            assert (n >= 0 and y >= 0) == payable(n, 3, 5) and n not in seen
            seen.add(n)
            if y >= 0:
                f.box(X0 + x * W + 2, Y0 + r * H + 2, W - 4, H - 4, "wash", r=5)
            f.text(X0 + (x + .5) * W, Y0 + r * H + 19, f"{n}".replace("-", "−"))
    f.line(X0 - 34, Y0 + 3 * H, X0 + 5 * W + 4, Y0 + 3 * H, "l")
    for x in range(5):
        f.text(X0 + (x + .5) * W, 10, str(x), size=11.5)
    f.text(X0 - 6, 10, "_x_", size=11.5); f.text(10, Y0 + 19, "_y_", size=11.5)
