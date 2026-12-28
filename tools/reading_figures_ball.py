"""Draw the figures of the reading on the pure patterns of a ball. Every border is computed from the pattern.

    python3 tools/reading_figures_ball.py
"""
from math import cos, radians, sin, sqrt

import drill_figures as df

n1 = df.n1
df.HERE = df.HERE.parents[2] / "library/developments/dev.ana.sphere.one-factor.half-a-globe/figures"


def ring(f, x, y, r, k="l"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def rim(x, y, r, deg):
    """The point of the rim at so many degrees from the top, to the right."""
    return x + r * sin(radians(deg)), y - r * cos(radians(deg))


def cap(f, x, y, r, a, b, k):
    """The part of the disc that a chord cuts off, from the angle a to the angle b."""
    (p, q), (u, v) = rim(x, y, r, a), rim(x, y, r, b)
    f.path(f"M{n1(p)} {n1(q)}A{n1(r)} {n1(r)} 0 0 1 {n1(u)} {n1(v)}Z", k)


def strip(f, x, y, r, low, high, k):
    """The part of the ball between two heights, seen from the side."""
    a, b = sqrt(1 - low * low), sqrt(1 - high * high)
    arc = f"A{n1(r)} {n1(r)} 0 0"
    f.path(f"M{n1(x - r * b)} {n1(y - r * high)}H{n1(x + r * b)}{arc} 1 {n1(x + r * a)} {n1(y - r * low)}H{n1(x - r * a)}{arc} 1 {n1(x - r * b)} {n1(y - r * high)}Z", k)


with df.Fig("spots", 196) as f:
    x, y, r = 128, 98, 78
    for at in (35, 215):
        cap(f, x, y, r, at - 24, at + 24, "a")
    ring(f, x, y, r)
    # The cut goes through the centre and through both spots.
    (p, q), (u, v) = rim(x, y, r + 14, 44), rim(x, y, r + 14, 224)
    f.line(p, q, u, v, "x")

with df.Fig("upside", 176) as f:
    # The same turn, once with the axis upright and once upside down; the two pictures are related by a half-turn of the plane.
    for x, way in ((66, 1), (190, -1)):
        y, r, a, b = 88, 46, 26, 8
        ring(f, x, y, r)
        f.line(x, y - r - 24, x, y + r + 24, "h")
        f.dot(x, y - way * (r + 24), "a", 4.6)
        # The front half of a circle around the axis, with the arrow of the turn.
        f.path(f"M{n1(x - r)} {y}A{r} {r / 4} 0 0 0 {n1(x + r)} {y}", "h", ' fill="none"')
        f.arrow(x - way * a, y + b, x + way * a, y + b, 12 * way * 0.8, "x", (0, 0))
    f.arrow(100, 26, 156, 26, -12, "l", (4, 4))

with df.Fig("triangle", 176) as f:
    up = lambda s, n: "" if n == 0 else s + ("" if n == 1 else "²³"[n - 2])
    for i in range(4):
        for j in range(i + 1):
            word = up("x", 3 - i) + up("y", i - j) + up("z", j)
            f.text(128 + 62 * (j - i / 2), 24 + 46 * i, f"_{word}_")

with df.Fig("average", 150) as f:
    # On the ball z² = 1 - x² - y², so (3z² - 1)/2 + 0.9(x² - y²) is positive where 0.6x² + 2.4y² < 1, and its average where 1.5(x² + y²) < 1.
    R = 54
    for i, x in enumerate((62, 194)):
        y = 75
        if i:
            ring(f, x, y, R * sqrt(1 / 1.5), "b")
        else:
            a, b = sqrt(1 / 0.6), sqrt(1 / 2.4)
            # The ellipse meets the rim where 0.6 + 1.8 y² = 1.
            h = sqrt(0.4 / 1.8)
            w = sqrt(1 - h * h)
            P = lambda s, t: f"{n1(x + R * s)} {n1(y + R * t)}"
            f.path(f"M{P(-w, -h)}A{n1(R * a)} {n1(R * b)} 0 0 1 {P(w, -h)}A{R} {R} 0 0 1 {P(w, h)}A{n1(R * a)} {n1(R * b)} 0 0 1 {P(-w, h)}A{R} {R} 0 0 1 {P(-w, -h)}Z", "b")
        ring(f, x, y, R)
        f.dot(x, y, "a", 3)
    f.arrow(116, 75, 140, 75, 0, "l", (4, 4))

# The positive zeros of the polynomials of Legendre; those of P_4 are the zeros of 35t⁴ - 30t² + 3.
ROOTS = {1: [], 2: [1 / sqrt(3)], 3: [sqrt(3 / 5)], 4: [sqrt((30 - sqrt(480)) / 70), sqrt((30 + sqrt(480)) / 70)]}

with df.Fig("round", 268) as f:
    for l, (x, y) in zip((1, 2, 3, 4), ((66, 60), (190, 60), (66, 190), (190, 190))):
        r = 50
        borders = sorted([-t for t in ROOTS[l]] + [0] * (l % 2) + ROOTS[l])
        edges = [-1, *borders, 1]
        for i in range(l, -1, -2):
            strip(f, x, y, r, edges[i], edges[i + 1], "b")
        ring(f, x, y, r)
        f.text(x, y + r + 20, f"_l_ = {l}")

with df.Fig("slices", 196) as f:
    x, y, r = 128, 98, 84
    for low in (0.7, 0.25, -0.55):
        strip(f, x, y, r, low, low + 0.25, "b")
    ring(f, x, y, r)
