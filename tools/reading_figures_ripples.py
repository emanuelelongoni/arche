"""Draw the figures of the readings on ripples. Every position that states something is computed.

    python3 tools/reading_figures_ripples.py
"""
import math

import drill_figures as df
from reading_figures_topology import reading, ring

Fig, n1 = df.Fig, df.n1


def through(f, pts, k="l", close=False):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + ("Z" if close else ""), k)


def width(r):
    """The width of the swing: the mean of cos(a cos 2 pi s) is 1/r."""
    mean = lambda a: sum(math.cos(a * math.cos(2 * math.pi * i / 64)) for i in range(64)) / 64
    lo, hi = 0, math.pi
    for _ in range(50):
        a = (lo + hi) / 2
        lo, hi = (a, hi) if mean(a) > 1 / r else (lo, a)
    return lo


reading("dev.geo.ripples.flat-ring.paper-ring")

# A tyre from above, with the outer and the inner circle.
with Fig("tyre", 190) as f:
    x, y, R, a = 128, 92, 58, 26
    f.raw(f'<path class="wash" fill-rule="evenodd" d="M{x - R - a} {y}a{R + a} {R + a} 0 1 0 {2 * (R + a)} 0a{R + a} {R + a} 0 1 0 {-2 * (R + a)} 0Z'
          f'M{x - R + a} {y}a{R - a} {R - a} 0 1 0 {2 * (R - a)} 0a{R - a} {R - a} 0 1 0 {-2 * (R - a)} 0Z"/>')
    for r in (R + a, R - a):
        f.raw(f'<circle class="l" cx="{x}" cy="{y}" r="{r}"/>')
    ring(f, x, y, R)
    f.line(x, y, x + R, y, "h")
    f.line(x + R, y, x + R, y - a, "h")
    f.dot(x, y, "a", 2.4); f.dot(x + R, y, "a", 2.4)
    f.text(x + 16, y - 5, "_R_"); f.text(x + R + 9, y - 9, "_a_")

# A closed line inside the circle around the origin through its farthest point.
with Fig("ball", 190) as f:
    x, y = 128, 95
    rad = lambda t: 62 + 9 * math.cos(3 * t + .5) + 13 * math.cos(2 * t - .9)
    pts = [(rad(t) * math.cos(t), rad(t) * math.sin(t)) for t in (2 * math.pi * i / 720 for i in range(720))]
    far = max(pts, key=lambda p: math.hypot(*p))
    f.path("M" + "L".join(f"{n1(x + p)} {n1(y - q)}" for p, q in pts[::4]) + "Z", "wash")
    through(f, [(x + p, y - q) for p, q in pts[::4]], "l", True)
    ring(f, x, y, math.hypot(*far))
    f.line(x, y, x + far[0], y - far[1], "h")
    f.dot(x, y, "a", 2.6); f.dot(x + far[0], y - far[1])

# The old velocity, and the outermost positions of one that is twice as long.
with Fig("swing", 122) as f:
    x, y, l, al = 128, 108, 46, width(2)
    arc = [(x + 2 * l * math.sin(al * t / 30), y - 2 * l * math.cos(al * t / 30)) for t in range(-30, 31)]
    f.path(f"M{x} {y}L" + "L".join(f"{n1(p)} {n1(q)}" for p, q in arc) + "Z", "wash")
    through(f, arc, "h")
    for s in (-1, 1):
        f.arrow(x, y, x + s * 2 * l * math.sin(al), y - 2 * l * math.cos(al), cut=(0, 0))
    f.arrow(x, y, x, y - l, cut=(0, 0))
    f.text(x + 9, y - l + 4, "old", "start"); f.text(x + 2 * l * math.sin(al) - 8, y - 14, "new", "end")


def crests(f, x, y, side, p, k):
    """The lines p.x = a whole number divided by k in the square, u to the right and v upwards."""
    f.box(x, y, side, side, "wash", 0)
    lo, hi = min(0, p[0], p[1], p[0] + p[1]), max(0, p[0], p[1], p[0] + p[1])
    for m in range(math.floor(lo * k), math.ceil(hi * k) + 1):
        c = (m + .5) / k
        ends = set()
        for t in (0, 1):
            if p[1] and -1e-9 <= (c - p[0] * t) / p[1] <= 1 + 1e-9:
                ends.add((t, round((c - p[0] * t) / p[1], 6)))
            if p[0] and -1e-9 <= (c - p[1] * t) / p[0] <= 1 + 1e-9:
                ends.add((round((c - p[1] * t) / p[0], 6), t))
        if len(ends) > 1:
            (a, b), (c1, d) = min(ends), max(ends)
            f.line(x + side * a, y + side * (1 - b), x + side * c1, y + side * (1 - d), "l")
    f.box(x, y, side, side, "h", 0)


with Fig("fit", 176) as f:
    crests(f, 48, 8, 160, (1, 2), 4)
    # One crest that leaves on the right at a height at which it comes in on the left.
    for v in (3.5 / 8,):
        assert abs((1 + 2 * (v - .5 + .5)) % .25 - (2 * v) % .25) < 1e-9
        f.dot(48, 8 + 160 * (1 - v)); f.dot(208, 8 + 160 * (1 - v))

with Fig("three", 84) as f:
    for i, p in enumerate(((1, 0), (1, 2), (1, -2))):
        crests(f, 8 + 86 * i, 8, 68, p, 4)

# What is missing after each round, and its root.
with Fig("root", 150) as f:
    q, h, base = .5, 104, 122
    f.line(10, base, 246, base, "h")
    for k in range(7):
        x = 16 + 33 * k
        f.box(x, base - h * q ** k, 11, h * q ** k, "a", 0)
        f.box(x + 13, base - h * q ** (k / 2), 11, h * q ** (k / 2), "b", 0)
        f.text(x + 12, base + 17, str(k))
