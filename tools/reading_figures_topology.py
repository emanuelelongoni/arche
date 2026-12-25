"""Draw the figures of the readings on topology. Every position that states something is computed.

    python3 tools/reading_figures_topology.py
"""
import math
from fractions import Fraction as Q

import drill_figures as df

READINGS = df.HERE.parents[1] / "developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def disc(f, x, y, r, k="wash"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def ring(f, x, y, r):
    f.raw(f'<circle class="h" fill="none" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def dashed(f, x, y, u, v, k="l"):
    f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", k, ' stroke-dasharray="3 4"')


# ---------------------------------------------------------------- What do countable lists buy?
reading("dev.top.base.construct.countable-lists")

# The positive fractions p/q in a table, and a path through its diagonals.
with Fig("snake", 172) as f:
    n = 5
    P = lambda p, q: (30 + (p - 1) * 48, 22 + (q - 1) * 32)
    way = [(p, s - p) for s in range(2, n + 2) for p in (range(1, s) if s % 2 else range(s - 1, 0, -1))]
    for c, d in zip(way, way[1:]):
        (x, y), (u, v) = P(*c), P(*d)
        t = 10 / abs(v - y) if u == x else 15 / abs(u - x)
        f.line(x + t * (u - x), y + t * (v - y), u - t * (u - x), v - t * (v - y), "h")
    for c in way:
        f.text(P(*c)[0], P(*c)[1] + 5, "%d/%d" % c)

# The space with two points, one of them open.
with Fig("two", 84) as f:
    f.box(28, 10, 200, 64, "wash", 30)
    f.box(140, 20, 72, 44, "l", 22)
    f.dot(76, 42); f.dot(160, 42)
    f.text(94, 47, "0"); f.text(180, 47, "1")

# An interval with fractional ends around x inside U.
with Fig("fence", 92) as f:
    u, v = 1.02, 2.05
    x = math.sqrt(2) + .12
    a, b = Q(5, 4), Q(7, 4)
    X = lambda t: 128 + (t - 1.535) * 200
    r = min(x - u, v - x)
    assert x - r < a < x < b < x + r
    f.line(8, 50, 248, 50, "h")
    f.box(X(u), 38, X(v) - X(u), 24, "wash", 12)
    f.line(X(a), 50, X(b), 50)
    f.dot(X(a), 50); f.dot(X(b), 50); f.dot(X(x), 50, "c", 4)
    f.text(X(a), 82, "_a_"); f.text(X(b), 82, "_b_"); f.text(X(x), 82, "_x_"); f.text(X(v) - 12, 28, "_U_")

# Move the centre from x to a, with half of the radius.
with Fig("halving", 172) as f:
    x, y, e = 122, 88, 78
    a = (x + 24, y - 18)
    assert math.hypot(24, 18) < e / 2
    disc(f, x, y, e); ring(f, x, y, e)
    ring(f, *a, e / 2)
    f.line(x, y, *a)
    f.dot(x, y, "c", 4.4); f.dot(*a)
    f.text(x - 12, y + 14, "_x_"); f.text(a[0] + 13, a[1] - 3, "_a_"); f.text(x - 38, y - 30, "_B_(_x_, _ε_)")
    f.text(a[0] - 8, a[1] + e / 2 + 18, "_B_(_a_, 1/_n_)")

# Zero in every open set.
with Fig("star", 156) as f:
    c = (128, 80)
    k = 9
    for i in range(k):
        t = 2 * math.pi * i / k - math.pi / 2
        p = (c[0] + 98 * math.cos(t), c[1] + 58 * math.sin(t))
        d = math.hypot(p[0] - c[0], p[1] - c[1])
        ang = math.degrees(math.atan2(p[1] - c[1], p[0] - c[0]))
        f.raw(f'<rect class="wash" x="-13" y="-10" width="{n1(d + 26)}" height="20" rx="10" transform="translate({n1(c[0])} {n1(c[1])}) rotate({n1(ang)})"/>')
        f.dot(*p, "b")
    f.dot(*c, "a", 6)
    f.text(c[0] - 4, c[1] + 28, "0")

# Who implies whom.
with Fig("bill", 196) as f:
    f.text(128, 22, "countable base")
    f.text(56, 104, "countable"); f.text(56, 122, "dense set")
    f.text(200, 104, "countable"); f.text(200, 122, "local bases")
    f.text(200, 188, "a distance")
    f.arrow(140, 24, 196, 90, 0, cut=(8, 2)); f.arrow(122, 24, 72, 90, 0, cut=(8, 2))
    f.arrow(200, 174, 200, 128, 0, cut=(2, 2))
    x, y, u, v = 38, 88, 92, 30
    dashed(f, x, y, u, v)
    f.arrow(x + (u - x) * .9, y + (v - y) * .9, u, v, 0, cut=(0, 0))
