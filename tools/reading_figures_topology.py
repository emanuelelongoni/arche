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


# ---------------------------------------------------------------- When are there enough opens to tell points apart?
reading("dev.top.separation.compact.enough-opens")


def lens(f, x, y, rx, ry, k="wash"):
    f.raw(f'<ellipse class="{k}" cx="{n1(x)}" cy="{n1(y)}" rx="{n1(rx)}" ry="{n1(ry)}"/>')


# The rails to two platforms, and the train at 1, 1/2, 1/3, ...
with Fig("platforms", 116) as f:
    X = lambda t: 92 + 148 * t
    f.path(f"M8 58L52 58Q{X(0) - 22} 58 {X(0)} 26", "h"); f.path(f"M8 58L52 58Q{X(0) - 22} 58 {X(0)} 90", "h")
    f.path(f"M{X(0)} 26Q{X(0) + 14} 58 {X(0) + 36} 58L248 58", "h"); f.path(f"M{X(0)} 90Q{X(0) + 14} 58 {X(0) + 36} 58", "h")
    for n in (1, 2, 3, 4):
        f.dot(X(1 / n), 58, "b", 4)
        if n < 4:
            f.text(X(1 / n), 80, "1" if n == 1 else f"1/{n}", size=12)
    f.dot(X(0), 26); f.dot(X(0), 90)
    f.text(X(0) - 14, 22, "_A_"); f.text(X(0) - 14, 102, "_B_")

# T0, T1, Hausdorff.
with Fig("ladder", 196) as f:
    for i, (name, y) in enumerate((("T0", 32), ("T1", 96), ("T2", 164))):
        p, q = (96, y), (184, y)
        if i == 0:
            lens(f, *p, 34, 24)
        if i == 1:
            lens(f, 124, y, 48, 24, "wash"); lens(f, 156, y, 48, 24, "l")
        if i == 2:
            lens(f, *p, 32, 24); lens(f, *q, 32, 24, "l")
        f.dot(*p); f.dot(*q)
        f.raw(f'<text x="14" y="{y + 5}" text-anchor="start"><tspan class="i">T</tspan><tspan dy="4" font-size="10">{i}</tspan></text>')

# f(x) and g(x) differ, and so do the values near x.
with Fig("apart", 150) as f:
    f.line(14, 132, 242, 132, "h")
    f.box(88, 122, 80, 20, "wash", 10)
    F = lambda x: 92 + 28 * math.sin((x - 128) / 90)
    G = lambda x: 36 - 28 * math.sin((x - 128) / 90)
    m = [abs(F(x) - F(128)) for x in range(88, 169)] + [abs(G(x) - G(128)) for x in range(88, 169)]
    assert max(m) < 13
    f.box(14, F(128) - 15, 228, 30, "wash", 8); f.box(14, G(128) - 15, 228, 30, "wash", 8)
    for h in (F, G):
        f.path("M" + "L".join(f"{x} {n1(h(x))}" for x in range(28, 229, 4)), "l")
    f.dot(128, F(128)); f.dot(128, G(128)); f.dot(128, 132)
    f.text(142, 119, "_x_"); f.text(24, F(128) + 5, "_V_"); f.text(24, G(128) + 5, "_U_")

# 0 and the positive numbers: what is left around 0.
with Fig("shrink", 168) as f:
    X = lambda t: 72 + 170 * t
    for i, y in enumerate((2 / 3, 1 / 3, 1 / 6, 1 / 12)):
        h = 20 + 38 * i
        f.line(4, h, 252, h, "h")
        f.box(X(-y / 2), h - 8, X(y / 2) - X(-y / 2), 16, "wash", 8)
        f.box(X(y / 2), h - 8, X(3 * y / 2) - X(y / 2), 16, "l", 8)
        f.dot(X(0), h, "a", 3.6); f.dot(X(y), h, "a", 3.6)
        f.text(X(0), h + 22, "0"); f.text(X(y), h + 22, "_y_")

# A point x and a compact K, three pairs.
with Fig("finitely", 176) as f:
    x = (62, 92)
    ys = [(192, 40), (192, 91), (192, 142)]
    f.box(170, 22, 44, 138, "wash", 22)
    assert all(min(math.hypot(u - a, v - b) for a, b in ys) < 34 for u in range(170, 215) for v in range(22, 161))
    for y in ys:
        d = math.hypot(y[0] - x[0], y[1] - x[1])
        r = 34
        assert d > r + 50
        ring(f, *y, r)
    # Around x the partner of a circle on the right may be large: it has to avoid only that one circle.
    for y, c in zip(ys, ((84, 118), (56, 92), (84, 66))):
        r = math.hypot(c[0] - y[0], c[1] - y[1]) - 34 - 3
        r = min(r, 48)
        assert math.hypot(c[0] - x[0], c[1] - x[1]) < r - 8
        ring(f, *c, r)
    for y in ys:
        f.dot(*y, "b", 4)
    f.dot(*x); f.text(x[0] - 11, x[1] + 5, "_x_"); f.text(240, 96, "_K_")

# K and L.
with Fig("teams", 150) as f:
    f.box(22, 16, 64, 118, "wash", 30); f.box(170, 16, 64, 118, "wash", 30)
    f.box(8, 5, 92, 140, "l", 40); f.box(156, 5, 92, 140, "l", 40)
    f.text(54, 80, "_L_"); f.text(202, 80, "_K_")


# ---------------------------------------------------------------- What replaces sequences when sequences are not enough?
reading("dev.top.net.recover.stages")


def on_circle(c, r, turns):
    return [(c[0] + r * math.cos(2 * math.pi * t), c[1] - r * math.sin(2 * math.pi * t)) for t in sorted(turns)]


def polygon(f, pts, k="l"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


with Fig("polygons", 196) as f:
    r, yours, mine = 40, [.05, .3, .72], [.12, .42, .58, .9]
    for c, s in (((60, 48), yours), ((196, 48), mine), ((128, 148), yours + mine)):
        ring(f, *c, r)
        polygon(f, on_circle(c, r, s))
    for c, s, k in (((60, 48), yours, "a"), ((196, 48), mine, "b"), ((128, 148), yours, "a"), ((128, 148), mine, "b")):
        for p in on_circle(c, r, s):
            f.dot(*p, k, 4)
    f.arrow(84, 88, 104, 114, 0, "h", cut=(0, 0)); f.arrow(172, 88, 152, 114, 0, "h", cut=(0, 0))

with Fig("half", 124) as f:
    c, r, s = (128, 62), 54, [i / 18 for i in range(10)]
    ring(f, *c, r); polygon(f, on_circle(c, r, s))
    for p in on_circle(c, r, s):
        f.dot(*p, "a", 3.4)

# Left: two sequences side by side. Right: the finite subsets of a set with three elements, not empty.
with Fig("fork", 176) as f:
    for x, k in ((28, "a"), (72, "b")):
        for i in range(4):
            y = 150 - 38 * i
            f.dot(x, y, k)
            if i < 3:
                f.arrow(x, y, x, y - 38, 0, "h")
        f.text(x, 174, "0" if k == "a" else "1")
    P = {frozenset(s): p for s, p in (("1", (134, 140)), ("2", (182, 140)), ("3", (230, 140)), ("12", (146, 82)), ("13", (182, 82)), ("23", (218, 82)), ("123", (182, 24)))}
    for s, p in P.items():
        for t, q in P.items():
            if s < t and len(t) == len(s) + 1:
                f.arrow(*p, *q, 0, "h")
    for p in P.values():
        f.dot(*p)

with Fig("nested", 124) as f:
    a, b, c = 92, 54, 24
    h = b * math.sqrt(1 - (c / a) ** 2)
    lens(f, 128 - c, 62, a, b, "l"); lens(f, 128 + c, 62, a, b, "l")
    f.path(f"M128 {n1(62 - h)}A{a} {b} 0 0 1 128 {n1(62 + h)}A{a} {b} 0 0 1 128 {n1(62 - h)}Z", "wash")
    f.dot(128, 62); f.text(142, 67, "_p_"); f.text(30, 66, "_U_"); f.text(226, 66, "_V_")

with Fig("stages", 118) as f:
    for y, s in ((86, (1, 2, 3)), (30, (1, 2))):
        f.box(70, y - 20, 170 if len(s) == 3 else 116, 40, "wash", 18)
        for a in s:
            f.dot(98 + 56 * (a - 1), y); f.text(112 + 56 * (a - 1), y + 5, str(a))
    f.text(12, 91, "1, 2, 3", "start"); f.text(12, 35, "1, 2", "start")
    f.arrow(28, 76, 28, 42, 0, "l", cut=(0, 0))


# ---------------------------------------------------------------- What do maps to two points say?
reading("dev.top.sierpinski.restore.two-point-maps")

with Fig("measure", 190) as f:
    X = lambda t: 92 + 150 * t
    for h, x, first in ((22, .55, "_x_"), (120, 0, "")):
        for i, r in enumerate((.8, .4, .2)):
            y = h + 24 * i
            f.line(8, y, 248, y, "h")
            s = (.3, -.35, .2)[i] * r
            a, b = max(8, X(x - r + s)), min(248, X(x + r + s))
            assert a < X(x) < b
            f.line(a, y, b, y)
            for q in (a, b):
                f.line(q, y - 5, q, y + 5)
            f.line(X(0), y - 8, X(0), y + 8, "x")
            f.dot(X(x), y, "a", 3.4)
        f.text(X(0), h + 70, "0")
        if first:
            f.text(X(x), h + 70, first)

with Fig("rows", 128) as f:
    for j, s in enumerate("abc"):
        f.text(84 + 44 * j, 14, f"_{s}_")
    for i, row in enumerate(("000", "010", "110", "011", "111")):
        for j, v in enumerate(row):
            f.dot(84 + 44 * j, 32 + 21 * i, "a" if v == "1" else "c", 5)

with Fig("plane", 200) as f:
    f.path("M24 180L244 180L244 14L228 14Z", "wash")
    f.path("M24 180L228 14", "h", ' stroke-dasharray="3 4"')
    f.line(14, 180, 248, 180, "h"); f.line(24, 190, 24, 8, "h")
    X = lambda z: 24 + 204 * z
    Y = lambda x: 180 - 166 * x
    f.line(X(.42), 180, X(.42), Y(.42) + 4); f.dot(X(.42), Y(.42), "c", 3.6)
    f.line(X(.68) + 4, Y(.68), 244, Y(.68)); f.dot(X(.68), Y(.68), "c", 3.6)
    f.text(X(.42), 197, "_z_"); f.text(12, Y(.68) + 5, "_x_"); f.text(X(.42) + 18, Y(.2), "_A_"); f.text(X(.42) + 27, Y(.2) + 5, "_z_", size=10)
