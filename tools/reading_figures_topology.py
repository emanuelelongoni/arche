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
            s = (0, .2, -.3)[i] * r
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


# ---------------------------------------------------------------- Which sets lie all around a point?
reading("dev.top.nearness.axioms.all-around")


def pixels(f, y, marks, first, last, step, x0, side=20):
    """A strip of pixels; the marked ones are filled."""
    for i, n in enumerate(range(first, last + 1)):
        x = x0 + step * i
        if n in marks:
            f.box(x - side / 2, y - side / 2, side, side, "wash", 3)
        f.box(x - side / 2, y - side / 2, side, side, "h", 3)


# A set of pixels, and the pixels around which it lies.
with Fig("strip", 84) as f:
    N = set(range(2, 7))
    pixels(f, 26, N, 0, 8, 28, 16)
    for i in range(9):
        inside = {i - 1, i, i + 1} <= N
        f.text(16 + 28 * i, 62, str(i))
        if inside:
            f.dot(16 + 28 * i, 26)

# N, an open set U in it around x, and a point y on the rim of N.
with Fig("blob", 168) as f:
    N = lambda t: (122 + 94 * math.cos(t) + 9 * math.cos(3 * t), 84 + 62 * math.sin(t) + 8 * math.sin(2 * t))
    pts = [N(2 * math.pi * i / 90) for i in range(90)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", "l")
    disc(f, 102, 88, 34); ring(f, 102, 88, 34)
    f.dot(102, 88); f.text(114, 85, "_x_"); f.text(102, 112, "_U_")
    f.dot(*N(0)); f.text(N(0)[0] + 13, N(0)[1] + 5, "_y_"); f.text(178, 60, "_N_")

# What is left of a set when only the points are kept that it lies around.
with Fig("thin", 172) as f:
    X = lambda n: 128 + 28 * n
    for y, S in ((20, {-1, 0, 1}), (56, {0})):
        pixels(f, y, S, -4, 4, 28, 16)
    assert {n for n in range(-9, 9) if {n - 1, n, n + 1} <= {-1, 0, 1}} == {0}
    for n in (-1, 0, 1):
        f.text(X(n), 86, str(n).replace("-", "−"))
    for y in (120, 150):
        f.line(8, y, 248, y, "h"); f.box(76, y - 8, 104, 16, "wash", 8); f.line(82, y, 174, y)
        f.dot(78, y, "c", 4); f.dot(178, y, "c", 4)

# The set U of the points around which N lies, and the set M of the fourth rule.
with Fig("core", 178) as f:
    f.box(14, 12, 228, 152, "l", 60)
    f.box(38, 34, 180, 108, "wash", 48)
    f.dot(94, 74); f.text(94, 64, "_x_")
    f.dot(162, 104); f.text(173, 101, "_y_")
    ring(f, 162, 104, 27)
    assert 162 + 27 < 218 and 104 + 27 < 142
    f.text(128, 118, "_M_", size=13); f.text(66, 122, "_U_"); f.text(230, 78, "_N_", size=13)

# The ball of radius r - d(x, y) around y lies in the ball of radius r around x.
with Fig("room", 190) as f:
    x, y, r = 122, 95, 84
    u, v = x + 44, y - 30
    s = r - math.hypot(44, 30)
    disc(f, x, y, r); ring(f, x, y, r); ring(f, u, v, s)
    f.line(x, y, u, v); f.dot(x, y); f.dot(u, v)
    e = (44 / math.hypot(44, 30), -30 / math.hypot(44, 30))
    dashed(f, u, v, u + s * e[0], v + s * e[1])
    f.line(x, y, x - r, y, "h")
    f.text(x, y + 20, "_x_"); f.text(u - 3, v - 9, "_y_"); f.text(x - r / 2, y - 7, "_r_"); f.text(u + s * .5 + 5, v - 1, "_s_")

# Discs and squares, each inside the one before.
with Fig("nested", 196) as f:
    r = 90
    for i in range(3):
        if i % 2 == 0 and i == 0:
            disc(f, 128, 98, r)
        ring(f, 128, 98, r)
        a = r / math.sqrt(2) - 1.5
        f.box(128 - a, 98 - a, 2 * a, 2 * a, "l", 0)
        r = a - 1.5
    f.dot(128, 98, "a", 3.6)

# The function that is x on the fractions and 0 elsewhere.
with Fig("dust", 176) as f:
    f.line(128, 8, 128, 168, "h")
    for i in range(-24, 25):
        t = i / 24
        f.dot(128 + 116 * t, 88 - 72 * t, "a", 1.5)
        f.dot(128 + 116 * (t + .02 if i < 24 else t), 88, "a", 1.5)
    f.dot(128, 88, "a", 4)
    f.text(140, 106, "0")


# ---------------------------------------------------------------- Which points does a set touch?
reading("dev.top.nearness.touching.from-outside")


def bar(f, X, y, a, b, left, right):
    """An interval from a to b; `left` and `right` say whether the ends belong to it (None: it goes on)."""
    f.line(X(a), y, X(b), y, "l")
    for t, e in ((a, left), (b, right)):
        if e is not None:
            f.dot(X(t), y, "a" if e else "c", 4)


# The four sets of the game that begins with the open interval.
with Fig("game", 172) as f:
    X = lambda t: 128 + 88 * (t - .5)
    lo, hi = -.8, 1.8
    for i, (inside, e) in enumerate(((1, 0), (1, 1), (0, 0), (0, 1))):
        y = 18 + 34 * i
        f.line(X(lo), y, X(hi), y, "h")
        if inside:
            bar(f, X, y, 0, 1, bool(e), bool(e))
        else:
            bar(f, X, y, lo, 0, None, bool(e)); bar(f, X, y, 1, hi, bool(e), None)
    f.text(X(0), 150, "0"); f.text(X(1), 150, "1")

# A region with a part of its rim.
with Fig("region", 168) as f:
    x, y, r = 128, 84, 70
    disc(f, x, y, r)
    a, b = [(x + r * math.cos(t), y + r * math.sin(t)) for t in (3.5, .35)]
    f.path(f"M{n1(a[0])} {n1(a[1])}A{r} {r} 0 0 1 {n1(b[0])} {n1(b[1])}", "l")
    f.path(f"M{n1(b[0])} {n1(b[1])}A{r} {r} 0 0 1 {n1(a[0])} {n1(a[1])}", "h", ' stroke-dasharray="3 4"')
    f.text(128, 90, "_A_")

# Adding neighbours again and again, and adding touched points on the line.
with Fig("spread", 188) as f:
    S = {0}
    for i in range(3):
        pixels(f, 18 + 32 * i, S, -4, 4, 28, 16)
        S = {n + e for n in S for e in (-1, 0, 1)}
    X = lambda t: 128 + 60 * t
    for i, e in enumerate((False, True, True)):
        y = 122 + 24 * i
        f.line(8, y, 248, y, "h"); bar(f, X, y, -1, 1, e, e)

# A jump tears f(x) from f(A).
with Fig("torn", 170) as f:
    f.line(20, 146, 240, 146, "h"); f.line(20, 146, 20, 10, "h")
    f.path("M44 116Q90 112 126 88", "l"); f.path("M130 40Q180 26 226 30", "l")
    f.dot(130, 86, "c", 4); f.dot(130, 40, "a", 4)
    dashed(f, 130, 82, 130, 44, "h")
    f.line(44, 146, 126, 146, "l"); f.dot(130, 146, "a", 4); f.text(84, 165, "_A_"); f.text(130, 165, "_x_")
    f.line(20, 116, 20, 88, "l"); f.dot(20, 40, "a", 4)
    f.text(47, 104, "_f_(_A_)"); f.text(45, 45, "_f_(_x_)")

# The row of the seven sets: two steps and then a circle of four, with a step into it.
with Fig("orbit", 196) as f:
    P = {"A": (24, 40), "kA": (84, 40), "U": (144, 40), "kU": (204, 40), "skU": (204, 100), "kskU": (204, 164), "skskU": (112, 132)}
    way = ["A", "kA", "U", "kU", "skU", "kskU", "skskU", "kU"]
    for i, (a, b) in enumerate(zip(way, way[1:])):
        (x, y), (u, v) = P[a], P[b]
        cut = (22, 24) if b == "skskU" else (20, 22) if a == "skskU" else (14, 14)
        f.arrow(x, y, u, v, 0, "l", cut=cut)
        d = math.hypot(u - x, v - y); nx, ny = (v - y) / d, -(u - x) / d
        s = 11 if a != "kskU" else -11
        if a == "skskU":
            s = 11
        f.text((x + u) / 2 + s * nx, (y + v) / 2 + s * ny + 4, "_k_" if i % 2 == 0 else "_s_", size=12)
    for n, (x, y) in P.items():
        f.text(x, y + 5, f"_{n}_")

# The seven sets of the example with fourteen.
with Fig("bars", 236) as f:
    X = lambda t: 44 + 40 * t
    I = lambda a, b, l, r: ("i", a, b, l, r)
    rows = [("A", [I(0, 1, 0, 0), I(1, 2, 0, 0), ("p", 3), ("q", 4, 5)]),
            ("kA", [I(0, 2, 1, 1), ("p", 3), I(4, 5, 1, 1)]),
            ("iA", [I(0, 1, 0, 0), I(1, 2, 0, 0)]),
            ("ikA", [I(0, 2, 0, 0), I(4, 5, 0, 0)]),
            ("kiA", [I(0, 2, 1, 1)]),
            ("kikA", [I(0, 2, 1, 1), I(4, 5, 1, 1)]),
            ("ikiA", [I(0, 2, 0, 0)])]
    for i, (name, parts) in enumerate(rows):
        y = 16 + 29 * i
        f.text(16, y + 5, f"_{name}_", size=13)
        f.line(X(-.2), y, X(5.15), y, "h")
        for q in parts:
            if q[0] == "i":
                bar(f, X, y, q[1], q[2], bool(q[3]), bool(q[4]))
            elif q[0] == "p":
                f.dot(X(q[1]), y, "a", 4)
            else:
                for j in range(11):
                    f.dot(X(q[1] + j / 10), y, "a", 1.5)
    for t in range(6):
        f.text(X(t), 226, str(t), size=13)


# ---------------------------------------------------------------- How few open sets does one have to name?
reading("dev.top.nearness.base-criterion.a-few-sets")

# Remainders of the factorials.
with Fig("clocks", 188) as f:
    X, Y = (lambda n: 52 + 30 * n), (lambda d: 36 + 27 * (d - 2))
    for n in range(1, 7):
        f.text(X(n) - 8, 14, f"{math.factorial(n)}", size=12)
    for d in range(2, 7):
        f.text(20, Y(d) + 5, f"by {d}", size=12)
        first = next(n for n in range(1, 9) if all(math.factorial(m) % d == 0 for m in range(n, 9)))
        f.raw(f'<rect class="wash" x="{X(first) - 22}" y="{Y(d) - 11}" width="{X(6) - X(first) + 28}" height="22" rx="4"/>')
        for n in range(1, 7):
            f.text(X(n) - 8, Y(d) + 5, str(math.factorial(n) % d))
    f.text(140, 176, "zeros from some place on", size=12)

# Two combs and their common teeth.
with Fig("combs", 176) as f:
    X = lambda t: 128 + 14 * t
    rows = [(2, 1), (3, 1), (6, 1)]
    for i, (d, a) in enumerate(rows):
        y = 40 + 48 * i
        f.line(X(-8.4), y, X(8.4), y, "h" if i < 2 else "l")
        for t in range(-8, 9):
            if (t - a) % d == 0:
                f.line(X(t), y, X(t), y - 20, "l")
                f.dot(X(t), y - 20, "a", 3)
    for t in range(-8, 9):
        if (t - 1) % 6 == 0:
            dashed(f, X(t), 20, X(t), 112, "h")
            f.text(X(t), 156, str(t).replace("-", "−"), size=13)

# Room in the intersection, and none.
with Fig("room", 128) as f:
    for x0, ok in ((66, True), (192, False)):
        disc(f, x0 - 18, 56, 38); disc(f, x0 + 18, 56, 38)
        ring(f, x0 - 18, 56, 38); ring(f, x0 + 18, 56, 38)
        if ok:
            f.raw(f'<circle class="l" fill="none" cx="{x0}" cy="56" r="13"/>')
        f.dot(x0, 56, "a", 3.5)
        f.text(x0 + (0 if ok else 8), 82 if ok else 61, "_x_", size=13)
        f.text(x0, 120, "room" if ok else "no room", size=13)

# The three combs of step three.
with Fig("slices", 132) as f:
    X = lambda t: 128 + 16 * t
    for r in range(3):
        y = 24 + 34 * r
        f.line(X(-7.4), y, X(7.4), y, "h")
        for t in range(-7, 8):
            if t % 3 == r:
                f.dot(X(t), y, "a" if r == 0 else "c", 4)
    f.text(X(0), 124, "0", size=13); f.text(X(3), 124, "3", size=13); f.text(X(-3), 124, "−3", size=13)

# Two rays.
with Fig("rays", 118) as f:
    a, b = 84, 172
    for y in (22, 50, 82):
        f.line(8, y, 248, y, "h")
    bar(f, lambda t: t, 22, a, 246, False, None)
    bar(f, lambda t: t, 50, 10, b, None, False)
    bar(f, lambda t: t, 82, a, b, False, False)
    f.text(a, 106, "_a_"); f.text(b, 106, "_b_")

# ---------------------------------------------------------------- When are two spaces the same?
reading("dev.top.nearness.homeomorphism-tests.the-same-space")

# The line above the interval.
with Fig("squeeze", 140) as f:
    X, Y = (lambda t: 128 + 36 * t), (lambda t: 128 + 100 * t / (1 + abs(t)))
    f.line(4, 32, 252, 32, "l")
    f.line(Y(0) - 100, 104, Y(0) + 100, 104, "l")
    for t in range(-3, 4):
        f.line(X(t), 32, Y(t), 104, "h")
        f.dot(X(t), 32, "a", 3.5); f.dot(Y(t), 104, "a", 3.5)
        f.text(X(t), 20, str(t).replace("-", "−"), size=13)
    f.dot(28, 104, "c", 4); f.dot(228, 104, "c", 4)
    f.text(28, 128, "−1", size=13); f.text(228, 128, "1", size=13); f.text(128, 128, "0", size=13)

# Winding the interval without its right end.
with Fig("wind", 188) as f:
    f.line(28, 24, 228, 24, "l")
    f.dot(28, 24, "a", 4); f.dot(228, 24, "c", 4)
    c, r = (128, 112), 60
    ring(f, *c, r)
    P = lambda t: (c[0] + r * math.cos(2 * math.pi * t), c[1] - r * math.sin(2 * math.pi * t))
    for q in (Q(1, 2), Q(2, 3), Q(3, 4), Q(4, 5), Q(5, 6), Q(6, 7), Q(7, 8)):
        f.dot(28 + 200 * float(q), 24, "a", 2.5); f.dot(*P(float(q)), "a", 2.5)
    f.dot(*P(0), "a", 4.5)
    f.text(28, 46, "0", size=13); f.text(228, 46, "1", size=13); f.text(206, 117, "0", size=13)

# Gates.
with Fig("gates", 96) as f:
    f.line(8, 24, 248, 24, "l")
    f.line(48, 72, 208, 72, "l")
    for i in range(7):
        f.dot(26 + 34 * i, 24, "a", 4)
    for i in range(6):
        f.dot(48 + 32 * i, 72, "c" if i in (0, 5) else "a", 4)

# Bending the interval so that p goes to q.
with Fig("bend", 190) as f:
    S = lambda x, y: (52 + 150 * x, 160 - 150 * y)
    p, q = .3, .7
    f.path("M52 160H202V10H52Z", "h")
    f.line(*S(0, 0), *S(p, q), "l"); f.line(*S(p, q), *S(1, 1), "l")
    dashed(f, *S(p, 0), *S(p, q), "h"); dashed(f, *S(0, q), *S(p, q), "h")
    for t in ((0, 0), (p, q), (1, 1)):
        f.dot(*S(*t), "a", 4)
    f.text(S(p, 0)[0], 180, "_p_"); f.text(38, S(0, q)[1] + 5, "_q_")
    f.text(52, 180, "0", size=13); f.text(202, 180, "1", size=13)

# ---------------------------------------------------------------- What is a topology on a finite set?
reading("dev.top.nearness.preorders.arrows-between-points")

# The nine shapes on three points. A shape is (classes with place and size, lines, number).
with Fig("nine", 268) as f:
    shapes = [([(-20, 0, 1), (0, 0, 1), (20, 0, 1)], []), ([(-12, 14, 1), (-12, -14, 1), (14, 14, 1)], [(0, 1)]),
              ([(0, 14, 1), (-16, -14, 1), (16, -14, 1)], [(0, 1), (0, 2)]), ([(0, -14, 1), (-16, 14, 1), (16, 14, 1)], [(1, 0), (2, 0)]),
              ([(0, 22, 1), (0, 0, 1), (0, -22, 1)], [(0, 1), (1, 2)]), ([(-16, 0, 1), (14, 0, 2)], []),
              ([(0, 14, 1), (0, -14, 2)], [(0, 1)]), ([(0, -14, 1), (0, 14, 2)], [(1, 0)]), ([(0, 0, 3)], [])]
    import itertools

    def ways(parts, lines):
        """Count the preorders on 1, 2, 3 of this shape."""
        seen = set()
        for order in itertools.permutations((1, 2, 3)):
            it, cl = iter(order), []
            for _, _, n in parts:
                cl.append([next(it) for _ in range(n)])
            rel = {(a, b) for c in cl for a in c for b in c} | {(a, b) for i, j in lines for a in cl[i] for b in cl[j]}
            rel |= {(a, d) for a, b in rel for c, d in rel if b == c}
            seen.add(frozenset(rel))
        return len(seen)

    total = 0
    for i, (parts, lines) in enumerate(shapes):
        cx, cy = 46 + 82 * (i % 3), 36 + 88 * (i // 3)
        for a, b in lines:
            f.line(cx + parts[a][0], cy + parts[a][1], cx + parts[b][0], cy + parts[b][1], "l")
        for x, y, n in parts:
            if n > 1:
                w = 8 * n + 4
                f.raw(f'<rect class="wash" x="{n1(cx + x - w)}" y="{n1(cy + y - 9)}" width="{2 * w}" height="18" rx="9"/>')
            for j in range(n):
                f.dot(cx + x + 14 * (j - (n - 1) / 2), cy + y, "a", 4)
        total += ways(parts, lines)
        f.text(cx, cy + 46, str(ways(parts, lines)), size=13)
    assert total == 29

# An open set goes up.
with Fig("up", 168) as f:
    P = {"a": (60, 140), "b": (150, 140), "c": (60, 76), "d": (150, 76), "e": (106, 18)}
    f.path("M44 84Q36 66 54 60L94 10Q106 -2 120 10L166 62Q176 82 156 92Q146 96 134 80Q106 60 80 82Q58 98 44 84Z", "wash")
    for a, b in (("a", "c"), ("b", "c"), ("b", "d"), ("c", "e"), ("d", "e")):
        f.line(*P[a], *P[b], "l")
    for x, y in P.values():
        f.dot(x, y, "a", 4.5)
    f.text(76, 145, "_x_"); f.text(50, 66, "_y_"); f.text(204, 60, "open", size=13)

# The circle and the space with four points.
with Fig("four", 128) as f:
    c, r = (64, 62), 40
    f.path(f"M{c[0] - r} {c[1]}A{r} {r} 0 0 1 {c[0] + r} {c[1]}A{r} {r} 0 0 1 {c[0] - r} {c[1]}", "l")
    f.dot(c[0] - r, c[1], "a", 4.5); f.dot(c[0] + r, c[1], "a", 4.5)
    f.text(10, 67, "_a_"); f.text(118, 67, "_b_"); f.text(64, 15, "_c_"); f.text(64, 122, "_d_")
    V = {"a": (166, 96), "b": (226, 96), "c": (166, 32), "d": (226, 32)}
    for a in "ab":
        for b in "cd":
            f.line(*V[a], *V[b], "l")
    for n, (x, y) in V.items():
        f.dot(x, y, "a", 4.5); f.text(x, y + (22 if n in "ab" else -12), f"_{n}_")


# ---------------------------------------------------------------- What does a part of a space inherit?
reading("dev.top.built.patching.cut-and-join")

# A good cut and a bad one.
with Fig("cut", 196) as f:
    f.line(16, 80, 240, 80, "h")
    f.line(48, 10, 124, 80, "l"); f.line(132, 80, 208, 10, "l")
    f.dot(124, 80, "a", 4); f.dot(132, 80, "a", 4)
    f.line(16, 176, 240, 176, "h")
    f.line(24, 176, 124, 176, "l"); f.line(132, 126, 232, 126, "l")
    f.dot(124, 176, "c", 4); f.dot(132, 126, "a", 4)

# The trace of an interval.
with Fig("trace", 112) as f:
    X = lambda t: 100 + 58 * t
    f.line(4, 26, 252, 26, "h")
    bar(f, X, 26, -1, 1, False, False)
    f.line(X(0), 78, X(2), 78, "h"); f.dot(X(2), 78, "a", 3)
    bar(f, X, 78, 0, 1, True, False)
    dashed(f, X(0), 26, X(0), 74, "h"); dashed(f, X(1), 30, X(1), 74, "h")
    for t in (0, 1, 2):
        f.text(X(t), 102, str(t), size=13)
    f.text(X(-1), 48, "−1", size=13)

# Infinitely many closed pieces that crowd at 0.
with Fig("zigzag", 124) as f:
    X, Y = (lambda t: 20 + 216 * t), (lambda t: 96 - 78 * t)
    f.line(X(0), Y(0), X(1), Y(0), "h")
    pts = []
    for n in range(1, 40):
        a, b = 1 / (n + 1), 1 / n
        pts += [(b, 0), ((a + b) / 2, 1)]
    f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in pts), "l")
    f.dot(X(0), Y(.5), "c", 4)
    for t, s in ((1, "1"), (1 / 2, "½"), (1 / 3, "⅓"), (1 / 4, "¼"), (0, "0")):
        f.text(X(t), 116, s, size=13)

# Two walks in the time of one.
with Fig("double", 150) as f:
    f.path("M24 90C50 20 90 20 128 62", "l"); f.path("M128 62C160 100 200 90 232 30", "l")
    for x, y, s, dx, dy in ((24, 90, "_q_", -10, -8), (128, 62, "_r_", 4, -12), (232, 30, "_s_", 10, -8)):
        f.dot(x, y, "a", 4.5); f.text(x + dx, y + dy, s)
    f.line(24, 120, 232, 120, "h")
    for x, s in ((24, "0"), (128, "½"), (232, "1")):
        f.line(x, 115, x, 125, "l"); f.text(x, 143, s, size=13)
    f.text(76, 114, "_u_"); f.text(180, 114, "_v_")

# ---------------------------------------------------------------- How many coordinates may an open set restrict?
reading("dev.top.built.product-map.all-coordinates")

# The gates 1/n.
with Fig("bars", 172) as f:
    X, Y = (lambda n: 26 + 25 * (n - 1)), (lambda t: 72 - 62 * t)
    for n in range(1, 10):
        f.line(X(n), Y(1 / n), X(n), Y(-1 / n), "l")
        f.dot(X(n), Y(1 / n), "c", 3); f.dot(X(n), Y(-1 / n), "c", 3)
        f.text(X(n), 158, str(n), size=13)
    f.line(8, Y(0), 248, Y(0), "l")
    dashed(f, 8, Y(.28), 248, Y(.28), "h")

# A disc is a union of rectangles.
with Fig("rectangles", 176) as f:
    c, r = (92, 84), 66
    ring(f, *c, r)
    for t in (Q(1, 14), Q(1, 8), Q(5, 28), Q(3, 14)):
        a = 2 * math.pi * float(t)
        u, v = r * math.cos(a), r * math.sin(a)
        f.raw(f'<rect class="wash" x="{n1(c[0] - u)}" y="{n1(c[1] - v)}" width="{n1(2 * u)}" height="{n1(2 * v)}"/>')
        f.raw(f'<rect class="h" fill="none" x="{n1(c[0] - u)}" y="{n1(c[1] - v)}" width="{n1(2 * u)}" height="{n1(2 * v)}"/>')
    f.line(184, 160, 250, 160, "h"); f.line(184, 160, 184, 20, "h")
    f.line(204, 160, 236, 160, "l"); f.line(184, 60, 184, 104, "l")
    f.raw('<rect class="wash" x="204" y="60" width="32" height="44"/>')
    for x in (204, 236):
        dashed(f, x, 160, x, 24, "h")
    for y in (60, 104):
        dashed(f, 184, y, 250, y, "h")
    f.text(220, 174, "_U_", size=13); f.text(174, 87, "_V_", size=13)

# A single 1 that moves to the right.
with Fig("wandering", 176) as f:
    for i in range(6):
        for j in range(8):
            f.dot(24 + 28 * j, 20 + 26 * i, "a" if i == j else "c", 4.5 if i == j else 3)
    f.text(236, 164, "…"); f.text(24, 168, "⋮"); f.text(108, 168, "⋮"); f.text(192, 168, "⋮")

# The values of xy/(x² + y²) on lines through the origin.
with Fig("rose", 196) as f:
    c = (128, 98)
    for (x, y), s in (((1, 0), "0"), ((2, 1), "⅖"), ((1, 1), "½"), ((1, 2), "⅖"), ((0, 1), "0"), ((-1, 1), "−½")):
        v = Q(x * y, x * x + y * y)
        assert {"0": 0, "⅖": Q(2, 5), "½": Q(1, 2), "−½": Q(-1, 2)}[s] == v
        d = math.hypot(x, y); u, w = x / d, y / d
        for e in (1, -1):
            f.line(c[0] + e * 7 * u, c[1] - e * 7 * w, c[0] + e * 68 * u, c[1] - e * 68 * w, "l")
        f.text(c[0] + 82 * u, c[1] - 82 * w + 5, s, size=13)
    f.dot(*c, "c", 4)

# The shadow of xy = 1.
with Fig("shadow", 204) as f:
    c, k = (128, 88), 22
    X, Y = (lambda x: c[0] + k * x), (lambda y: c[1] - k * y)
    f.line(X(-5), Y(0), X(5), Y(0), "h"); f.line(X(0), Y(3.7), X(0), Y(-3.7), "h")
    for e in (1, -1):
        ts = [math.exp(s / 10 * math.log(3.6)) for s in range(-10, 11)] + [4.2, 5]
        f.path("M" + "L".join(f"{n1(X(e * t))} {n1(Y(e / t))}" for t in ts), "l")
        for t in (Q(1, 3), Q(1, 2), 1, 2):
            t = float(t)
            dashed(f, X(e * t), Y(e / t), X(e * t), 190, "h")
    f.line(X(-5), 190, X(5), 190, "l"); f.dot(X(0), 190, "c", 4)


# ---------------------------------------------------------------- How are points glued?
reading("dev.top.built.quotient-map.the-superfluous-point")


def arc(f, c, r, a, b, k="l"):
    """The part of the circle from a to b turns, counted against the clock."""
    P = lambda t: (c[0] + r * math.cos(2 * math.pi * t), c[1] - r * math.sin(2 * math.pi * t))
    n = max(2, int(40 * abs(b - a)))
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (P(a + (b - a) * i / n) for i in range(n + 1))), k)
    return P(a), P(b)


# The interval, bent more and more; every curve has the same length.
with Fig("bend", 132) as f:
    length = 126
    f.line(65, 16, 65 + length, 16, "l")
    for x, t in ((65, "0"), (65 + length, "1")):
        f.dot(x, 16, "a", 4); f.text(x, 37, t, size=13)
    for cx, turn in ((44, .5), (132, .85), (216, 1)):
        r = length / (2 * math.pi * turn)
        for p in arc(f, (cx, 124 - r), r, .75 - turn / 2, .75 + turn / 2):
            f.dot(*p, "a", 4)

# An open set around the glued point.
with Fig("collar", 140) as f:
    f.line(20, 70, 116, 70, "h")
    f.line(20, 70, 42, 70, "l"); f.line(94, 70, 116, 70, "l")
    f.dot(20, 70, "a", 4); f.dot(116, 70, "a", 4); f.dot(42, 70, "c", 4); f.dot(94, 70, "c", 4)
    f.text(20, 94, "0", size=13); f.text(116, 94, "1", size=13)
    f.arrow(134, 70, 158, 70, 0, "h")
    c, r = (206, 70), 36
    ring(f, *c, r)
    t = 22 / 96
    p, q = arc(f, c, r, -t, t)
    f.dot(*p, "c", 4); f.dot(*q, "c", 4); f.dot(c[0] + r, c[1], "a", 4)
    f.text(c[0] + r + 10, 58, "_p_", size=13)

# The line above the circle.
with Fig("spiral", 220) as f:
    cx, rx, ry, base = 128, 56, 14, 192
    P = lambda t: (cx + rx * math.cos(2 * math.pi * t), 150 - 38 * t - ry * math.sin(2 * math.pi * t))
    pts = [P(i / 60) for i in range(-10, 201)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l")
    f.raw(f'<ellipse class="l" fill="none" cx="{cx}" cy="{base}" rx="{rx}" ry="{ry}"/>')
    a = .87
    x = cx + rx * math.cos(2 * math.pi * a)
    y = base - ry * math.sin(2 * math.pi * a)
    dashed(f, x, P(a + 2)[1] - 14, x, y, "h")
    for k, s in ((0, "_t_"), (1, "_t_ + 1"), (2, "_t_ + 2")):
        f.dot(*P(a + k), "a", 4); f.text(x + 34, P(a + k)[1] + 5, s, size=13)
    f.dot(x, y, "a", 4)

# The square with arrows, the tube and the ring.
with Fig("square", 224) as f:
    x0, y0, s = 80, 14, 92
    f.path(f"M{x0} {y0}H{x0 + s}V{y0 + s}H{x0}Z", "l")
    for x in (x0, x0 + s):
        f.path(f"M{x - 5} {y0 + s / 2 + 4}L{x} {y0 + s / 2 - 4}L{x + 5} {y0 + s / 2 + 4}", "l")
    for y in (y0, y0 + s):
        for d in (-4, 4):
            f.path(f"M{x0 + s / 2 + d - 4} {y - 5}L{x0 + s / 2 + d + 4} {y}L{x0 + s / 2 + d - 4} {y + 5}", "l")
    f.raw('<ellipse class="l" fill="none" cx="58" cy="138" rx="24" ry="7"/>')
    f.path("M34 138V204M82 138V204", "l"); f.path("M34 204A24 7 0 0 0 82 204", "l")
    f.raw('<ellipse class="l" fill="none" cx="184" cy="170" rx="54" ry="32"/>')
    f.path("M158 166Q184 186 210 166", "l"); f.path("M164 170Q184 156 204 170", "l")

# ---------------------------------------------------------------- When do the orbits of a group form a good space?
reading("dev.top.built.orbit-space.when-orbits-stay-apart")

# The plane, folded along the diagonal.
with Fig("fold", 196) as f:
    X, Y = (lambda x: 128 + 26 * x), (lambda y: 98 - 26 * y)
    f.raw(f'<path class="wash" d="M{X(-3.4)} {Y(-3.4)}L{X(3.4)} {Y(3.4)}L{X(-3.4)} {Y(3.4)}Z"/>')
    f.line(X(-3.6), Y(0), X(3.6), Y(0), "h"); f.line(X(0), Y(-3.6), X(0), Y(3.6), "h")
    f.line(X(-3.4), Y(-3.4), X(3.4), Y(3.4), "l")
    for x, y in ((1, 3), (-2, 1)):
        dashed(f, X(x), Y(y), X(y), Y(x), "h")
        f.dot(X(x), Y(y), "a", 4); f.dot(X(y), Y(x), "c", 4)
    f.dot(X(-2.4), Y(-2.4), "a", 4)

# Pairs in one orbit: whole numbers, and fractions with denominators up to 5.
with Fig("stripes", 146) as f:
    from fractions import Fraction
    a = 100
    for x0, shifts in ((14, range(-2, 3)), (142, sorted({Fraction(p, q) for q in range(1, 6) for p in range(-3 * q, 3 * q + 1)}))):
        f.path(f"M{x0} 14H{x0 + a}V{14 + a}H{x0}Z", "h")
        for r in shifts:
            r = float(r)   # the square shows 0 ≤ x, y ≤ 2.5
            p = [(x, x + r) for x in (max(0, -r), min(2.5, 2.5 - r))]
            if p[0][0] < p[1][0]:
                (u, v), (w, z) = p
                f.line(x0 + u * a / 2.5, 14 + a - v * a / 2.5, x0 + w * a / 2.5, 14 + a - z * a / 2.5, "l")
    f.text(64, 136, "whole numbers", size=13); f.text(192, 136, "fractions", size=13)


# ---------------------------------------------------------------- What topology does a construction deserve?
reading("dev.top.built.initial.every-open-set-has-a-price")

# A vertical strip; and two strips with the rectangle in which they meet.
with Fig("strips", 128) as f:
    a = 104
    for x0 in (12, 140):
        f.raw(f'<rect class="wash" x="{x0 + 38}" y="12" width="30" height="{a}"/>')
        f.line(x0 + 38, 12, x0 + 38, 12 + a, "l"); f.line(x0 + 68, 12, x0 + 68, 12 + a, "l")
        f.path(f"M{x0} 12H{x0 + a}V{12 + a}H{x0}Z", "h")
    f.dot(65, 40, "a", 4); f.dot(65, 88, "a", 4)
    f.raw(f'<rect class="wash" x="140" y="46" width="{a}" height="26"/>')
    f.line(140, 46, 140 + a, 46, "l"); f.line(140, 72, 140 + a, 72, "l")
    f.raw('<rect class="wash" x="178" y="46" width="30" height="26"/>')
    f.path("M178 46V72M208 46V72", "l")

# Some of the roads, and the points (1/n, 1/n).
with Fig("ants", 200) as f:
    X, Y = (lambda x: 48 + 160 * x), (lambda y: 172 - 160 * y)
    for k in range(-1, 5):
        c = k / 4 + (.125 if k in (0, 1) else 0) * 0
        f.line(X(c), Y(-.12), X(c), Y(1.08), "l" if k == 0 else "h")
        f.line(X(-.25), Y(c), X(1.12), Y(c), "l" if k == 0 else "h") if k > -1 else None
    for n in range(1, 14):
        f.dot(X(1 / n), Y(1 / n), "c", 3.4 if n < 5 else 2.2)
    f.dot(X(0), Y(0), "a", 4)

# ---------------------------------------------------------------- How do gluing and matching work with spaces?
reading("dev.top.limits.pushout.factor.two-climbers")

WEST, EAST = (0, 2, 1, 3), (0, 1.5, .5, 3)

# The two ways to the summit.
with Fig("mountain", 130) as f:
    Y = lambda h: 116 - 32 * h
    f.path("M" + "L".join(f"{n1(12 + 116 * s / 3)} {n1(Y(h))}" for s, h in enumerate(WEST)), "l")
    f.path("M" + "L".join(f"{n1(244 - 116 * t / 3)} {n1(Y(h))}" for t, h in enumerate(EAST)), "l")
    dashed(f, 12 + 116 * .5 / 3, Y(1), 244 - 116 * (2 / 3) / 3, Y(1), "h")
    f.dot(12 + 116 * .5 / 3, Y(1), "a", 4); f.dot(244 - 116 * (2 / 3) / 3, Y(1), "a", 4)
    f.dot(128, Y(3), "c", 4)

# The pairs of points at the same height, computed piece by piece.
with Fig("pairs", 226) as f:
    a, x0, y0 = 62, 42, 200
    X, Y = (lambda s: x0 + a * s), (lambda t: y0 - a * t)
    f.path(f"M{X(0)} {Y(0)}H{X(3)}V{Y(3)}H{X(0)}Z", "h")
    for i in range(3):
        for j in range(3):
            p, q, u, v = WEST[i], WEST[i + 1], EAST[j], EAST[j + 1]
            lo, hi = max(min(p, q), min(u, v)), min(max(p, q), max(u, v))
            if lo < hi:
                at = lambda h: (X(i + (h - p) / (q - p)), Y(j + (h - u) / (v - u)))
                f.line(*at(lo), *at(hi), "l")
    f.dot(X(0), Y(0), "a", 4); f.dot(X(3), Y(3), "a", 4)
    f.text(X(1.5), Y(0) + 20, "first climber", size=13)
    f.raw(f'<g transform="rotate(-90 {X(0) - 14} {Y(1.5)})">')
    f.text(X(0) - 14, Y(1.5) + 4, "second climber", size=13)
    f.raw("</g>")

# Two discs on one another, and one disc with its rim drawn together.
with Fig("discs", 196) as f:
    ell = lambda cx, cy, rx, ry, k="l": f.raw(f'<ellipse class="{k}" fill="none" cx="{cx}" cy="{cy}" rx="{rx}" ry="{ry}"/>')
    ell(54, 34, 38, 11); ell(54, 66, 38, 11)
    f.arrow(108, 50, 134, 50, 0, "h")
    ell(196, 50, 40, 40); f.path("M156 50A40 11 0 0 0 236 50", "l"); f.path("M156 50A40 11 0 0 1 236 50", "h")
    ell(54, 146, 38, 11)
    f.arrow(108, 146, 134, 146, 0, "h")
    f.path("M190 112C150 122 146 186 196 186C246 186 242 122 202 112", "l")
    ell(196, 112, 6, 2.4)


# ---------------------------------------------------------------- What can sequences see?
reading("dev.top.filters.first-countable.a-lamp-for-every-number")

# An allowed picture and "all on"; the inspector looks at the marked lamps.
with Fig("lamps", 104) as f:
    seen, on = {4, 10, 11, 17, 25}, {1, 14, 21}
    for y, lit in ((24, lambda k: k in seen or k in on), (66, lambda k: True)):
        for k in range(30):
            f.dot(12 + 8 * k, y, "a" if lit(k) else "c", 3)
    for k in seen:
        f.path(f"M{12 + 8 * k - 4} 90L{12 + 8 * k} 82L{12 + 8 * k + 4} 90", "l")
        dashed(f, 12 + 8 * k, 32, 12 + 8 * k, 58, "h")

# Sets that shrink towards a point, and a point chosen from each.
with Fig("shrink", 156) as f:
    c = (150, 80)
    for k, r in enumerate((70, 52, 34, 15)):
        ring(f, c[0], c[1], r)
        t = (.47, .66, .4, .6)[k]
        q = (70, 52, 34, 15, 4)[k + 1]
        f.dot(*on_circle(c, (r + q) / 2, [t])[0], "c", 3.4)
        f.text(c[0], c[1] - r + 13, f"_V_{'₁₂₃₄'[k]}", size=12) if k < 3 else None
    f.dot(*c, "a", 4)

# ---------------------------------------------------------------- What does a limit remember of a family?
reading("dev.top.filters.filters-suffice.close-enough")

# Four families; three members of each, one above the other.
with Fig("families", 236) as f:
    rows = (("_n_ → ∞", None), ("_t_ → ∞", ((90, 236), (130, 236), (170, 236))),
            ("_t_ → 0 from the right", ((128, 210), (128, 176), (128, 150))),
            ("_t_ → 0, without 0", ((46, 210), (80, 176), (106, 150))))
    for k, (name, spans) in enumerate(rows):
        y = 44 + 58 * k
        f.text(128, y - 30, name, size=13)
        if spans is None:
            for j in range(3):
                for n in range(3 * j, 13):
                    f.dot(26 + 17 * n, y - 16 + 8 * j, "a", 2.6)
        else:
            f.line(16, y + 8, 240, y + 8, "h")
            for j, (a, b) in enumerate(spans):
                yy = y - 16 + 8 * j
                if k == 3:
                    f.line(a, yy, 125, yy, "l"); f.line(131, yy, b, yy, "l"); f.dot(128, yy, "c", 3)
                    f.dot(a, yy, "c", 2.4); f.dot(b, yy, "c", 2.4)
                else:
                    f.line(a, yy, b, yy, "l"); f.dot(a, yy, "c", 2.4)
                    if k == 2: f.dot(b, yy, "c", 2.4)
            if k > 1: f.dot(128, y + 8, "a", 3)

# Two points that cannot be kept apart: every open set around one meets every open set around the other.
with Fig("sets", 116) as f:
    a, b, y = (128, 42), (128, 74), 58
    f.line(14, y, 118, y, "l"); f.line(138, y, 242, y, "l")
    f.dot(*a, "a", 4); f.dot(*b, "a", 4)
    f.text(128, 30, "_x_", size=13); f.text(128, 96, "_y_", size=13)
    for x0, x1 in ((72, 118), (138, 184)):
        f.raw(f'<rect class="wash" x="{x0}" y="{y - 8}" width="{x1 - x0}" height="16"/>')
        f.line(x0, y, x1, y, "l")
    f.text(95, y + 26, "_U_ ∩ _V_", size=13); f.text(161, y + 26, "_U_ ∩ _V_", size=13)

# ---------------------------------------------------------------- How does one converge without counting?
reading("dev.top.filters.nets-suffice.many-early-stages")

# The numbers 2^(-n) at all integers n: heights are 2^(-n) times 16.
with Fig("early", 176) as f:
    X, Y = lambda n: 104 + 22 * n, lambda v: 140 - 16 * v
    f.raw(f'<rect class="wash" x="{n1(X(0) + 11)}" y="{n1(Y(1))}" width="{n1(246 - X(0) - 11)}" height="{n1(Y(-1) - Y(1))}"/>')
    f.line(10, Y(0), 246, Y(0), "h")
    for n in range(-3, 7):
        f.dot(X(n), Y(2.0 ** -n), "a", 3.4)
    for n in (-3, -2, -1, 0, 1, 2, 3):
        f.text(X(n), 172, str(n).replace("-", "−"), size=12)
    f.text(X(-4) - 4, 172, "…", size=12); f.text(X(4) + 4, 172, "…", size=12)
    f.text(X(-3) + 14, Y(8) + 5, "8", size=12); f.text(X(-2) + 14, Y(4) + 5, "4", size=12); f.text(X(-1) + 14, Y(2) + 2, "2", size=12)

# Stages of a sequence that comes back to x: how near it is at each stage decides which rows are full.
with Fig("returns", 156) as f:
    level = (1, 0, 2, 0, 1, 3, 0, 2, 0, 3, 1, 4)      # x_i lies in the first level[i] of the four sets
    for r in range(4):
        y = 112 - 28 * r
        f.text(14, y + 5, f"_U_{'₁₂₃₄'[r]}", size=13)
        for i, v in enumerate(level):
            f.dot(42 + 18 * i, y, "a" if r < v else "c", 4.4 if r < v else 3)
    for i in range(len(level)):
        f.text(42 + 18 * i, 146, f"{i + 1}", size=10)

# ---------------------------------------------------------------- What is a sum without an order?
reading("dev.top.filters.unordered-sums.no-first-term")

# The subsets of {1, 2, 3, 4} by size; the way that a series takes is thick.
with Fig("paths", 214) as f:
    from itertools import combinations
    at = {}
    for k in range(5):
        row = list(combinations((1, 2, 3, 4), k))
        for j, E in enumerate(row):
            at[E] = (128 + (j - (len(row) - 1) / 2) * (42 if k == 2 else 56), 196 - 45 * k)
    for E, (x, y) in at.items():
        for F, (u, v) in at.items():
            if len(F) == len(E) + 1 and set(E) < set(F):
                on = F == tuple(range(1, len(F) + 1)) and E == tuple(range(1, len(E) + 1))
                f.raw(f'<line class="{"l" if on else "h"}" x1="{n1(x)}" y1="{n1(y - 11)}" x2="{n1(u)}" y2="{n1(v + 7)}"'
                      + (' style="stroke-width:3.4"' if on else '') + '/>')
    for E, (x, y) in at.items():
        f.text(x, y + 3, "".join(map(str, E)) or "∅", size=13)

# Two stages with the same cutting points and different tags.
with Fig("tags", 116) as f:
    cuts, one, two = (0, .22, .5, .68, 1), (.05, .4, .62, .7), (.16, .3, .56, .92)
    X = lambda t: 20 + 216 * t
    for y, tags in ((28, one), (88, two)):
        f.line(X(0), y, X(1), y, "l")
        for c in cuts: f.line(X(c), y - 9, X(c), y + 9, "l")
        for a, b, t in zip(cuts, cuts[1:], tags):
            assert a <= t <= b
            f.dot(X(t), y, "a", 4)
    f.arrow(108, 40, 108, 76, 0, cut=(0, 0)); f.arrow(148, 76, 148, 40, 0, cut=(0, 0))

# ---------------------------------------------------------------- What if a filter decides about every set?
reading("dev.top.filters.compact-tests.every-set-decided")

# Halving: the large half is thick, and is cut again below. The limit is 5/7 here.
with Fig("halves", 150) as f:
    a, b, x = 0.0, 1.0, 5 / 7
    X = lambda t: 18 + 220 * t
    for k in range(5):
        y = 20 + 24 * k
        f.line(X(a), y, X(b), y, "h")
        c = (a + b) / 2
        u, v = (a, c) if x <= c else (c, b)
        f.raw(f'<line class="l" style="stroke-width:3.4" x1="{n1(X(u))}" y1="{y}" x2="{n1(X(v))}" y2="{y}"/>')
        for t in (a, c, b): f.line(X(t), y - 5, X(t), y + 5, "l")
        assert u <= x <= v
        a, b = u, v
    dashed(f, X(x), 122, X(x), 130, "h"); f.dot(X(x), 134, "a", 4); f.text(X(x) + 14, 139, "_x_", size=13)

# The first three binary digits of eight numbers: lamp k/8 is on in picture n if its n-th digit is 1.
with Fig("digits", 150) as f:
    for n in range(1, 4):
        y = 20 + 24 * (n - 1)
        f.text(16, y + 5, str(n), size=13)
        for k in range(8):
            f.dot(44 + 26 * k, y, "a" if (k >> (3 - n)) & 1 else "c", 5)
    for k in range(8):
        for n in range(1, 4):
            f.text(44 + 26 * k, 96 + 16 * (n - 1), str((k >> (3 - n)) & 1), size=12)

# ---------------------------------------------------------------- What does "equally close everywhere" mean?
reading("dev.top.filters.extend.settling-down")

# Left: the pairs of reals with |x - y| < r. Right: the pairs of integers with a difference divisible by 4.
with Fig("strips", 132) as f:
    a, s, r = 10, 108, 20
    y0 = 12
    f.raw(f'<path class="wash" d="M{a} {y0 + s}L{a} {y0 + s - r}L{a + s - r} {y0}L{a + s} {y0}L{a + s} {y0 + r}L{a + r} {y0 + s}Z"/>')
    f.raw(f'<rect class="h" fill="none" x="{a}" y="{y0}" width="{s}" height="{s}"/>')
    f.line(a, y0 + s, a + s, y0, "l")
    dashed(f, a, y0 + s - r, a + s - r, y0, "h"); dashed(f, a + r, y0 + s, a + s, y0 + r, "h")
    n, x1 = 11, 148
    for i in range(n):
        for j in range(n):
            x, y = x1 + 9.8 * i, y0 + s - 5 - 9.8 * j
            if (i - j) % 4 == 0: f.dot(x, y, "a", 3.4)
            else: f.dot(x, y, "a", .9)

# A third point p near both x and y.
with Fig("third", 150) as f:
    c = (118, 76)
    disc(f, *c, 33); ring(f, *c, 66); ring(f, *c, 33)
    x, y = (140, 58), (161, 40)
    assert math.dist(c, x) < 33 and math.dist(x, y) < 33 and math.dist(c, y) < 66
    f.line(*c, *x, "l"); f.line(*x, *y, "l")
    for (u, v), t, dx, dy in ((c, "_p_", -12, 4), (x, "_x_", 2, 17), (y, "_y_", -9, -3)):
        f.dot(u, v, "a", 4); f.text(u + dx, v + dy, t, size=13)
