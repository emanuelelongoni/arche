"""Draw the figures of the readings on compact spaces. Every position that states something is computed.

    python3 tools/reading_figures_compact.py
"""
import math
import random

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1

# ---------------------------------------------------------------- Is there one margin for all points?
reading("dev.top.finite.induction.one-margin-for-all")

# The set of x is drawn at the height x, from 0 to 2x and not beyond 1. The set of 0 is the thick line below.
with Fig("triangle", 176) as f:
    X, Y = lambda t: 18 + 220 * t, lambda t: 146 - 132 * t
    f.raw(f'<rect class="wash" x="{n1(X(.42))}" y="8" width="22" height="146"/>')
    for i in range(1, 17):
        x = i / 16
        f.line(X(0), Y(x), X(min(1, 2 * x)), Y(x), "h")
        f.dot(X(x), Y(x), "a", 2.4)
    f.path(f"M{n1(X(0))} 154H{n1(X(.1))}", "l", ' style="stroke-width:4.5"')
    f.text(X(0), 173, "0"); f.text(X(1), 173, "1")

# The ball of radius 2r inside U, and the ball of radius r around a point y of the ball of radius r.
with Fig("half", 178) as f:
    cx, cy, r = 128, 88, 38
    f.path("M34 92C30 30 82 4 140 6C206 8 232 50 226 98C220 150 170 174 118 170C62 166 38 140 34 92Z", "h")
    ring(f, cx, cy, 2 * r, "h"); disc(f, cx, cy, r)
    a = math.radians(-35); y = (cx + 0.86 * r * math.cos(a), cy + 0.86 * r * math.sin(a))
    ring(f, *y, r, "l")
    f.dot(cx, cy); f.dot(*y, "c")
    f.text(cx - 10, cy + 5, "_x_", "end"); f.text(y[0] + 9, y[1] + 4, "_y_", "start"); f.text(46, 30, "_U_")

with Fig("steep", 168) as f:
    X, Y = lambda t: 24 + 52 * t, lambda t: 148 - 34 * t
    f.line(X(0), Y(0), 244, Y(0), "h"); f.line(X(0), Y(0), X(0), 8, "h")
    curve(f, [(X(t / 40), Y(40 / t)) for t in range(10, 169)])
    for a in (0.3, 2.8):
        b = a + 0.35
        for t in (a, b):
            dashed(f, X(t), Y(0), X(t), Y(1 / t), "h"); f.dot(X(t), Y(1 / t), "c", 3.2)
        f.path(f"M{n1(X(a))} {n1(Y(0))}H{n1(X(b))}", "l", ' style="stroke-width:4.5"')


# ---------------------------------------------------------------- Is a limit of solvable problems solvable?
reading("dev.top.tube.projection.light-from-above")

with Fig("shadow", 190) as f:
    X, Y = lambda a: 128 + 96 * a, lambda x: 80 - 7 * x
    f.line(12, Y(0), 244, Y(0), "h"); f.line(X(0), 6, X(0), 154, "h")
    for s in (1, -1):
        curve(f, [(X(s / x), Y(s * x)) for x in [0.85 + i * 9.6 / 90 for i in range(91)]])
    f.path(f"M12 170H{n1(X(0) - 5)}M{n1(X(0) + 5)} 170H244", "l", ' style="stroke-width:4.5"')
    f.dot(X(0), 170, "c")
    for a in (-0.9, -0.5, 0.5, 0.9):
        f.arrow(X(a), 128 if a > 0 else 138, X(a), 166, 0, "h", cut=(0, 3))
    f.text(X(0), 188, "0")

with Fig("strip", 170) as f:
    X, Y = lambda a: 128 + 100 * a, lambda x: 84 - 19 * x
    pts = [i / 10 for i in range(-42, 43)]
    right = [(X(1 / (1 + x * x)), Y(x)) for x in pts]; left = [(X(-1 / (1 + x * x)), Y(x)) for x in reversed(pts)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in right + left) + "Z", "wash")
    f.line(X(0), 2, X(0), 166)
    for a in (-0.16, 0.16):
        dashed(f, X(a), 2, X(a), 166, "h")
    f.text(X(0.62), Y(0) + 5, "_O_")

with Fig("tube", 176) as f:
    f.box(66, 74, 104, 82, "wash", 3); f.box(92, 16, 110, 84, "wash", 3)
    f.path("M66 74H170V156H66ZM92 16H202V100H92Z", "h")
    f.line(128, 6, 128, 164)
    for x in (92, 170):
        dashed(f, x, 6, x, 164, "l")
    f.text(128, 176, "_a_"); f.text(52, 120, "_A_"); f.text(216, 62, "_A′_")

# The parameters 1, 2, 3, … and all numbers between them, on their way to a new point.
with Fig("infinity", 116) as f:
    X = lambda t: 236 - 210 / t
    for n, y in ((4, 26), (2, 44)):
        f.path(f"M{n1(X(n))} {y}H236", "h", ' style="stroke-width:3"'); f.text(X(n) - 8, y + 4, f"_x_ ≥ {n}", "end", 13)
    f.line(X(1), 78, 230, 78, "h")
    for n in range(1, 30):
        f.dot(X(n), 78, "a", 4 if n < 5 else 2)
    f.dot(236, 78, "c", 5)
    for n in (1, 2, 3):
        f.text(X(n), 104, str(n))
    f.text(236, 104, "∞")


# ---------------------------------------------------------------- What does compactness mean for a distance?
reading("dev.top.compact.three-forms.one-more-axis")

# Three axes of R^3 seen along the diagonal of the cube; centres at the distance sqrt 2 on them. So the balls touch.
with Fig("axes", 200) as f:
    u, ax = 36, [(math.sqrt(2 / 3) * math.sin(t), -math.sqrt(2 / 3) * math.cos(t)) for t in (0, 2 * math.pi / 3, -2 * math.pi / 3)]
    o = (128, 100)
    ring(f, *o, 2.5 * u, "h")
    for i, (a, b) in enumerate(ax):
        f.line(o[0], o[1], o[0] + 3.3 * u * a, o[1] + 3.3 * u * b, "h")
        c = (o[0] + math.sqrt(2) * u * a, o[1] + math.sqrt(2) * u * b)
        disc(f, *c, u); ring(f, *c, u, "l"); f.dot(*c, "a", 3.4)
    f.dot(*o, "c", 3.6)

with Fig("net", 120) as f:
    for x0, k in ((14, 3), (142, 6)):
        f.box(x0, 10, 100, 100, "h", 2)
        s = 100 / k
        for i in range(k):
            for j in range(k):
                x, y = x0 + s * (i + .5), 10 + s * (j + .5)
                f.dot(x, y, "a", 2.6)
                if i == 1 and j == 1: disc(f, x, y, s * 0.74)

with Fig("shrink", 150) as f:
    c, r, p = (70, 76), 56, []
    a = 0.35
    for n in range(7):
        ring(f, *c, r, "l" if n < 4 else "h"); p.append(c); f.dot(*c, "a", 2.6)
        d = 1.25 * r
        assert d < 1.5 * r
        c = (c[0] + d * math.cos(a), c[1] + d * math.sin(a)); r /= 2; a = -a * 1.2
    f.dot(*c, "c", 3.6); f.text(c[0] + 12, c[1] + 5, "_x_")


# ---------------------------------------------------------------- What does it cost that every product of compact spaces is compact?
reading("dev.top.compact.tychonoff.shoes-and-socks")

with Fig("columns", 178) as f:
    xs = [22 + 30 * i for i in range(8)]
    low = {2: 96, 3: 128, 6: 110}
    pts = [(x, low.get(i, 26)) for i, x in enumerate(xs)]
    for x in xs:
        f.box(x - 11, 62, 22, 92, "wash", 10)
    curve(f, pts, "l")
    for i, x in enumerate(xs):
        if i in low: f.dot(x, 26, "b", 3.4)
        f.dot(*pts[i], "c" if i in low else "a", 4.2)
    f.text(xs[0], 174, "_X_₁", size=13); f.text(xs[1], 174, "_X_₂", size=13); f.text(xs[4] + 14, 174, "…")

with Fig("gap", 170) as f:
    x0, y0, s = 60, 12, 132
    f.box(x0, y0, s, s, "h", 0)
    for a, b in ((0, .4), (.58, 1)):
        f.box(x0 + s * a, y0, s * (b - a), s, "wash", 0)
    for a, b in ((0, .3), (.45, 1)):
        f.path(f"M{x0} {n1(y0 + s * a)}H{x0 + s}M{x0} {n1(y0 + s * b)}H{x0 + s}", "h")
        for k in range(1, 12):
            t = a + (b - a) * k / 12
            f.line(x0, y0 + s * t, x0 + s, y0 + s * t, "h")
    px, py = x0 + s * .49, y0 + s * .375
    dashed(f, px, py, px, y0 + s + 6); dashed(f, px, py, x0 - 6, py)
    f.dot(px, py, "c", 5)
    f.text(px, y0 + s + 20, "_x_₁"); f.text(x0 - 12, py + 5, "_x_₂", "end")

with Fig("rays", 112) as f:
    X = lambda t: 20 + 216 * t
    s, b = 0.62, 0.5
    f.line(X(0), 74, X(1), 74, "h")
    for i, a in enumerate((0.2, 0.36, 0.48, 0.56)):
        assert a < s
        f.path(f"M{n1(X(0))} {58 - 11 * i}H{n1(X(a))}", "l", ' style="stroke-width:3"')
    f.path(f"M{n1(X(b))} 74H{n1(X(1))}", "l", ' style="stroke-width:4.5"')
    f.dot(X(s), 74, "c", 5); f.dot(X(b), 74, "b", 4)
    f.text(X(s), 100, "_s_"); f.text(X(b), 100, "_b_")

# ---------------------------------------------------------------- If any finitely many wishes can be granted, can all?
reading("dev.top.finite.plane-colouring.seven-points")

with Fig("stuck", 74) as f:
    f.line(40, 30, 216, 30)
    f.dot(40, 30, "a", 9); f.dot(216, 30, "c", 9); f.dot(128, 30, "b", 9)
    f.text(128, 64, "?")

with Fig("wishes", 156) as f:
    f.box(20, 10, 216, 134, "h", 8)
    cx, cy = 132, 82
    for (x, y, rx, ry, t) in ((98, 70, 66, 44, -12), (164, 66, 62, 42, 18), (134, 102, 72, 34, 4)):
        q = math.radians(-t); u, v = (cx - x) * math.cos(q) - (cy - y) * math.sin(q), (cx - x) * math.sin(q) + (cy - y) * math.cos(q)
        assert (u / rx) ** 2 + (v / ry) ** 2 < 1
        f.raw(f'<ellipse class="wash" cx="{x}" cy="{y}" rx="{rx}" ry="{ry}" transform="rotate({t} {x} {y})"/>')
        f.raw(f'<ellipse class="h" fill="none" cx="{x}" cy="{y}" rx="{rx}" ry="{ry}" transform="rotate({t} {x} {y})"/>')
    f.dot(cx, cy, "a", 4.6)

# ---------------------------------------------------------------- Where do the points go that run away?
reading("dev.top.finite.new-point.over-the-top")


def arc(cx, cy, r, a, b):
    """Points of a circle, the angle in degrees from the top, clockwise."""
    return [(cx + r * math.sin(math.radians(a + (b - a) * i / 60)), cy - r * math.cos(math.radians(a + (b - a) * i / 60))) for i in range(61)]


with Fig("hood", 176) as f:
    cx, cy, r, w = 128, 82, 56, 62
    floor = cy + r
    f.path(f"M12 {floor}H244", "h")
    curve(f, arc(cx, cy, r, w, 360 - w), "h")
    pts = arc(cx, cy, r, -w, w)
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l", ' style="stroke-width:4.5"')
    f.dot(cx, cy - r, "c", 5)
    f.text(cx, cy - r - 11, "∞"); f.text(cx, cy + 6, "_K_ below", size=13)

with Fig("local", 156) as f:
    f.box(12, 8, 232, 140, "h", 8)
    disc(f, 112, 82, 56); ring(f, 112, 82, 56, "l")
    f.raw('<circle class="h" fill="none" cx="102" cy="88" r="26" stroke-dasharray="5 4"/>')
    f.dot(102, 88, "a", 4.4)
    f.text(116, 93, "_x_", "start"); f.text(112, 47, "_K_"); f.text(214, 34, "∞")

with Fig("project", 168) as f:
    cx, cy, r = 128, 74, 48
    y0 = 142
    f.line(8, y0, 248, y0, "l"); ring(f, cx, cy, r, "l")
    N = (cx, cy - r)
    for x in (-104, -52, 34, 82, 112):
        d = (x, y0 - N[1])
        t = 2 * r * d[1] / (d[0] ** 2 + d[1] ** 2)
        p = (N[0] + t * d[0], N[1] + t * d[1])
        assert abs(math.hypot(p[0] - cx, p[1] - cy) - r) < 1e-6
        f.line(*N, cx + x, y0); f.dot(*p, "b", 3.6); f.dot(cx + x, y0, "a", 3.6)
    f.dot(*N, "c", 5)

# ---------------------------------------------------------------- How many new points does it take until every bounded sequence extends?
reading("dev.top.finite.standing-still.every-question-answered")

with Fig("approach", 104) as f:
    X = lambda t: 24 + 208 * t
    f.line(12, 40, 244, 40, "h")
    f.dot(X(.36), 40, "c", 5); f.dot(X(.7), 40, "c", 5)
    for k in range(1, 9):
        f.dot(X(.36 - .34 / k), 40, "a", 3.2)
        f.dot(X(.7 + .28 / k * (-1) ** k * (1 if k > 1 else -1) * (.7 if k > 1 else 1)), 40, "b", 3.2)
    f.text(X(.36), 72, "_x_"); f.text(X(.7), 72, "_y_")

with Fig("hat", 150) as f:
    f.box(14, 10, 228, 60, "wash", 10); f.box(14, 80, 228, 60, "h", 10)
    for y, k in ((40, 0), (110, 1)):
        for n in range(1, 13):
            f.dot(24 + 150 * (1 - 6 / (2 * n - 1 + k + 5)), y, "a" if not k else "b", 3)
        for i in range(3):
            f.dot(186 + 9 * (i % 2), y - 15 + 15 * i, "c", 4)
    f.text(224, 45, "_Â_")

with Fig("apart", 120) as f:
    for j in range(5):
        x, r = 34 + 40 * j - 2.2 * j * j, 17 - 1.8 * j
        disc(f, x, 52, r, "wash") if j % 2 else None
        ring(f, x, 52, r, "h"); f.dot(x, 52, "a", 3.6)
        f.text(x, 98, "yes" if j % 2 else "no", size=13)
    f.text(204, 57, "…"); f.dot(234, 52, "c", 5); f.text(234, 98, "?")

with Fig("stages", 300) as f:
    top = 10
    for c, m in enumerate((4, 2, 1)):
        for n in range(1, 41):
            f.dot(20 + 178 * (1 - 7 / (n + 6)), top + 9 + 20 * (n % m), "a", 2.8)
        for r in range(m):
            f.dot(218, top + 9 + 20 * r, "c", 5)
        top += 20 * m
        if c < 2:
            f.path(f"M110 {top + 10}V{top + 44}m-5 -7l5 7l5 -7", "l")
            top += 54

# ---------------------------------------------------------------- How does one name every point with yes and no?
reading("dev.top.compact.peano-curve.yes-and-no")

with Fig("diagonal", 158) as f:
    pick = random.Random(5)
    row = list(range(16))
    for i in range(5):
        for k in range(16):
            x, y = 20 + 14.4 * k, 18 + 30 * i
            if k in row:
                j = row.index(k)
                f.dot(x, y, "a" if j == i else "b", 5 if j == i else 3)
                if j == i: ring(f, x, y, 8, "l")
            else:
                f.dot(x, y, "c", 1.6)
        # The next selection keeps the terms before the next marked one and loses some others.
        row = [k for j, k in enumerate(row) if j <= i or pick.random() < .72 or len(row) - j <= 1]

with Fig("squeeze", 196) as f:
    f.raw('<circle class="wash" cx="128" cy="68" r="58"/>'); ring(f, 128, 68, 58, "h")
    f.dot(128, 68, "a", 4.6); f.line(92, 40, 160, 104, "l"); f.dot(92, 40, "b", 4); f.dot(160, 104, "b", 4)
    f.text(140, 62, "_g_(_t_)", "start", 13)
    y = 164
    f.line(20, y, 236, y, "h")
    for a, b in ((20, 34), (60, 66), (96, 122), (170, 190), (204, 214), (228, 236)):
        f.path(f"M{a} {y}H{b}", "l", ' style="stroke-width:5"')
    f.text(34, 190, "_t_"); f.text(228, 190, "_t_′"); f.dot(122, y, "b", 4); f.dot(170, y, "b", 4)

with Fig("walks", 246) as f:
    P2 = [(0, 0), (.5, .5), (0, .5), (.5, 1), (.5, 0), (1, .5), (.5, .5), (1, 1)]
    P1 = [(0, 0), (.5, 1), (.5, 0), (1, 1)]
    for top, pts in ((8, P1), (132, P2)):
        s = 104
        f.box(76, top, s, s, "h", 0)
        q = [(76 + s * x, top + s * (1 - y)) for x, y in pts]
        curve(f, q, "l")
        for x, y in q: f.dot(x, y, "a", 3.4)

with Fig("quarters", 178) as f:
    s, x0, y0 = 160, 48, 9
    f.box(x0, y0, s, s, "h", 0)
    f.box(x0 + s / 2, y0 + s / 2, s / 2, s / 2, "wash", 0); f.box(x0 + s / 2, y0 + s / 2, s / 4, s / 4, "wash", 0)
    f.path(f"M{x0 + s / 2} {y0}V{y0 + s}M{x0} {y0 + s / 2}H{x0 + s}", "l")
    f.path(f"M{x0 + 3 * s / 4} {y0 + s / 2}V{y0 + s}M{x0 + s / 2} {y0 + 3 * s / 4}H{x0 + s}", "h")
    for x, y, t in ((.25, .25, "0 1"), (.75, .25, "1 1"), (.25, .75, "0 0")):
        f.text(x0 + s * x, y0 + s * y + 5, t)
    f.text(x0 + s * .625, y0 + s * .625 + 4, "1 0 0 1", size=10); f.text(x0 + s * .875, y0 + s * .625 + 4, "1 0 1 1", size=10)
    f.text(x0 + s * .625, y0 + s * .875 + 4, "1 0 0 0", size=10); f.text(x0 + s * .875, y0 + s * .875 + 4, "1 0 1 0", size=10)
