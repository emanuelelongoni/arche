"""Draw the figures of the readings on spaces in one piece. Every position that states something is computed.

    python3 tools/reading_figures_pieces.py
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


def ring(f, x, y, r, k="h"):
    f.raw(f'<circle class="{k}" fill="none" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def dashed(f, x, y, u, v, k="l"):
    f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", k, ' stroke-dasharray="3 4"')


def curve(f, pts, k="l"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k)


# ---------------------------------------------------------------- Can a space be painted so that nobody lives at a border?
reading("dev.top.connected.intervals.nobody-at-a-border")

# The fractions from 1 to 2 with small denominators, in two kinds.
with Fig("fractions", 92) as f:
    X = lambda t: 22 + 212 * (t - 1)
    root = math.sqrt(2)
    dashed(f, X(root), 14, X(root), 62, "h")
    for q in range(1, 9):
        for p in range(q, 2 * q + 1):
            if math.gcd(p, q) == 1:
                f.dot(X(p / q), 38, "a" if p * p < 2 * q * q else "c", 4 if q < 4 else 2.6)
    f.text(X(1), 80, "1"); f.text(X(2), 80, "2"); f.text(X(root), 80, "√2")

# T, its least upper bound s, the stretch of s, and an element t of T in it.
with Fig("reach", 104) as f:
    a, b, s, t, d = 20, 236, 148, 126, 38
    assert s - d < t < s
    f.line(a, 52, b, 52, "h")
    f.box(s - d, 38, 2 * d, 28, "wash", 14)
    f.line(a, 52, t, 52)
    f.dot(a, 52); f.dot(t, 52); f.dot(s, 52, "c", 5); f.dot(b, 52, "b")
    f.text(a, 90, "1"); f.text(t, 90, "_t_"); f.text(s, 90, "_s_"); f.text(b, 90, "2")
    f.text(s, 26, "the stretch of _s_", size=12)

with Fig("missing", 78) as f:
    a, b, c = 40, 216, 138
    f.line(a, 34, c - 6, 34); f.line(c + 6, 34, b, 34)
    f.dot(a, 34); f.dot(b, 34, "b"); ring(f, c, 34, 5, "l")
    f.text(a, 64, "_a_"); f.text(c, 64, "_c_"); f.text(b, 64, "_b_")

# A painting below, carried back.
with Fig("pull", 150) as f:
    xs, ys = [36, 82, 128, 174, 220], {0: 78, 1: 78, 2: 78, 3: 178, 4: 178}
    f.box(14, 12, 228, 40, "wash", 20); f.box(44, 100, 168, 40, "wash", 20)
    for i, x in enumerate(xs):
        k = "a" if i < 3 else "c"
        f.arrow(x, 32, ys[i], 120, 0, "h", cut=(8, 10))
        f.dot(x, 32, k)
    f.dot(78, 120, "a"); f.dot(178, 120, "c")

# The graph of |x|; behind 1 lie two points.
with Fig("fold", 140) as f:
    ox, oy, u = 128, 116, 56
    f.line(14, oy, 242, oy, "h"); f.line(ox, 134, ox, 8, "h")
    f.path(f"M{ox - 1.8 * u} {oy - 1.8 * u}L{ox} {oy}L{ox + 1.8 * u} {oy - 1.8 * u}", "l")
    dashed(f, ox - u, oy - u, ox + u, oy - u, "h")
    for s in (-1, 1):
        dashed(f, ox + s * u, oy - u, ox + s * u, oy, "h")
        f.dot(ox + s * u, oy, "a" if s < 0 else "c")
    f.dot(ox, oy - u, "b")
    f.text(ox - u, oy + 20, "−1"); f.text(ox + u, oy + 20, "1"); f.text(ox + 12, oy - u - 8, "1")


# ---------------------------------------------------------------- How many holes does it take to stop a walker?
reading("dev.top.connected.countable-holes.more-routes-than-holes")

with Fig("dust", 190) as f:
    u, ox, oy = 104, 40, 164
    P = lambda x, y: (ox + u * x, oy - u * y)
    f.line(14, oy, 246, oy, "h"); f.line(ox, 184, ox, 6, "h")
    vals = sorted({Q(p, q) for q in range(1, 6) for p in range(0, 2 * q) if Q(p, q) <= Q(8, 5)})
    for x in vals:
        for y in vals:
            if P(x, y)[1] > 6:
                f.dot(*P(x, y), "b", 1.7 if max(x.denominator, y.denominator) > 2 else 2.6)
    r = math.sqrt(2)
    f.line(*P(r, 0), *P(0, r))
    f.dot(*P(r, 0)); f.dot(*P(0, r))

with Fig("fan", 190) as f:
    p, q, mid = (28, 95), (228, 95), 128
    f.line(mid, 6, mid, 184, "h")
    for m in (14, 41, 68, 95, 122, 149, 176):
        f.path(f"M{p[0]} {p[1]}L{mid} {m}L{q[0]} {q[1]}", "l")
    f.dot(*p); f.dot(*q)
    f.text(p[0] - 14, 99, "_p_"); f.text(q[0] + 14, 99, "_q_"); f.text(mid + 14, 14, "_m_")

# Contours of a landscape: low at a, high at b, the line of height c between them, and routes across it.
with Fig("contour", 170) as f:
    a, b = (40, 85), (216, 85)
    for m in (18, 50, 85, 120, 152):
        f.path(f"M{a[0]} {a[1]}L128 {m}L{b[0]} {b[1]}", "h")
    f.path("M112 6C150 46 96 74 124 100C146 122 118 142 132 166", "l")
    f.dot(*a, "b"); f.dot(*b)
    f.text(a[0] - 14, 78, "100"); f.text(b[0] + 14, 78, "300"); f.text(128, 5 + 9, "")
    f.text(146, 162, "_c_")

with Fig("walls", 128) as f:
    for cx, kind in ((66, 0), (196, 1)):
        if kind == 0:
            ring(f, cx, 60, 36, "l")
        else:
            f.line(cx + 24, 24, cx + 24, 96)
        f.dot(cx, 60); f.text(cx - 12, 64, "_p_")
    f.text(66, 122, "stopped", size=12); f.text(200, 122, "not stopped", size=12)


# ---------------------------------------------------------------- Can a space be in one piece although one cannot walk across it?
reading("dev.top.connected.building.no-first-step")


def waves(f, x0, x1, X, Y, g=math.sin, n=900):
    """The curve (x, g(1/x)), with points spaced evenly in 1/x."""
    ts = [1 / x1 + (1 / x0 - 1 / x1) * i / n for i in range(n + 1)]
    curve(f, [(X(1 / t), Y(g(t))) for t in ts])


with Fig("curve", 150) as f:
    X, Y = (lambda x: 26 + 214 * x), (lambda y: 72 - 56 * y)
    x0 = .034
    f.raw(f'<rect class="wash" x="26" y="{n1(Y(1))}" width="{n1(X(x0) - 26)}" height="112"/>')
    waves(f, x0, 1, X, Y)
    f.path(f"M26 {n1(Y(1))}V{n1(Y(-1))}", "l", ' style="stroke-width:3.4"')
    f.text(26, 146, "0"); f.text(X(1), 146, "1")

# Height against time: y(s) with a strip of half width 1, and the two heights that must be reached.
with Fig("last", 150) as f:
    X, Y = (lambda t: 20 + 216 * t), (lambda y: 74 - 40 * y)
    s, b, ys = .42, .8, .35
    f.raw(f'<rect class="wash" x="{n1(X(s))}" y="{n1(Y(ys + 1))}" width="{n1(X(b) - X(s))}" height="80"/>')
    for v in (1, -1):
        dashed(f, 16, Y(v), 244, Y(v), "h"); f.text(8, Y(v) + 4, "1" if v == 1 else "−1", size=12)
    curve(f, [(X(t), Y(ys + .5 * math.sin(9 * (t - s)) * (s - t))) for t in [s * i / 60 for i in range(61)]])
    f.dot(X(s), Y(ys)); dashed(f, X(s), Y(ys), X(s), 134, "h"); dashed(f, X(b), Y(ys - 1), X(b), 134, "h")
    f.text(X(s), 147, "_s_"); f.text(X(b), 147, "_b_"); f.text(X(s) - 20, Y(ys) - 10, "_y_(_s_)")

with Fig("damped", 130) as f:
    X, Y = (lambda x: 20 + 640 * x), (lambda y: 65 - 170 * y)
    waves(f, .012, .35, X, lambda v: v, lambda t: Y(math.sin(t) / t), 1400)
    f.line(20, 65, 244, 65, "h"); f.dot(20, 65)

with Fig("slices", 146) as f:
    f.box(30, 14, 196, 104, "wash", 6)
    (x, y), (u, v) = (74, 92), (178, 40)
    f.line(30, y, 226, y, "h"); f.line(u, 14, u, 118, "h")
    f.line(x, y, u, y); f.line(u, y, u, v)
    f.dot(x, y); f.dot(u, v); f.dot(u, y, "c")
    f.text(x, y + 19, "(_x_, _y_)"); f.text(u + 4, v - 10, "(_x′_, _y′_)"); f.text(u + 26, y + 19, "(_x′_, _y_)")

with Fig("comb", 150) as f:
    X, Y = (lambda x: 26 + 206 * x), (lambda y: 122 - 100 * y)
    f.line(X(0), Y(0), X(1), Y(0))
    for n in range(1, 40):
        f.line(X(1 / n), Y(0), X(1 / n), Y(1), "l" if n < 9 else "h")
    f.dot(X(0), Y(1), "c"); f.text(X(0) - 14, Y(1) + 4, "_p_"); f.text(X(0), 142, "0"); f.text(X(1), 142, "1")


# ---------------------------------------------------------------- Is a space nothing but its pieces side by side?
reading("dev.top.connected.components.people-who-never-meet")

with Fig("dots", 76) as f:
    X = lambda t: 24 + 208 * t
    f.line(12, 32, 244, 32, "h")
    for n in range(1, 60):
        f.dot(X(1 / n), 32, "a", 4 if n < 6 else 2.4)
    f.dot(X(0), 32, "c", 5)
    for t, s in ((0, "0"), (1, "1"), (.5, "1/2"), (1 / 3, "1/3")):
        f.text(X(t), 62, s, size=12)

with Fig("good", 134) as f:
    f.path("M20 74C16 30 66 10 122 16C186 8 244 34 238 74C242 116 180 128 128 122C62 128 22 112 20 74Z", "wash")
    x, y, z = (54, 84), (180, 58), (196, 82)
    disc(f, 184, 68, 32, "wash"); ring(f, 184, 68, 32)
    f.path(f"M{x[0]} {x[1]}C92 40 110 112 {y[0]} {y[1]}", "l")
    f.path(f"M{y[0]} {y[1]}Q198 60 {z[0]} {z[1]}", "l", ' stroke-dasharray="3 4"')
    f.dot(*x); f.dot(*y); f.dot(*z, "c")
    f.text(x[0] - 12, x[1] + 5, "_x_"); f.text(y[0] - 6, y[1] - 8, "_y_"); f.text(z[0] + 4, z[1] + 17, "_z_")


# ---------------------------------------------------------------- Can countably many points hold together?
reading("dev.top.connected.golomb.what-colour-has-thirty")

# The numbers from 1 to 84 in rows of twelve: 7 + 10k, 4 + 15k and 30 + 7k.
with Fig("thirty", 176) as f:
    for n in range(1, 85):
        x, y = 18 + 20 * ((n - 1) % 12), 16 + 23 * ((n - 1) // 12)
        blue, red, row = n >= 7 and n % 10 == 7, n >= 4 and n % 15 == 4, n >= 30 and (n - 30) % 7 == 0
        if blue:
            f.box(x - 9, y - 9, 18, 18, "wash", 9)
        if red:
            ring(f, x, y, 9, "l")
        if row:
            f.path(f"M{x - 7} {y + 11.5}H{x + 7}", "l", ' style="stroke-width:2.4"')
        f.text(x, y + 3.6, str(n), size=10)

with Fig("gap", 150) as f:
    c, r = (128, 75), 50
    ring(f, *c, r, "h")
    f.dot(*c)
    f.text(c[0] - 12, c[1] + 5, "_x_"); f.text(c[0] + 16, c[1] - r - 8, "_c_")
    for i in range(26):
        t = i * 2.39996
        rad = 12 + (i * 0.6180339887 % 1) * 58
        if abs(rad - r) < 7:
            continue
        f.dot(c[0] + rad * math.cos(t), c[1] + rad * math.sin(t), "a" if rad < r else "c", 3.4)


# ---------------------------------------------------------------- What does a group gain from being in one piece?
reading("dev.top.connected.group.small-steps")

with Fig("cube", 176) as f:
    def P(x, y, z):
        return 128 + 52 * (y * .94 - x * .5), 88 - 52 * (z * .98 - x * .28 - y * .1)
    pts = {(x, y, z): P(x, y, z) for x in (-1, 1) for y in (-1, 1) for z in (-1, 1)}
    for p in pts:
        for i in range(3):
            q = tuple(-v if j == i else v for j, v in enumerate(p))
            if p < q:
                hidden = (-1, -1, -1) in (p, q)
                (dashed if hidden else lambda *a: f.line(*a))(*((f,) if hidden else ()), *pts[p], *pts[q], *(("h",) if hidden else ()))
    for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        a, b = P(*(1.45 * t for t in v)), P(*(-1.45 * t for t in v))
        f.line(*a, *b, "h")
        for s in (1, -1):
            f.dot(*P(*(s * t for t in v)), "b", 3.6)

with Fig("cosets", 92) as f:
    for i, name in enumerate(("_H_", "_gH_", "_g′H_")):
        f.box(14 + 78 * i, 12, 70, 50, "wash", 22)
        f.text(49 + 78 * i, 84, name)
    f.dot(49, 37); f.text(62, 42, "1")

with Fig("o2", 156) as f:
    r = 44
    for cx, k in ((66, 0), (190, 1)):
        ring(f, cx, 62, r, "l")
    for d, s in ((0, "0°"), (120, "120°"), (240, "240°")):
        t = math.radians(d)
        x, y = 66 + r * math.cos(t), 62 - r * math.sin(t)
        f.dot(x, y)
        if d:
            f.text(x - 14, y + (-8 if d == 120 else 18), s, size=12)
    f.text(66 + r - 14, 66, "0°", size=12)
    x, y = 66 + r * math.cos(math.radians(120)), 62 - r * math.sin(math.radians(120))
    f.arrow(x, y, x, 124 - y, -16, "h", cut=(8, 8)); f.arrow(x, 124 - y, x, y, -16, "h", cut=(8, 8))
    f.text(66, 146, "rotations"); f.text(190, 146, "reflections")
