"""Draw the figures of the readings on continuous functions on a space (inquiry functions-enough).

Every point is computed, and what a caption says is checked where it can be. Run `python3 tools/reading_figures_functions.py`.
"""
import math

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1

# ---------------------------------------------------------------- How is a function made from open sets only?
reading("dev.top.functions.normal-tests.contour-lines")


def island(cx, cy, r, k):
    """A closed line around (cx, cy). Lines with a smaller r lie inside: the radius is r times a fixed function of the angle."""
    w = [i * math.tau / 72 for i in range(73)]
    return [(cx + r * k * (1 + .13 * math.cos(2 * t) + .09 * math.sin(3 * t)) * math.cos(t), cy + r * (1 + .13 * math.cos(2 * t) + .09 * math.sin(3 * t)) * math.sin(t)) for t in w]


with Fig("contours", 176) as f:
    cx, cy = 128, 90
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in island(cx, cy, 13, 1.35)) + "Z", "wash")
    for r, k in ((70, "a"), (55, "h"), (41, "h"), (27, "h"), (13, "a")):
        curve(f, island(cx, cy, r, 1.35), "l" if k == "a" else "h")
    f.dot(62, 91, "b", 4)
    f.text(228, 26, "0"); f.text(cx, cy + 5, "1")

with Fig("cliff", 132) as f:
    f.path("M14 104H112", "l", ' style="stroke-width:3"'); f.path("M112 22H242", "l", ' style="stroke-width:3"')
    f.dot(112, 104, "c", 5); f.dot(112, 22, "a", 5); dashed(f, 112, 98, 112, 28)
    f.text(112, 127, "0"); f.text(20, 26, "1", "start"); f.text(20, 97, "0", "start")

with Fig("steps", 120) as f:
    X = lambda r: 24 + 208 * r
    f.line(12, 40, 244, 40, "h")
    for r, t in ((.2, "_t_"), (.42, "_r_"), (.62, "_s_"), (.86, "_f_(_x_)")):
        f.path(f"M{n1(X(r))} 32v16", "l"); f.text(X(r), 70, t)
    f.path(f"M{n1(X(.42))} 90H{n1(X(.62))}m-7 -5l7 5l-7 5", "l")
    f.text(X(.52), 112, "closure of _U_(_r_) in _U_(_s_)", size=12)

# ---------------------------------------------------------------- What do all functions together know about a space?
reading("dev.top.metrisation.completely-regular.all-the-values")

with Fig("punched", 78) as f:
    X = lambda t: 128 + 190 * t
    f.line(8, 34, 248, 34, "h"); f.line(X(-.55), 34, X(.55), 34)
    for n in range(2, 60):
        x = X(1 / n)
        if n < 16:
            f.dot(x, 34, "c", max(1.6, 4.4 - .25 * n))
    f.dot(X(-.55), 34, "c", 4.4); f.dot(X(.55), 34, "c", 4.4); f.dot(X(0), 34, "a", 4)
    f.text(X(0), 64, "0"); f.text(X(1 / 2) - 4, 64, "½"); f.text(X(1 / 3), 64, "⅓")

with Fig("ends", 150) as f:
    ring(f, 176, 76, 50); f.line(18, 24, 18, 128)
    f.dot(18, 128, "a", 5); f.dot(18, 24, "c", 5)
    w = [i * math.tau / 90 for i in range(90)]
    curve(f, [(176 + 50 * math.cos(t), 76 - 50 * math.sin(t)) for t in w if math.pi <= t], "l")
    f.line(18, 76, 18, 29, "l"); f.dot(226, 76, "a", 5); f.dot(18, 76, "b", 4); f.dot(126, 76, "b", 4)
    f.path("M50 76H102m-7 -5l7 5l-7 5", "l")
    f.text(32, 133, "0"); f.text(36, 29, "2_π_"); f.text(240, 72, "0")

with Fig("ladder", 196) as f:
    for i, (t, u) in enumerate((("disjoint open sets", "for two points"), ("a function", "for two points"), ("a function", "for a point and a closed set"), ("a function", "for two closed sets"))):
        y = 158 - 46 * i
        f.box(16 + 14 * i, y, 226 - 14 * i, 34, "wash", 6)
        f.text(129 + 7 * i, y + 15, t, size=13); f.text(129 + 7 * i, y + 29, u, size=11)

# ---------------------------------------------------------------- When does a topology come from a distance?
reading("dev.top.functions.countable-distance.half-of-the-half")

with Fig("dials", 104) as f:
    x = 44
    for n, turn in enumerate((.12, .7, .4, .55, .2, .8)):
        r = 38 / 2 ** (n * .62)
        ring(f, x, 52, r, "l")
        f.line(x, 52, x + r * .86 * math.sin(math.tau * turn), 52 - r * .86 * math.cos(math.tau * turn), "l" if n < 3 else "h")
        x += r + 38 / 2 ** ((n + 1) * .62) + 7
    f.dot(x, 52, "a", 1.2); f.dot(x + 7, 52, "a", 1.2)

with Fig("places", 132) as f:
    f.line(10, 100, 246, 100)
    rows = ((28, (70, 150)), (52, (44, 118, 196)), (76, (92, 171, 222)))
    for (y, xs), lab in zip(rows, ("1", "½", "⅓")):
        f.text(14, y + 4, lab)
        for x in xs:
            dashed(f, x, y + 5, x, 96, "h"); f.dot(x, y, "a", 3.4); f.dot(x, 100, "a", 3.4)
    f.dot(132, 100, "c", 5); f.text(132, 124, "a place that does not matter", size=12)

# ---------------------------------------------------------------- When does a function extend?
reading("dev.top.compact.tietze.two-thirds")

with Fig("spiral", 180) as f:
    cx, cy = 128, 90
    ring(f, cx, cy, 46, "l")
    curve(f, [(cx + (46 + 36 * math.exp(-t / 9)) * math.cos(t), cy - (46 + 36 * math.exp(-t / 9)) * math.sin(t)) for t in [i * math.tau / 60 for i in range(0, 60 * 6)]], "h")

with Fig("thirds", 150) as f:
    Y = lambda v: 74 - 56 * v
    X = lambda t: 30 + 208 * t
    h = lambda t: math.sin(math.tau * t * .95 + .5) * .97
    for v, s in ((1, "_c_"), (1 / 3, "_c_/3"), (-1 / 3, "−_c_/3"), (-1, "−_c_")):
        f.line(34, Y(v), 246, Y(v), "h"); f.text(30, Y(v) + 4, s, "end", 11)
    ts = [i / 100 for i in range(101)]
    curve(f, [(X(t) + 8, Y(h(t))) for t in ts], "l")
    g = [max(-1 / 3, min(1 / 3, h(t))) for t in ts]
    assert max(abs(a - h(t)) for a, t in zip(g, ts)) <= 2 / 3
    f.path("M" + "L".join(f"{n1(X(t) + 8)} {n1(Y(v))}" for t, v in zip(ts, g)), "l", ' style="stroke-width:3.4" stroke-dasharray="6 4"')

# ---------------------------------------------------------------- When do local choices give one choice for the whole space?
reading("dev.top.functions.partition.hats")

with Fig("corridor", 140) as f:
    floor = [(0, 40, 14), (40, 92, 34), (92, 150, 52), (150, 200, 26), (200, 232, 14)]
    roof = [(0, 62, 68), (62, 120, 84), (120, 176, 92), (176, 232, 58)]
    P = [(0, 38), (40, 48), (62, 59), (92, 68), (120, 70), (150, 66), (176, 48), (200, 42), (232, 38)]

    def head(x):
        for (a, u), (b, v) in zip(P, P[1:]):
            if a <= x <= b:
                t = (x - a) / (b - a); t = t * t * (3 - 2 * t)
                return u + (v - u) * t
    for x in range(233):
        g = max(h for a, b, h in floor if a <= x <= b); r = min(h for a, b, h in roof if a <= x <= b)
        assert g + 3 < head(x) < r - 3, x
    for a, b, h in floor:
        f.box(12 + a, 122 - h, b - a, h, "wash", 0); f.line(12 + a, 122 - h, 12 + b, 122 - h)
    for a, b, h in roof:
        f.line(12 + a, 122 - h, 12 + b, 122 - h)
    f.path("M" + "L".join(f"{12 + x} {n1(122 - head(x))}" for x in range(0, 233, 4)), "l", ' stroke-dasharray="4 4"')
    f.dot(12 + 104, 122 - head(104), "a", 5)

# ---------------------------------------------------------------- Can every compact space be found again in its ring of functions?
reading("dev.top.functions.ring-knows-space.eight-solutions")

with Fig("pieces", 118) as f:
    ring(f, 46, 46, 28, "l"); f.dot(128, 46, "c", 6); disc(f, 208, 46, 28); ring(f, 208, 46, 28, "l")
    for x, v in ((46, "1"), (128, "0"), (208, "1")):
        f.text(x, 104, v)

with Fig("join", 150) as f:
    f.line(58, 16, 58, 134, "h"); f.line(58, 34, 58, 92, "l"); f.dot(58, 34, "c", 4.4); f.dot(58, 92, "c", 4.4)
    f.dot(58, 92, "a", 4.4); f.text(36, 66, "_A_"); f.text(38, 97, "_x_")
    f.box(150, 26, 96, 104, "wash", 10); f.box(172, 40, 52, 48, "l", 8)
    f.text(198, 69, "∩ _M_ₐ"); f.text(198, 114, "_M_ₓ")
    f.path("M76 62H140m-7 -5l7 5l-7 5", "h"); f.path("M76 92Q110 108 140 110m-8 -4l8 4l-7 5", "h")
