"""Draw the figures of the readings on spaces of maps. Every position that states something is computed.

    python3 tools/reading_figures_maps.py
"""
import math

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1
STEPS = 120


def graph(f, X, Y, g, a, b, k="l", n=STEPS):
    curve(f, [(X(a + (b - a) * i / n), Y(g(a + (b - a) * i / n))) for i in range(n + 1)], k)


# ---------------------------------------------------------------- What does it mean that a picture changes continuously?
reading("dev.top.mapping.compact-films.bright-ridge")

# Places to the right, times upwards. The brightness 2tx/(t² + x²) is at least b between the rays with the slopes (1 ± √(1 − b²))/b.
with Fig("square", 232) as f:
    s, x0, y0 = 188, 38, 198
    P = lambda x, t: (x0 + s * x, y0 - s * t)
    for b in (.35, .6, .85):
        m = (1 - math.sqrt(1 - b * b)) / b
        a, c, d, o = P(1, m), P(1, 1), P(m, 1), P(0, 0)
        f.path("M" + "L".join(f"{n1(u)} {n1(v)}" for u, v in (o, a, c, d)) + "Z", "wash", ' fill-opacity="0.45"')
    f.box(x0, y0 - s, s, s, "h", 0)
    f.line(*P(0, 0), *P(1, 1))
    f.line(*P(0, .55), *P(1, .55), "h"); f.line(*P(.55, 0), *P(.55, 1), "h")
    f.dot(*P(.55, .55), "a")
    f.text(x0 + s, 218, "_x_"); f.text(22, y0 - s + 10, "_t_"); f.text(x0, 218, "0"); f.text(22, y0, "0")

# Rectangles (places) × (times from 0) that cover the lower edge, and the height of the lowest.
with Fig("tube", 150) as f:
    X, y0 = lambda x: 18 + 220 * x, 122
    for a, b, h in ((0, .3, 66), (.22, .5, 92), (.42, .78, 40), (.7, 1, 74)):
        f.box(X(a), y0 - h, X(b) - X(a), h, "wash", 0); f.box(X(a), y0 - h, X(b) - X(a), h, "h", 0)
    f.path(f"M{n1(X(0))} {y0}H{n1(X(1))}", "l", ' style="stroke-width:3"')
    dashed(f, X(0), y0 - 40, X(1), y0 - 40)
    f.text(X(0), 142, "0"); f.text(X(1), 142, "1")

# ---------------------------------------------------------------- Is there one right way to say that maps are close?
reading("dev.top.mapping.wishes.turning-line")

with Fig("row", 214) as f:
    for i, (t, u) in enumerate((("few places", "a flash passes"), ("compact sets", "exactly the films"), ("everywhere", "the line is stopped"), ("all sets open", "the line is stopped"))):
        y = 28 + 50 * i
        f.box(16, y - 18, 224, 38, "wash" if i == 1 else "h", 8)
        f.text(28, y + 5, t, "start", 13); f.text(230, y + 5, u, "end", 12)
        if i: f.line(128, y - 30, 128, y - 20, "h")

with Fig("inside", 170) as f:
    f.path("M30 96C22 40 70 8 134 10C206 12 240 52 232 98C224 146 176 164 124 162C66 160 36 142 30 96Z", "h")
    disc(f, 124, 90, 46); ring(f, 124, 90, 46, "l")
    f.dot(124, 90); f.text(112, 95, "_x_", "end"); f.text(124, 72, "_V_"); f.text(182, 62, "_K_", "start"); f.text(62, 52, "_O_")

# ---------------------------------------------------------------- Can one always say when functions are close?
reading("dev.top.mapping.locally-compact.tents-over-holes")

with Fig("tents", 158) as f:
    X, Y, r = lambda x: 18 + 220 * (x + .1) / 2.9, lambda y: 126 - 50 * y, math.sqrt(2)
    f.line(X(-.1), Y(0), X(2.8), Y(0), "h")
    for n in (2, 4, 9):
        f.path(f"M{n1(X(r - 2 / n))} {n1(Y(0))}L{n1(X(r))} {n1(Y(2))}L{n1(X(r + 2 / n))} {n1(Y(0))}", "l")
    f.raw(f'<circle class="h" fill="none" cx="{n1(X(r))}" cy="{n1(Y(0))}" r="4"/>')
    for v, t in ((0, "0"), (1, "1"), (2, "2")): f.dot(X(v), Y(0), "a", 3.4); f.text(X(v), 148, t)
    f.text(X(r), 148, "√2")

# ---------------------------------------------------------------- When must some functions of a sequence crowd together?
reading("dev.top.mapping.ascoli.notes-in-a-grid")

with Fig("three", 172) as f:
    X, Y = lambda x: 18 + 220 * x, lambda y: 146 - 200 * y
    F, G = (lambda x: .34 + .2 * math.sin(3.2 * x)), (lambda x: .2 + .17 * math.sin(3.4 * x + .3))
    graph(f, X, Y, F, 0, 1, "h"); graph(f, X, Y, G, 0, 1, "h")
    p, x = .45, .68
    graph(f, X, Y, F, p, x); graph(f, X, Y, G, p, x); f.line(X(p), Y(F(p)), X(p), Y(G(p)))
    f.line(X(0), Y(0), X(1), Y(0), "h")
    for u, t in ((p, "_p_"), (x, "_x_")):
        dashed(f, X(u), Y(G(u)), X(u), Y(0), "h"); f.text(X(u), 166, t)
    f.dot(X(x), Y(F(x))); f.dot(X(x), Y(G(x)))
    f.text(X(.93), Y(F(.93)) - 10, "_f_"); f.text(X(.93), Y(G(.93)) - 10, "_g_")

# ---------------------------------------------------------------- What are attempts worth that do not settle?
reading("dev.top.mapping.attempts.two-buckets")

with Fig("fan", 208) as f:
    X, Y = lambda t: 22 + 208 * t, lambda x: 182 - 118 * x
    f.line(X(0), Y(0), X(1), Y(0), "h"); f.line(X(0), Y(0), X(0), Y(1.45), "h")
    f.path("M" + "L".join(f"{n1(X(i / 60))} {n1(Y((i / 60) ** 2))}" for i in range(61)) + f"L{n1(X(1))} {n1(Y(0))}Z", "wash")
    for c in (0, .25, .5, .75):
        graph(f, X, Y, lambda t: max(0, t - c) ** 2, c, 1)
    f.line(X(0), Y(0), X(1), Y(0))
    for k in (6, 12):
        curve(f, [(X(i / 60), Y((i / 60 + 1 / k) ** 2)) for i in range(61)], "h")
    f.text(X(0), 202, "0"); f.text(X(1), 202, "1")

# x' = x(t − d), x = 1 up to the time d. Solved in steps by the integral, on a grid that contains d.
with Fig("delay", 208) as f:
    X, Y, N = lambda t: 22 + 208 * t, lambda x: 182 - 62 * (x - .2), 1600
    f.line(X(0), 182, X(1), 182, "h")
    for d in (2, 4, 8):
        lag, xs = N // d, [1.0]
        for i in range(N):
            xs.append(xs[-1] + (0 if i < lag else (xs[i - lag] + xs[i - lag + 1]) / 2 / N))
        # The exact value for the delay 1/2 at the time 1 is 1 + 1/2.
        assert d != 2 or abs(xs[-1] - 1.5) < 1e-3
        curve(f, [(X(i / N), Y(xs[i])) for i in range(0, N + 1, 20)], "h")
    f.path("M" + "L".join(f"{n1(X(i / 60))} {n1(Y(math.exp(i / 60)))}" for i in range(61)), "l", ' style="stroke-width:3"')
    f.dot(X(0), Y(1)); f.text(X(0), 202, "0"); f.text(X(1), 202, "1")

# ---------------------------------------------------------------- Can the symmetries of a compact space run away?
reading("dev.top.mapping.isometry-group.forty-four-turns")

with Fig("marks", 232) as f:
    cx, cy, r = 128, 116, 84
    ring(f, cx, cy, r, "h")
    at = lambda n, q: (cx + q * math.cos(n), cy - q * math.sin(n))
    for n in range(1, 44):
        f.line(*at(n, r - 5), *at(n, r + 5), "h")
    f.line(*at(0, r - 12), *at(0, r + 12)); f.line(*at(44, r - 12), *at(44, r + 12))
    f.text(at(0, r)[0] + 18, cy + 18, "0", "start"); f.text(at(0, r)[0] + 16, cy - 10, "44", "start")
    for n in (1, 2, 3): f.text(at(n, r + 20)[0], at(n, r + 20)[1] + 5, str(n), size=13)

# ---------------------------------------------------------------- How many maps are there, if one may deform them?
reading("dev.top.mapping.never-opposite.cord-over-a-pond")

with Fig("slide", 208) as f:
    cx, cy, r, a, b = 128, 104, 84, math.radians(25), math.radians(125)
    ring(f, cx, cy, r, "h"); disc(f, cx, cy, r)
    at = lambda t: (cx + r * math.cos(t), cy - r * math.sin(t))
    f.line(*at(a), *at(b), "h"); curve(f, [at(a + (b - a) * i / 40) for i in range(41)])
    f.dot(cx, cy, "c", 2.6); f.dot(*at(a)); f.dot(*at(b), "b")
    for q in (.25, .5, .75): f.dot(*at(a + (b - a) * q), "a", 2.8)

with Fig("islands", 168) as f:
    for x, y, u, v, t in ((62, 54, 44, 30, "0"), (184, 46, 46, 28, "1"), (74, 126, 42, 26, "2"), (190, 122, 40, 30, "−1")):
        f.raw(f'<ellipse class="wash" cx="{x}" cy="{y}" rx="{u}" ry="{v}"/>')
        f.dot(x - 12, y); f.text(x + 8, y + 5, t)

# ---------------------------------------------------------------- May one glue first and move afterwards?
reading("dev.top.mapping.glue-and-move.one-nail")

# Loops at one nail. In the coordinates (u across, v along) a loop is u = w sin 2a, v = l sin a, for 0 <= a <= pi.
with Fig("nail", 196) as f:
    cx, cy = 128, 40
    for i, turn in enumerate((-64, -32, 0, 32, 64)):
        a0 = math.radians(turn)
        def at(a, w=17, l=128 - 6 * abs(i - 2)):
            u, v = w * math.sin(2 * a), l * math.sin(a)
            return cx + u * math.cos(a0) + v * math.sin(a0), cy - u * math.sin(a0) + v * math.cos(a0)
        curve(f, [at(math.pi * k / 80) for k in range(81)], "h")
        end = .34 - .05 * i
        for lo, hi in ((0, end), (math.pi - end, math.pi)):
            curve(f, [at(lo + (hi - lo) * k / 12) for k in range(13)])
    f.dot(cx, cy); f.text(cx, 24, "_p_")

# Places to the right, moments upwards.
with Fig("sides", 200) as f:
    X, Yt = lambda x: 40 + 96 * x, lambda t: 168 - 136 * t
    f.box(X(0), Yt(1), 192, 136, "wash", 0)
    for n in (0, 1, 2): f.line(X(n), Yt(0), X(n), Yt(1)); f.text(X(n), 188, str(n))
    f.line(X(0), Yt(.6), X(2), Yt(.6), "h"); f.line(X(.4), Yt(0), X(.4), Yt(1), "h")
    f.text(X(.4), 188, "_x_"); f.text(24, Yt(.6) + 5, "_t_"); f.dot(X(.4), Yt(.6), "a")

with Fig("spokes", 200) as f:
    cx, cy = 128, 100
    for k in range(1, 40):
        a = math.pi / 2 - 2 * math.pi * (1 - 1 / k) 
        f.line(cx, cy, cx + 88 * math.cos(a), cy - 88 * math.sin(a), "l" if k < 9 else "h")
        if k < 9: f.dot(cx + 88 * math.cos(a), cy - 88 * math.sin(a), "a", 3)
    f.dot(cx, cy)
