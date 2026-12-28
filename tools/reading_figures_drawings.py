"""Draw the figures of the reading on drawings on surfaces. Every position that states something is computed.

    python3 tools/reading_figures_drawings.py
"""
import math

import drill_figures as df
from reading_figures_topology import disc, reading, ring

Fig, n1 = df.Fig, df.n1


def through(f, pts, k="l"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k)


def field(f, pts, k="wash"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


reading("dev.top.drawings.common-net.two-mapmakers")

# Three discs that overlap. Each rim is a closed line; the crossings are found, not placed.
with Fig("covers", 184) as f:
    rims = []
    for cx, cy, r, bend, lobes, turn in ((92, 74, 58, .0, 3, 0), (166, 80, 56, .07, 3, .6), (126, 122, 52, .08, 2, .3)):
        rims.append([(cx + r * (1 + bend * math.cos(lobes * a + turn)) * math.cos(a), cy + r * (1 + bend * math.cos(lobes * a + turn)) * math.sin(a))
                     for a in (2 * math.pi * i / 180 for i in range(180))])
    for rim in rims:
        field(f, rim)
    for i, rim in enumerate(rims):
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in rim) + "Z", "l")
    for i in range(3):
        for j in range(i):
            for a in range(180):
                for b in range(180):
                    p, q, u, v = rims[i][a - 1], rims[i][a], rims[j][b - 1], rims[j][b]
                    d = (q[0] - p[0]) * (v[1] - u[1]) - (q[1] - p[1]) * (v[0] - u[0])
                    if d:
                        s = ((u[0] - p[0]) * (v[1] - u[1]) - (u[1] - p[1]) * (v[0] - u[0])) / d
                        t = ((u[0] - p[0]) * (q[1] - p[1]) - (u[1] - p[1]) * (q[0] - p[0])) / d
                        if 0 <= s < 1 and 0 <= t < 1:
                            f.dot(p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1]), "a", 3.6)

# A disc with two rims running through it, one of which turns back. Vertical lines at all special places.
with Fig("strips", 330, 640) as f:
    c, R = (166, 165), 154
    X, Y = (lambda x: c[0] + R * x), (lambda y: c[1] - R * y)
    top, low = (lambda x: math.sqrt(max(0, 1 - x * x))), (lambda x: -math.sqrt(max(0, 1 - x * x)))
    wave = lambda x: .28 * math.sin(2.6 * x + .4) + .12
    # The second rim is x = .42 - 1.5 (y + .1)^2 and turns back at (.42, -.1).
    tip, mid, wide = .42, -.1, 1.5
    up, down = (lambda x: mid + math.sqrt(max(0, (tip - x) / wide))), (lambda x: mid - math.sqrt(max(0, (tip - x) / wide)))

    def zero(g, a, b):
        for _ in range(60):
            m = (a + b) / 2
            a, b = (m, b) if (g(m) > 0) == (g(a) > 0) else (a, m)
        return (a + b) / 2
    left, right = zero(lambda x: wave(x) - low(x), -1, -.5) if wave(-1) < 0 else -1, zero(lambda x: top(x) - wave(x), .5, 1)
    u_end, d_end = zero(lambda x: top(x) - up(x), -.99, .3), zero(lambda x: down(x) - low(x), -.99, .3)
    meet = zero(lambda x: up(x) - wave(x), -.5, tip)
    marks = sorted([-1, left, u_end, d_end, meet, tip, right, 1])
    n = 0
    for a, b in zip(marks, marks[1:]):
        if b - a < 1e-6:
            continue
        m = (a + b) / 2
        lines = [low, top] + ([wave] if left < m < right else []) + ([up] if u_end < m < tip else []) + ([down] if d_end < m < tip else [])
        lines.sort(key=lambda g: g(m))
        xs = [a + (b - a) * i / 40 for i in range(41)]
        for i, (g, h) in enumerate(zip(lines, lines[1:])):
            if (i + n) % 2 == 0:
                field(f, [(X(x), Y(g(x))) for x in xs] + [(X(x), Y(h(x))) for x in reversed(xs)])
        n += 1
        f.line(X(b), Y(low(b)), X(b), Y(top(b)), "h")
    grid = lambda a, b: [a + (b - a) * i / 160 for i in range(161)]
    dense = lambda a, b: [(a + b) / 2 - (b - a) / 2 * math.cos(math.pi * i / 160) for i in range(161)]
    through(f, [(X(x), Y(top(x))) for x in dense(-1, 1)]); through(f, [(X(x), Y(low(x))) for x in dense(-1, 1)])
    through(f, [(X(x), Y(wave(x))) for x in grid(left, right)])
    y0, y1 = down(d_end), up(u_end)
    through(f, [(X(tip - wide * (y - mid) ** 2), Y(y)) for y in grid(y0, y1)])
    for x, y in ((left, wave(left)), (right, wave(right)), (u_end, up(u_end)), (d_end, down(d_end)), (meet, wave(meet)), (tip, mid), (-1, 0), (1, 0)):
        f.dot(X(x), Y(y), "a", 4)
    # One strip by itself, between the crossing and the place where the second rim turns back, drawn larger.
    a, b = d_end, meet
    big = lambda x, y: (420 + 170 * (x - a) / (b - a), 226 - 150 * y - 72)
    xs = [a + (b - a) * i / 40 for i in range(41)]
    lower, upper = [big(x, down(x)) for x in xs], [big(x, wave(x)) for x in xs]
    field(f, lower + upper[::-1])
    for x in (a, b):
        f.line(big(x, 0)[0], 44, big(x, 0)[0], 300, "h")
    through(f, lower); through(f, upper)
    for q in (lower[0], lower[-1], upper[0], upper[-1]):
        f.dot(*q, "a", 4)
    f.text(big(a, 0)[0], 320, "_x_ = _a_"); f.text(big(b, 0)[0], 320, "_x_ = _b_")
    f.text(upper[20][0], upper[20][1] - 26, "upper graph"); f.text(lower[24][0] + 6, lower[24][1] + 26, "lower graph")

# The three steps on a square of paper. New things are green.
with Fig("moves", 100) as f:
    for i in range(3):
        x, y, s = 12 + 84 * i, 14, 62
        field(f, [(x, y), (x + s, y), (x + s, y + s), (x, y + s)])
        f.path(f"M{x} {y}h{s}v{s}h{-s}Z", "l")
        if i == 1:
            f.line(x, y + s, x + 34, y + 26, "x"); f.dot(x + 34, y + 26, "b")
        if i == 2:
            f.line(x, y + s, x + s, y, "x")
        for p in ((x, y), (x + s, y), (x + s, y + s), (x, y + s)):
            f.dot(*p, "a", 3.6)
        if i == 0:
            f.dot(x + s / 2, y, "b")
        f.text(x + s / 2, 96, ("_V_ + 1, _E_ + 1", "_V_ + 1, _E_ + 1", "_E_ + 1, _F_ + 1")[i], size=11)

# Two nets, and their crossings.
with Fig("overlay", 176) as f:
    A = [(20, 30), (108, 14), (222, 40), (40, 140), (138, 104), (236, 150)]
    AE = [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (3, 4), (4, 5), (0, 4), (2, 4)]
    B = [(70, 88), (182, 90), (88, 158), (190, 160), (146, 42)]
    BE = [(0, 4), (4, 1), (0, 2), (1, 3), (2, 3), (0, 3)]
    for a, b in AE:
        f.line(*A[a], *A[b], "l")
    for a, b in BE:
        f.line(*B[a], *B[b], "x")
    for a, b in AE:
        for c, d in BE:
            p, q, u, v = A[a], A[b], B[c], B[d]
            e = (q[0] - p[0]) * (v[1] - u[1]) - (q[1] - p[1]) * (v[0] - u[0])
            s = ((u[0] - p[0]) * (v[1] - u[1]) - (u[1] - p[1]) * (v[0] - u[0])) / e
            t = ((u[0] - p[0]) * (q[1] - p[1]) - (u[1] - p[1]) * (q[0] - p[0])) / e
            if 0 < s < 1 and 0 < t < 1:
                ring(f, p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1]), 5.5)
    for p in A:
        f.dot(*p, "a")
    for p in B:
        f.dot(*p, "b")

# One line between two faces, with the two arrows at a point of it and the two ways around.
with Fig("edge", 180) as f:
    field(f, [(128, 12), (22, 36), (22, 144), (128, 168)]); field(f, [(128, 12), (234, 36), (234, 144), (128, 168)], "wash")
    f.path("M128 12L22 36V144L128 168L234 144V36Z", "h")
    f.line(128, 12, 128, 168)
    f.arrow(119, 132, 119, 48, cut=(0, 0)); f.arrow(137, 48, 137, 132, cut=(0, 0))
    p = (128, 90)
    for s, k, name in ((38, "l", "_w_"), (74, "x", "_v_")):
        t = math.radians(s)
        q = (p[0] + 62 * math.cos(t), p[1] - 62 * math.sin(t))
        f.arrow(*p, *q, cut=(0, 0), k=k, head=5)
        f.text(q[0] + 11 * math.cos(t), q[1] - 11 * math.sin(t) + 4.5, name)
    f.dot(*p, "a", 3.6)
    f.dot(128, 12); f.dot(128, 168)

# A tyre that stands: one pit, two passes, one peak.
with Fig("tyre", 206) as f:
    f.path("M128 14C196 14 208 60 208 103S196 192 128 192S48 146 48 103S60 14 128 14Z", "wash")
    f.path("M128 14C196 14 208 60 208 103S196 192 128 192S48 146 48 103S60 14 128 14Z", "l")
    f.path("M128 66C146 66 150 84 150 103S146 140 128 140S106 122 106 103S110 66 128 66Z", "c")
    for y, name, k in ((14, "peak", "a"), (66, "pass", "b"), (140, "pass", "b"), (192, "pit", "a")):
        f.dot(128, y, k)
        f.text(140, y + (-8 if y == 66 else 15 if y in (14, 140) else -8), name, "start", 12)
