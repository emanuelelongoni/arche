"""Draw the figures for the pages on topology and analysis in library/pages.

    python3 tools/page_figures_topology.py

They stand beside the figures of the drills, in library/drills/figures, and are drawn with the same pen
(tools/drill_figures.py). Curves, and the sets that a caption speaks of, are computed here.
"""
import math

from drill_figures import Fig, n1


def curve(f, points, k="l", more=""):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in points), k, more)


THICK = ' style="stroke-width:4"'

# Two taps: position across, temperature up. The band is 37 to 40 degrees.
with Fig("taps", 158) as f:
    up = lambda t: 124 - (t - 10) * 2.6          # degrees to height
    good = lambda p: 12 + 40 / (1 + math.exp(-7 * (p - .5)))
    hotel = lambda p: 14 + 6 * p if p < .5 else 38 + 9 * (p - .5)
    for x0, tap in ((14, good), (142, hotel)):
        at = lambda p: x0 + 100 * p
        f.box(x0, up(40), 100, up(37) - up(40), r=0)
        f.line(x0, 128, x0 + 100, 128, "h"); f.line(x0, 14, x0, 128, "h")
        ps = [i / 200 for i in range(201)]
        parts = [ps] if tap is good else [[p for p in ps if p < .5], [p for p in ps if p >= .5]]
        for part in parts:
            curve(f, [(at(p), up(tap(p))) for p in part])
        right = [p for p in ps if 37 < tap(p) < 40]
        f.path(f"M{n1(at(right[0]))} 128L{n1(at(right[-1]))} 128", "l", THICK)
    f.dot(192, up(17), "c", 3.4); f.dot(192, up(38), "a", 3.4)
    f.text(64, 150, "a good tap", size=13); f.text(192, 150, "an old hotel", size=13)

# The plane points with xy > 1, and the numbers greater than 1.
with Fig("above-one", 150) as f:
    s, cx, cy = 18, 78, 72
    for sign in (1, -1):
        edge = [(cx + sign * s * 3.6 * 12.96 ** (i / 60 - 1), cy - sign * s / (3.6 * 12.96 ** (i / 60 - 1))) for i in range(61)]
        corner = (cx + sign * s * 3.6, cy - sign * s * 3.6)
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in edge) + f"L{n1(corner[0])} {n1(corner[1])}L{n1(edge[0][0])} {n1(corner[1])}Z", "wash")
        curve(f, edge, "h", ' stroke-dasharray="3 4"')
    f.line(cx - 66, cy, cx + 66, cy, "h"); f.line(cx, cy - 66, cx, cy + 66, "h")
    f.arrow(150, 72, 206, 72, -16)
    f.text(178, 54, "_xy_")
    f.line(222, 138, 222, 6, "h")
    f.path("M222 53L222 6", "l", THICK); f.dot(222, 54, "c", 3.4)
    f.text(236, 59, "1"); f.dot(222, 90, "a", 2.4); f.text(236, 95, "0")

# Two tolerances, a point in both, and a set that contains what they share.
with Fig("tolerances", 132) as f:
    f.box(84, 26, 88, 82, r=36)
    f.raw('<ellipse class="l" fill="none" cx="88" cy="68" rx="66" ry="30"/>')
    f.raw('<ellipse class="l" fill="none" cx="168" cy="68" rx="66" ry="30"/>')
    f.dot(128, 70)
    f.text(128, 60, "_x_"); f.text(128, 124, "_U_")

# The day of the lighthouse: endless shifts before midnight, and two that cover midnight too.
with Fig("guards", 176) as f:
    left, wide = 16, 208
    at = lambda t: left + wide * t                # the day is 0 to 1
    ends = [1 - .5 / n for n in range(1, 30)]
    for n, end in enumerate(ends[:7]):
        f.line(left, 14 + 8 * n, at(end), 14 + 8 * n)
    f.text(at(1) - 2, 76, "…", size=13)
    f.line(left, 84, at(1), 84, "h"); f.dot(at(1), 84, "c", 3.6)
    f.text(at(1), 102, "midnight", "end", 12)
    for (a, b), y in zip([(0, .93), (.86, 1.07)], [128, 138]):
        f.line(at(a), y, at(b), y, "x" if b > 1 else "l")
    f.line(left, 150, at(1), 150, "h"); f.dot(at(1), 150, "a", 3.6)
    f.text(at(1), 168, "midnight", "end", 12)

# A function on an interval, and finitely many intervals on which it stays within room of its value at the dot.
with Fig("boxes", 158) as f:
    g = lambda x: .42 + .3 * math.sin(6.2 * x + 1.3) + .12 * math.sin(17 * x)
    room = .13
    X, Y = lambda x: 14 + 228 * x, lambda y: 136 - 118 * y
    grid = [i / 1000 for i in range(1001)]

    def stretch(c):
        """The interval around c on which g is within room of g(c)."""
        a = max([x for x in grid if x < c and abs(g(x) - g(c)) >= room], default=-.001)
        b = min([x for x in grid if x > c and abs(g(x) - g(c)) >= room], default=1.001)
        return max(a, 0), min(b, 1)

    boxes, reach = [], 0
    while reach < 1:                              # from the left, the interval that reaches farthest
        c = max((c for c in grid[::10] if stretch(c)[0] < reach - .008 or stretch(c)[0] == 0 == reach),
                key=lambda c: stretch(c)[1])
        assert stretch(c)[1] > reach
        boxes.append((c, *stretch(c))); reach = stretch(c)[1]
    for c, a, b in boxes:
        f.box(X(a), Y(g(c) + room), X(b) - X(a), Y(g(c) - room) - Y(g(c) + room), r=0)
        f.box(X(a), Y(g(c) + room), X(b) - X(a), Y(g(c) - room) - Y(g(c) + room), "h", 0)
    curve(f, [(X(x), Y(g(x))) for x in grid[::5]])
    for c, a, b in boxes:
        f.dot(X(c), Y(g(c)), "a", 2.8)
    top = max(g(c) + room for c, _, _ in boxes)
    f.line(X(0), Y(top), X(1), Y(top), "x")
    f.line(X(0), 148, X(1), 148)
    print("boxes:", len(boxes))

# A town, its map on the ground, the map on the map, and the point that all of them share.
with Fig("town-map", 176) as f:
    W, H, scale, turn = 228, 156, .42, math.radians(24)
    c, s = scale * math.cos(turn), scale * math.sin(turn)
    shift = (118, 22)                             # where the corner of the map lies
    T = lambda p: (shift[0] + c * p[0] - s * p[1], shift[1] + s * p[0] + c * p[1])
    corners = [(0, 0), (W, 0), (W, H), (0, H)]
    streets = [[(0, 52), (80, 60), (150, 40), (W, 58)], [(66, 0), (76, 60), (58, H)], [(0, 118), (62, 122), (W, 104)]]
    assert all(0 < x < W and 0 < y < H for x, y in map(T, corners)), "the map must lie in the town"
    det = (1 - c) ** 2 + s ** 2                   # solve p = T(p)
    p = (((1 - c) * shift[0] - s * shift[1]) / det, (s * shift[0] + (1 - c) * shift[1]) / det)
    assert math.dist(T(p), p) < 1e-9
    put = lambda q: (14 + q[0], 10 + q[1])
    step = lambda q, n: q if n == 0 else step(T(q), n - 1)
    for n in range(6):
        ring = [put(step(q, n)) for q in corners]
        if n:
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in ring) + "Z", "wash")
        if n < 3:
            for street in streets:
                curve(f, [put(step(q, n)) for q in street], "h")
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in ring) + "Z", "l", ' fill="none"')
    f.dot(*put(p), "a", 3)

# Vehicles lower than two metres, and the lowest ceiling that lets them all pass.
with Fig("ceilings", 150) as f:
    up = lambda m: 132 - 50 * m
    f.line(14, up(0), 242, up(0), "h")
    for i, m in enumerate((1, 1.4, 1.64, 1.784, 1.87, 1.922, 1.953, 1.972)):
        f.box(18 + 21 * i, up(m), 15, 50 * m, r=2)
    f.text(200, up(0) - 14, "…", size=18)
    for m in (2.16, 2.3, 2.44):
        f.line(14, up(m), 212, up(m), "h")
    f.path(f"M14 {n1(up(2))}L212 {n1(up(2))}", "x")
    f.text(231, up(2) + 5, "2 m", size=13)

# Regular polygons with their corners on a circle.
with Fig("polygons", 104) as f:
    for cx, n in ((46, 3), (128, 6), (210, 12)):
        ps = [(cx + 36 * math.sin(2 * math.pi * k / n), 52 - 36 * math.cos(2 * math.pi * k / n)) for k in range(n)]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in ps) + "Z", "wash")
        curve(f, ps + ps[:1])
        f.raw(f'<circle class="h" cx="{cx}" cy="52" r="36"/>')

# A car of any allowed height with a box of any allowed height on its roof.
with Fig("roof-boxes", 158) as f:
    up = lambda m: 142 - 46 * m
    f.line(14, up(0), 206, up(0), "h")
    for i, (car, box) in enumerate(((1.4, .45), (1.95, .2), (1.7, .38), (1.96, .47))):
        f.box(24 + 46 * i, up(car), 30, 46 * car, r=2)
        f.path(f"M{28 + 46 * i} {n1(up(car))}h22v{n1(-46 * box)}h-22z", "c")
    f.path(f"M14 {n1(up(2))}L206 {n1(up(2))}", "h", ' stroke-dasharray="3 4"')
    f.path(f"M14 {n1(up(2.5))}L206 {n1(up(2.5))}", "x")
    f.text(229, up(2) + 5, "2 m", size=13); f.text(229, up(2.5) + 5, "2.5 m", size=13)

# Time across, position up: your way, and cars with a steady speed that are level with you now.
with Fig("overtaking", 168) as f:
    you = lambda t: .9 * t + .32 * t * t + .1 * t ** 3
    at = lambda t, p: (112 + 74 * t, 82 - 40 * p)
    for b in (0, .45, 1.65, 2.6):
        t = min(1.25, 1.75 / b) if b else 1.25
        f.line(*at(-t, -b * t), *at(t, b * t), "h")
    curve(f, [at(-1.25 + i * 2.5 / 80, you(-1.25 + i * 2.5 / 80)) for i in range(81)], "x")
    f.dot(112, 82)
    f.line(14, 156, 218, 156, "h"); f.line(112, 152, 112, 160)
    f.text(112, 146, "now", size=13); f.text(234, 160, "time", size=12)

# A bent curve under a glass that enlarges five times, and again five times.
with Fig("zoom", 104) as f:
    g = lambda x: .75 * x + .5 * x * x - .28 * x ** 3
    for i, z in enumerate((1, 5, 25)):
        cx = 44 + 84 * i
        f.raw(f'<circle class="h" cx="{cx}" cy="50" r="36"/>')
        ps = [(u / 200, z * g(u / 200 / z)) for u in range(-200, 201)]
        curve(f, [(cx + 36 * u, 50 - 36 * v) for u, v in ps if u * u + v * v <= 1])
        f.dot(cx, 50, "a", 3)
        f.text(cx, 101, ("", "5 ×", "25 ×")[i], size=12)

# A disc, and the ring that is added when the radius grows.
with Fig("ring", 124) as f:
    f.raw('<circle class="wash" cx="66" cy="62" r="54"/><circle class="c" cx="66" cy="62" r="46"/>')
    f.line(66, 62, 112, 62); f.text(88, 56, "_r_")
    f.path("M138 58h108l-6 8h-96z", "wash"); f.path("M144 66h96", "l")
    f.text(192, 86, "2π_r_"); f.text(192, 50, "2π(_r_ + _h_)")

# A lamp that goes on: the moment of the change belongs to the time before or to the time after.
with Fig("lamp", 112) as f:
    for y, first in ((34, False), (86, True)):
        f.line(14, y, 242, y, "h")
        f.path(f"M14 {y}H128", "l", THICK); f.path(f"M128 {y}H242", "x", THICK)
        f.text(66, y - 10, "off", size=13); f.text(190, y - 10, "on", size=13)
        if not first:
            f.dot(128, y, "a", 4.4)
        else:
            f.path(f"M128 {y}h.01", "x", ' style="stroke-width:9;stroke-linecap:round"')

# Open sets that lead from one point to another.
with Fig("stepping-stones", 124) as f:
    stones = ((40, 82, 30), (80, 62, 26), (120, 70, 27), (160, 48, 28), (204, 44, 30))
    for x, y, r in ((70, 104, 18), (120, 22, 20), (186, 92, 24)):
        f.raw(f'<circle class="h" cx="{x}" cy="{y}" r="{r}"/>')
    for x, y, r in stones:
        f.raw(f'<circle class="wash" cx="{x}" cy="{y}" r="{r}"/>')
    for x, y, r in stones:
        f.raw(f'<circle class="l" cx="{x}" cy="{y}" r="{r}"/>')
    f.dot(32, 88, "a", 3.4); f.dot(214, 40, "a", 3.4)
    f.text(32, 78, "_x_"); f.text(214, 30, "_y_")

# The curve y = sin(1/x), and the wall that it comes near to.
with Fig("wall", 116) as f:
    at = lambda x, y: (20 + 210 * x, 58 - 44 * y)
    ts = [1.9 + (150 - 1.9) * (i / 4000) for i in range(4001)]
    curve(f, [at(1.9 / t, math.sin(t)) for t in ts], "l", ' style="stroke-width:.8"')
    f.path(f"M20 {58 - 44}V{58 + 44}", "x", ' style="stroke-width:3"')

# The powers of x on the numbers from 0 to 1, and a strip along the bottom.
with Fig("powers-strip", 146) as f:
    at = lambda x, y: (28 + 200 * x, 128 - 112 * y)
    f.box(28, at(0, .15)[1], 200, .15 * 112, r=0)
    f.line(28, 128, 236, 128, "h"); f.line(28, 128, 28, 10, "h")
    for n in (2, 4, 8, 16, 32, 64):
        curve(f, [at(i / 300, (i / 300) ** n) for i in range(301)], "l", ' style="stroke-width:1"')
    f.text(24, 144, "0", size=12); f.text(228, 144, "1", size=12)

# Humps of the same height, narrower and nearer to 0: y = 2nx / (1 + n²x²).
with Fig("humps", 126) as f:
    at = lambda x, y: (28 + 200 * x, 108 - 90 * y)
    f.line(28, 108, 236, 108, "h"); f.line(28, 108, 28, 10, "h")
    for n in (3, 8, 24, 80):
        curve(f, [at((i / 500) ** 2, 2 * n * (i / 500) ** 2 / (1 + (n * (i / 500) ** 2) ** 2)) for i in range(501)], "l", ' style="stroke-width:1"')
        f.dot(*at(1 / n, 1), "a", 2.8)
    f.text(24, 124, "0", size=12); f.text(228, 124, "1", size=12)

# A smooth curve that stays in a narrow strip above a corner.
with Fig("corner-strip", 116) as f:
    e, at = .22, lambda x, y: (128 + 100 * x, 104 - 84 * y)
    xs = [i / 100 for i in range(-100, 101)]
    top, low = [at(x, abs(x) + e) for x in xs], [at(x, abs(x)) for x in xs]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in top + low[::-1]) + "Z", "wash")
    curve(f, low, "h"); curve(f, [at(x, math.hypot(x, e)) for x in xs])

# One wave that runs away to the right: now, and at two later moments.
with Fig("wave", 104) as f:
    for k, a in enumerate((40, 118, 196)):
        y = 26 + 34 * k
        curve(f, [(16 + 2 * i, y - (18 * math.cos((16 + 2 * i - a) / 24 * math.pi / 2) ** 2 if abs(16 + 2 * i - a) < 24 else 0)) for i in range(113)])
        f.dot(118, y, "a", 2.8) if k != 1 else f.dot(118, y - 18, "a", 2.8)
