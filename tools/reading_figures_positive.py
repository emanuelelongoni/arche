"""Draw the figures of the readings on matrices without negative entries. Positions are computed from the mathematics.

    python3 tools/reading_figures_positive.py [name of a reading, or a part of it]
"""
import cmath
import math

from reading_figures_linear import Fig, reading
from reading_figures_triangle import DASH, MOSS, WARM, dots, frame, name, poly, ring, seg

D = "dev.lin.positive."


def times(m, x):
    return [sum(a * b for a, b in zip(r, x)) for r in m]


def place(f, x, y, s, r=13):
    f.dot(x, y, "wash", r)
    f.text(x, y + 5, s, size=14)


def way(f, p, q, s="", bend=0, dx=0, dy=0, k="l"):
    f.arrow(*p, *q, bend=bend, k=k, cut=(16, 16))
    if s:
        d = math.hypot(q[0] - p[0], q[1] - p[1])
        x, y = (p[0] + q[0]) / 2 - (q[1] - p[1]) / d * bend / 2, (p[1] + q[1]) / 2 + (q[0] - p[0]) / d * bend / 2
        f.text(x + dx, y + dy + 5, s, size=13)


if reading(D + "direction.any-fraction"):
    A = [[1, 2], [1, 1]]
    with Fig("mix", 168) as f:
        x, y = [17, 3], [1, 1]
        at = lambda r: 24 + (r - 3) * 14.6
        for k in range(5):
            r = [a / b for a, b in zip(x, y)]
            h = 26 + 27 * k
            f.line(24, h, 230, h, "h")
            f.path(f"M{at(min(r)):.1f} {h}L{at(max(r)):.1f} {h}", "l", MOSS)
            f.dot(at(r[0]), h, "a", 4)
            f.dot(at(r[1]), h, "b", 4)
            f.text(12, h + 5, str(k), size=12)
            x, y = times(A, x), times(A, y)
        f.text(at(3), 158, "3", size=12)
        f.text(at(17), 158, "17", size=12)
    with Fig("disc", 176) as f:
        at = frame(86, 86, 70)
        ring(f, at, 0, 1, "h")
        zs = [cmath.exp(0.3j), 0.8 * cmath.exp(1.9j), 0.9 * cmath.exp(-1.2j), 0.5 * cmath.exp(3.3j)]
        poly(f, at, [zs[0], zs[1], zs[3], zs[2]], "wash")
        m = sum(w * z for w, z in zip((0.4, 0.2, 0.25, 0.15), zs))
        assert abs(m) < 1
        for z in zs:
            seg(f, at, m, z, "h", DASH)
        dots(f, at, zs, "a", 4)
        dots(f, at, [m], "b", 5)
        f.text(206, 60, "points", size=13); f.dot(174, 56, "a", 4)
        f.text(210, 90, "average", size=13); f.dot(174, 86, "b", 5)
    # The images of the whole quadrant under the powers of the matrix.
    with Fig("cone", 190, 560) as f:
        u, v = [1, 0], [0, 1]
        for k in range(4):
            ox, oy, s = 22 + 138 * k, 158, 112
            f.line(ox, oy, ox + s + 6, oy, "h")
            f.line(ox, oy, ox, oy - s - 6, "h")
            P = lambda w: (ox + s * w[0] / math.hypot(*w), oy - s * w[1] / math.hypot(*w))
            a, b = math.atan2(u[1], u[0]), math.atan2(v[1], v[0])
            arc = [P((math.cos(a + (b - a) * j / 24), math.sin(a + (b - a) * j / 24))) for j in range(25)]
            f.path(f"M{ox} {oy}" + "".join(f"L{x:.1f} {y:.1f}" for x, y in arc) + "Z", "wash")
            for w, c in ((u, MOSS), (v, WARM)):
                f.path(f"M{ox} {oy}L{P(w)[0]:.1f} {P(w)[1]:.1f}", "l", c)
            f.text(ox + 52, 184, ("all beginnings", "one step", "two steps", "three steps")[k], size=13)
            u, v = times(A, u), times(A, v)

if reading(D + "zeros.three-year-beetles"):
    with Fig("ring", 150) as f:
        for ox, extra in ((66, False), (190, True)):
            p = [(ox, 34), (ox + 40, 104), (ox - 40, 104)]
            for i, s in enumerate(("½", "⅓", "6")):
                way(f, p[i], p[(i + 1) % 3], s, bend=0 if not (extra and i == 0) else -10, dx=(13, 0, -13)[i] + (6 if extra and i == 0 else 0), dy=(-6, 14, -6)[i])
            if extra:
                f.arrow(*p[1], *p[0], bend=-10, cut=(16, 16))
            for i in range(3):
                place(f, *p[i], str(i + 1))
    with Fig("short", 170) as f:
        p = [(66, 34), (190, 34), (190, 134), (66, 134)]
        for i in range(4):
            way(f, p[i], p[(i + 1) % 4])
        way(f, p[3], p[1], k="l")
        for i in range(4):
            place(f, *p[i], str(i + 1))
    # Which entries of the powers are positive, for the two kinds of beetles.
    with Fig("powers", 178, 560) as f:
        ring3 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
        early = [[0, 1, 1], [1, 0, 0], [0, 1, 0]]
        for row, m in enumerate((ring3, early)):
            b = m
            for k in range(1, 8):
                x0, y0 = 26 + 76 * (k - 1), 12 + 80 * row
                for i in range(3):
                    for j in range(3):
                        f.raw(f'<rect class="{"a" if b[i][j] else "wash"}" x="{x0 + 17 * j}" y="{y0 + 17 * i}" width="15" height="15" rx="3"/>')
                if row:
                    f.text(x0 + 25, 172, str(k), size=13)
                b = [[int(any(m[i][l] and b[l][j] for l in range(3))) for j in range(3)] for i in range(3)]
            first = {0: None, 1: 5}[row]
            c, n = m, 1
            while not all(map(all, c)) and n < 20:
                c, n = [[int(any(m[i][l] and c[l][j] for l in range(3))) for j in range(3)] for i in range(3)], n + 1
            assert (n if n < 20 else None) == first, n

if reading(D + "bounds.ten-numbers"):
    A = [[1, 4, 1], [2, 1, 3], [1, 2, 2]]
    with Fig("enclose", 150) as f:
        x = [1, 1, 1]
        at = lambda r: 20 + (r - 4.9) * 180
        rho = 5.62083587
        f.path(f"M{at(rho):.1f} 12V118", "l", WARM)
        for k in range(4):
            r = [a / b for a, b in zip(times(A, x), x)]
            h = 26 + 27 * k
            assert min(r) < rho < max(r)
            f.line(20, h, 236, h, "h")
            f.path(f"M{at(min(r)):.1f} {h}L{at(max(r)):.1f} {h}", "l", MOSS)
            for q in r:
                f.dot(at(q), h, "a", 3.6)
            x = times(A, x)
        f.text(at(5), 142, "5", size=12)
        f.text(at(6), 142, "6", size=12)

if reading(D + "economy.steel-for-steel"):
    with Fig("goods", 128) as f:
        p, q = (74, 72), (188, 72)
        way(f, p, q, "0.2", bend=-26, dy=-15)
        way(f, q, p, "0.6", bend=-26, dy=15)
        f.loop(p[0], p[1] - 8); f.loop(q[0], q[1] - 8)
        f.text(p[0] - 26, 40, "0.1", size=13); f.text(q[0] + 26, 40, "0.2", size=13)
        f.dot(*p, "wash", 13); f.dot(*q, "wash", 13)
        f.text(p[0] - 36, p[1] + 5, "steel", size=13); f.text(q[0] + 36, q[1] + 5, "coal", size=13)
    # The plans that leave something of both goods lie between two lines.
    with Fig("plans", 190) as f:
        ox, oy, s = 26, 164, 44
        P = lambda x, y: (ox + s * x, oy - s * y)
        f.line(ox, oy, ox + 216, oy, "h"); f.line(ox, oy, ox, 12, "h")
        # steel: 0.9 x > 0.2 y, so y < 4.5 x; coal: 0.8 y > 0.6 x, so y > 0.75 x
        a, b, c = P(3.3 / 4.5, 3.3), P(4.4, 3.3), P(0, 0)
        f.path(f"M{c[0]} {c[1]}L{a[0]:.1f} {a[1]:.1f}L{b[0]:.1f} {b[1]:.1f}Z", "wash")
        f.path(f"M{c[0]} {c[1]}L{a[0]:.1f} {a[1]:.1f}", "l", MOSS)
        f.path(f"M{c[0]} {c[1]}L{b[0]:.1f} {b[1]:.1f}", "l", WARM)
        assert 0.1 + 0.2 < 1 and 0.6 + 0.2 < 1
        f.dot(*P(1, 1), "a", 4.4); f.text(P(1, 1)[0] + 6, P(1, 1)[1] - 12, "(1, 1)", size=12)
        f.text(222, 180, "steel", size=13); f.text(44, 20, "coal", size=13)

if reading(D + "links.thousand-pages"):
    with Fig("net", 158) as f:
        a, b, c = (60, 36), (196, 36), (128, 126)
        way(f, a, b); way(f, b, c); way(f, a, c, bend=9); way(f, c, a, bend=9)
        for p, s in ((a, "A"), (b, "B"), (c, "C")):
            place(f, *p, s)
    # How the weight inside a group moves, and what enters it.
    with Fig("group", 190, 560) as f:
        f.box(200, 14, 250, 160, "wash", 24)
        t, qs = (380, 94), [(250, 44), (250, 94), (250, 144)]
        for q in qs:
            f.arrow(*q, *t, bend=5, cut=(12, 18)); f.arrow(*t, *q, bend=5, cut=(18, 12), k="h")
            f.dot(*q, "c", 7)
            f.arrow(120, q[1], *q, cut=(0, 12), k="h")
        f.dot(*t, "a", 11)
        f.text(60, 90, "readers", size=14); f.text(60, 108, "who are bored", size=14)
        f.text(385, 128, "the shop", size=14)
        f.arrow(450, 60, 530, 60, cut=(4, 0), k="h"); f.text(500, 48, "bored", size=14)

if reading(D + "pace.four-minutes"):
    with Fig("stations", 140) as f:
        p, q = (82, 76), (174, 76)
        way(f, p, q, "3", bend=-26, dy=-13)
        way(f, q, p, "5", bend=-26, dy=14)
        f.arrow(p[0] - 8, p[1] - 14, p[0] - 8, p[1] + 14, bend=66, cut=(2, 2))
        f.arrow(q[0] + 8, q[1] + 14, q[0] + 8, q[1] - 14, bend=66, cut=(2, 2))
        f.text(p[0] - 52, p[1] + 5, "2", size=13); f.text(q[0] + 52, q[1] + 5, "3", size=13)
        place(f, *p, "A"); place(f, *q, "B")
    # Two timetables as drawings of time and place.
    with Fig("days", 236, 560) as f:
        B = [[2, 5], [3, 3]]
        for n, start in enumerate(([0, 0], [1, 0])):
            y = [34 + 112 * n, 88 + 112 * n]
            X = lambda t: 34 + t * 27
            for i in (0, 1):
                f.line(24, y[i], 548, y[i], "h"); f.text(12, y[i] + 5, "AB"[i], size=14)
            x = start
            while min(x) <= 17:
                nx = [max(B[i][j] + x[j] for j in (0, 1)) for i in (0, 1)]
                for i, j in ((1, 0), (0, 1)):
                    if x[j] + B[i][j] <= 18.6:
                        late = x[j] + B[i][j] == nx[i]
                        f.path(f"M{X(x[j]):.1f} {y[j]}L{X(x[j] + B[i][j]):.1f} {y[i]}", "l" if late else "h", MOSS if late else DASH)
                for i in (0, 1):
                    if x[i] <= 18.6:
                        f.dot(X(x[i]), y[i], "ab"[i], 4.4)
                x = nx
        for t in range(0, 19, 4):
            f.text(34 + 27 * t, 226, str(t), size=13)
