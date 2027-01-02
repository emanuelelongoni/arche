"""Draw the figures of the readings on averages over a group. Positions are computed from the mathematics.

    python3 tools/reading_figures_averaging.py [name of a reading, or a part of it]
"""
import math
from itertools import permutations

from reading_figures_linear import Fig, n1, reading

MOSS = ' style="stroke:var(--moss);stroke-width:2.2"'
DASH, THIN, THICK = ' stroke-dasharray="4 4"', ' stroke-width="1"', ' stroke-width="2.4"'


def frame(ox, oy, s):
    return lambda p: (ox + s * p[0], oy - s * p[1])


def curve(f, at, ps, k="l", more="", closed=False):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, ps)) + ("Z" if closed else ""), k, more)


def shade(f, x, y, s, deep):
    """A square cell; deep from 0 to 1."""
    f.path(f"M{n1(x)} {n1(y)}h{s}v{s}h-{s}Z", "l", f' style="stroke:var(--moss);stroke-width:.8;fill:var(--moss);fill-opacity:{deep:.2f}"')


ring = lambda d, r=1: (r * math.cos(math.radians(d)), r * math.sin(math.radians(d)))

if reading("dev.grp.averaging.split.centre-of-six"):
    corners = [ring(d) for d in (90, 210, 330)]
    spot = lambda u: tuple(sum(a * c[k] for a, c in zip(u, corners)) for k in (0, 1))
    with Fig("six", 196) as f:
        at = frame(128, 122, 98)
        curve(f, at, corners, "h", "", True)
        u = (.68, .24, .08)
        six = [spot(v) for v in permutations(u)]
        assert max(abs(sum(p[k] for p in six)) for k in (0, 1)) < 1e-9
        curve(f, at, sorted(six, key=lambda p: math.atan2(p[1], p[0])), "h", DASH, True)
        for p in six:
            f.dot(*at(p))
        f.dot(*at((0, 0)), "b", 5.6)
        for c, name, dx, dy in zip(corners, ("001", "100", "010"), (0, -4, 4), (-8, 17, 17)):
            x, y = at(c)
            f.text(x + dx, y + dy, name)
    with Fig("skew", 204) as f:
        # a plane in perspective and three lines through 0 with the directions (a_i, b_i, 1); the average is (0, 0, 1) moved by the mean
        at3 = lambda p: (128 + 74 * p[0] + 38 * p[1], 112 - 74 * p[2] + 26 * p[1])
        plane = [(-1.05, -1.2, 0), (1.05, -1.2, 0), (1.05, 1.2, 0), (-1.05, 1.2, 0)]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at3, plane)) + "Z", "wash")
        dirs = [(.62 * math.cos(math.radians(t)), .62 * math.sin(math.radians(t))) for t in (62, 182, 302)]
        assert abs(sum(d[0] for d in dirs)) < 1e-9
        for a, b in dirs:
            p, q = at3((a, b, 1.05)), at3((-a, -b, -1.0))
            z = at3((0, 0, 0))
            f.path(f"M{n1(z[0])} {n1(z[1])}L{n1(p[0])} {n1(p[1])}", "l", THIN)
            f.path(f"M{n1(z[0])} {n1(z[1])}L{n1(q[0])} {n1(q[1])}", "h", DASH)
            f.dot(*at3((a, b, 1)))
        z, p, q = at3((0, 0, 0)), at3((0, 0, 1.3)), at3((0, 0, -1.05))
        f.path(f"M{n1(z[0])} {n1(z[1])}L{n1(p[0])} {n1(p[1])}", "l", THICK)
        f.path(f"M{n1(z[0])} {n1(z[1])}L{n1(q[0])} {n1(q[1])}", "h", DASH)
        f.dot(*at3((0, 0, 1)), "b", 5.6)
        f.dot(*z)
    with Fig("ellipse", 204) as f:
        at = frame(128, 102, 74)
        pts = []
        for i in range(90):
            c, s = ring(4 * i)
            r = 1 / math.sqrt(c * c - c * s + s * s)
            pts.append((r * c, r * s))
        curve(f, at, pts, "l", ' stroke-width="2"', True)
        curve(f, at, [(-1.4, 0), (1.4, 0)], "h", THIN); curve(f, at, [(0, -1.25), (0, 1.25)], "h", THIN)
        M = lambda p: (-p[1], p[0] - p[1])
        p, three = (1, 0), []
        for _ in range(3):
            three.append(p); p = M(p)
        assert p == (1, 0)
        for p in three:
            assert p[0] ** 2 - p[0] * p[1] + p[1] ** 2 == 1
            curve(f, at, [(0, 0), p], "l", THIN)
            f.dot(*at(p), "b", 5)

if reading("dev.grp.averaging.commute.two-numbers"):
    with Fig("bands", 132) as f:
        s = 18
        for i in range(6):
            for j in range(6):
                shade(f, 8 + s * j, 12 + s * i, s, .85 if i == j else .16)
                shade(f, 140 + s * j, 12 + s * i, s, (.9, .06, .62, .3, .76, .18)[(j - i) % 6])
    with Fig("waves", 214) as f:
        for m in (1, 2, 3):
            y0 = 38 + 68 * (m - 1)
            at = lambda p: (22 + 19.5 * p[0], y0 - 24 * p[1])
            curve(f, at, [(0, 0), (11, 0)], "h", THIN)
            curve(f, at, [(t / 10, math.cos(math.radians(3 * m * t))) for t in range(111)], "h", DASH)
            for j in range(12):
                c = math.cos(math.radians(30 * m * j))
                curve(f, at, [(j, 0), (j, c)], "l", THIN)
                f.dot(*at((j, c)), "b", 3.6)

if reading("dev.grp.averaging.ring.one-one-four"):
    with Fig("blocks", 206) as f:
        s = 30
        x0, y0 = 38, 13
        for i in range(6):
            for j in range(6):
                shade(f, x0 + s * j, y0 + s * i, s, 0)
        for at, size, deep in ((0, 1, .8), (1, 1, .8), (2, 2, .45), (4, 2, .45)):
            for i in range(size):
                for j in range(size):
                    shade(f, x0 + s * (at + j), y0 + s * (at + i), s, deep)
    with Fig("squares", 92) as f:
        s, x = 24, 20
        assert 1 + 1 + 1 + 9 == 12
        for d in (1, 1, 1, 3):
            for i in range(d):
                for j in range(d):
                    shade(f, x + s * j, 82 - s * (i + 1), s, .5)
            x += s * d + 18

if reading("dev.grp.averaging.mean.no-order-to-divide-by"):
    with Fig("machine", 110) as f:
        shape = lambda t: .78 + .2 * math.cos(math.radians(t - 40)) + .16 * math.cos(math.radians(2 * t + 30)) + .12 * math.cos(math.radians(3 * t - 90)) + .05 * math.sin(math.radians(5 * t))
        mean = lambda t: sum(shape(t + 120 * k) for k in range(3)) / 3
        assert abs(mean(17) - mean(137)) < 1e-9
        curve(f, frame(56, 55, 44), [ring(3 * i, shape(3 * i)) for i in range(120)], "l", "", True)
        curve(f, frame(200, 55, 44), [ring(3 * i, mean(3 * i)) for i in range(120)], "l", MOSS, True)
        f.path("M112 55h30m-7 -6l8 6l-8 6", "l", THIN)
    with Fig("swing", 150) as f:
        at = lambda p: (28 + 27.5 * p[0], 134 - 170 * (p[1] - .1))
        count, pts = 0, []
        for n in range(1, 257):
            count += (n - 1 > 0 and (n - 1).bit_length() % 2)
            if n >= 2:
                pts.append((math.log2(n), count / n))
        for a, name in ((1 / 3, "⅓"), (2 / 3, "⅔")):
            curve(f, at, [(.6, a), (8, a)], "h", DASH)
            f.text(12, at((0, a))[1] + 5, name)
        curve(f, at, pts, "l", ' stroke-width="2"')
    with Fig("slopes", 128) as f:
        for y in (38, 100):
            f.path(f"M8 {y}H248", "h")
        three = (76, 180)
        for x in three:
            f.dot(x, 38)
        f.dot(sum(three) / 2, 38, "b", 5.6)
        f.path("M80 28C96 10 160 10 176 27m-1.5 -8l2 9l-8.500 -3", "l", THIN)
        for i in range(6):
            x = 26 + 38 * i
            f.dot(x, 100)
            if i < 5:
                f.path(f"M{x + 3} 91C{x + 12} 78 {x + 26} 78 {x + 34} 90m0 -8l1 9l-8 -3", "l", THIN)
