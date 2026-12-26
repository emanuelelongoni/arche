"""Draw the figures of the readings on heat and waves.
Every shape is computed from the formula that the reading uses.

    python3 tools/reading_figures_spread.py [name of a reading, or a part of it]
"""
import math
import sys

import drill_figures as df

DEVS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""
DASH = ' stroke-dasharray="3 4"'


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


class Graph:
    """A window with its own scale in each direction: (x, y) goes to a point of the figure."""

    def __init__(self, f, left, base, sx, sy):
        self.f, self.left, self.base, self.sx, self.sy = f, left, base, sx, sy

    def at(self, x, y):
        return self.left + self.sx * x, self.base - self.sy * y

    def through(self, pts, k="l", more=""):
        self.f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (self.at(*p) for p in pts)), k, ' fill="none"' + more)

    def curve(self, g, a, b, k="l", n=80, more=""):
        self.through([(a + (b - a) * i / n, g(a + (b - a) * i / n)) for i in range(n + 1)], k, more)

    def line(self, x, y, u, v, k="h", more=""):
        self.through([(x, y), (u, v)], k, more)

    def dot(self, x, y, k="a", r=4):
        self.f.dot(*self.at(x, y), k, r)

    def text(self, x, y, s, dx=0, dy=5, at="middle", size=None):
        a, b = self.at(x, y)
        self.f.text(a + dx, b + dy, s, at, size)


def plucked(a):
    """The triangle with height 1 at a, continued as an odd function with period 2."""
    def shape(s):
        s = (s + 1) % 2 - 1
        x = abs(s)
        return math.copysign(x / a if x < a else (1 - x) / (1 - a), s)
    return shape


def corners(a, t):
    """Where the two corners of the string stand at the time t < 1, for c = 1."""
    return abs(a - t), 1 - abs(1 - a - t)


if reading("dev.ana.spread.string.finger-in-the-middle"):
    F = plucked(1 / 3)
    u = lambda x, t: (F(x + t) + F(x - t)) / 2
    assert abs(u(2 / 3, 1) + 1) < 1e-9 and abs(u(.5, 1 / 6) - .75) < 1e-9 and abs(u(.5, 5 / 6) + .75) < 1e-9
    with Fig("split", 200) as f:
        hump = lambda x: math.cos(math.pi * x / 2) ** 2 if abs(x) < 1 else 0
        for i, t in enumerate((0, .7, 2.2)):
            g = Graph(f, 128, 56 + 62 * i, 34, 40)
            g.line(-3.5, 0, 3.5, 0)
            if t:
                for d in (-1, 1):
                    g.curve(lambda x: hump(x - d * t) / 2, d * t - 1, d * t + 1, "x", 30, DASH)
            g.curve(lambda x: (hump(x - t) + hump(x + t)) / 2, -3.5, 3.5, "l", 120)
    with Fig("mirror", 130) as f:
        g = Graph(f, 90, 64, 76, 44)
        g.line(-1.1, 0, 2.1, 0)
        pts = [(-1, 0), (-1 / 3, -1), (0, 0), (1 / 3, 1), (1, 0), (5 / 3, -1), (2, 0)]
        assert all(abs(F(x) - y) < 1e-9 for x, y in pts)
        g.through(pts[:3], "x", DASH); g.through(pts[4:], "x", DASH); g.through(pts[2:5], "l")
        g.dot(0, 0); g.dot(1, 0)
        g.text(0, 0, "0", 9, 17); g.text(1, 0, "1", -9, 17)
    with Fig("moments", 430) as f:
        for i in range(7):
            t = i / 6
            g = Graph(f, 34, 34 + 60 * i, 200, 26)
            g.line(0, 0, 1, 0)
            p, q = corners(1 / 3, t)
            g.through([(0, 0), (p, u(p, t)), (q, u(q, t)), (1, 0)], "l")
            for x in (.05, .2, .45, .6, .8, .95):  # the string is straight between its corners
                y = next(b[1] * (x - a[0]) / (b[0] - a[0]) + a[1] * (b[0] - x) / (b[0] - a[0]) for a, b in
                         (((0, 0), (p, u(p, t))), ((p, u(p, t)), (q, u(q, t))), ((q, u(q, t)), (1, 0))) if a[0] <= x <= b[0] > a[0])
                assert abs(y - u(x, t)) < 1e-9
            for x in {p, q}:
                g.dot(x, u(x, t), "a", 3.4)
    with Fig("path", 130) as f:
        g = Graph(f, 26, 62, 54, 50)
        g.line(0, 0, 4.1, 0)
        g.curve(lambda t: u(.5, t), 0, 4, "l", 240)
        for t in (1, 2, 3, 4):
            g.line(t, -.05, t, .05); g.text(t, 0, str(t), 0, 18, size=13)

if reading("dev.ana.spread.space.thunder"):
    def plane(t, n=2000):
        """u at the distance 3 from the centre of a disc of radius 1, for a push of size 1 and c = 1."""
        if t <= 2:
            return 0
        lo, hi = math.asin(2 / t), math.asin(min(1, 4 / t))
        total = 0
        for i in range(n):  # with rho = t sin(phi) the root cancels
            r = t * math.sin(lo + (hi - lo) * (i + .5) / n)
            total += 2 * r * math.acos(max(-1, min(1, (r * r + 8) / (6 * r))))
        return total * (hi - lo) / n / (2 * math.pi)

    for t in (5, 9, 30):
        assert 1 / (2 * math.sqrt(t * t - 4)) < plane(t) < 1 / (2 * math.sqrt(t * t - 16))
    onset = lambda t: 0 if t < 2 else min(1, (t - 2) / 2)
    space = lambda t: (1 - (t - 3) ** 2) / 12 if 2 < t < 4 else 0
    with Fig("spheres", 170) as f:
        f.raw('<circle class="wash" cx="186" cy="85" r="26"/>')
        for r in (56, 104, 150):  # the last one has left the source behind
            b = math.asin(min(1, 78 / r))
            x, y = 58 + r * math.cos(b), r * math.sin(b)
            f.path(f"M{n1(x)} {n1(85 - y)}A{r} {r} 0 0 1 {n1(x)} {n1(85 + y)}", "x" if r == 104 else "h", ' fill="none"' + ("" if r == 104 else DASH))
        f.dot(58, 85); f.text(58, 108, "listener", size=13)
    with Fig("line", 170) as f:
        f.path("M16 112H240", "h")
        f.path("M190 12V160", "l")
        f.dot(60, 112)
        for y in (112, 62, 22):
            f.path(f"M60 112L190 {y}", "x", DASH)
            f.dot(190, y, "c", 3.4)
        f.text(60, 134, "friend", size=13); f.text(182, 156, "clap", "end", 13)
    with Fig("curves", 260) as f:
        for i, (g, top, name) in enumerate(((onset, 1, "line"), (plane, max(plane(2 + .02 * k, 300) for k in range(1, 200)), "plane"), (space, 1 / 12, "space"))):
            h = Graph(f, 30, 70 + 80 * i, 19, 46 / top)
            h.line(0, 0, 11, 0)
            h.curve(lambda t: g(t) if g is not plane else plane(t, 200), 0, 11, "l", 220)
            f.text(34, 34 + 80 * i, name, "start", 13)
            if i == 2:
                for t in (2, 4, 6, 8, 10):
                    h.text(t, 0, str(t), 0, 17, size=13)
