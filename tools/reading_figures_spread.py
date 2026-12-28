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


def bell(t, x):
    return math.exp(-x * x / (4 * t)) / math.sqrt(4 * math.pi * t)


if reading("dev.ana.spread.recover.two-rods"):
    with Fig("bells", 170) as f:
        g = Graph(f, 128, 148, 20, 230)
        g.line(-5.8, 0, 5.8, 0)
        for t, k in ((.25, "l"), (1, "x"), (4, "l")):
            g.curve(lambda x: bell(t, x), -5.8, 5.8, k, 120)
    with Fig("rods", 260) as f:
        for i, (t, w) in enumerate(((.1, 3), (.5, 4), (3, 9))):
            two = lambda x: (bell(t, x - 1) + bell(t, x + 1)) / 2
            g = Graph(f, 128, 76 + 80 * i, 108 / w, 62 / bell(t, 0))
            g.line(-w, 0, w, 0)
            g.curve(lambda x: bell(t, x), -w, w, "x", 120, DASH)
            g.curve(two, -w, w, "l", 120)
            for x in (-1, 1):
                g.line(x, 0, x, -4 / g.sy)
            assert (two(.05) > two(0)) == (t < .5)

if reading("dev.ana.spread.settle.four-plates"):
    def plate(x, y):
        """The state of rest in the unit square, 1 on the side y = 1 and 0 on the others."""
        return sum(4 / (k * math.pi) * math.sin(k * math.pi * x) * math.exp(k * math.pi * (y - 1))
                   * (1 - math.exp(-2 * k * math.pi * y)) / (1 - math.exp(-2 * k * math.pi)) for k in range(1, 400, 2))

    assert abs(plate(.5, .5) - .25) < 1e-9

    def height(x, level):
        lo, hi = 0, .9999
        for _ in range(30):
            y = (lo + hi) / 2
            lo, hi = (y, hi) if plate(x, y) < level else (lo, y)
        return lo

    with Fig("plates", 200) as f:
        a = 38
        for i in range(4):
            x, y = 14 + 64 * i, 20
            f.box(x, y, a, a, 'wash" stroke="none', 0)
            f.path(f"M{x} {y}h{a}v{a}h-{a}Z", "h", ' fill="none"')
            side = (f"M{x} {y}h{a}", f"M{x + a} {y}v{a}", f"M{x} {y + a}h{a}", f"M{x} {y}v{a}")[i]
            f.path(side, "x", ' fill="none" stroke-width="4"')
            f.dot(x + a / 2, y + a / 2, "a", 2.6)
            f.text(x + a + 13, y + a / 2 + 5, "+" if i < 3 else "", size=15)
        f.text(66, 138, "=", size=15)
        f.box(92, 92, 80, 80, 'wash" stroke="none', 0)
        f.path("M92 92h80v80h-80Z", "x", ' fill="none" stroke-width="4"')
        f.dot(132, 132, "a", 3.4); f.text(132, 156, "100")
    with Fig("levels", 220) as f:
        g = Graph(f, 34, 200, 184, 184)
        g.through([(0, 1), (0, 0), (1, 0), (1, 1)], "h")
        g.line(0, 1, 1, 1, "x", ' stroke-width="4"')
        for level, x0 in ((.1, .002), (.25, .002), (.5, .002), (.75, .002)):
            half = [(x, height(x, level)) for x in (x0, .01, .02, .04, .07, .1, .15, .2, .25, .3, .35, .4, .45, .5)]
            pts = [(0, 1)] + half + [(1 - x, y) for x, y in half[-2::-1]] + [(1, 1)]
            g.through(pts, "l")
            g.text(.5, half[-1][1], str(round(100 * level)), 0, -5, size=13)
        g.dot(.5, .5, "a", 3)
    with Fig("discs", 200) as f:
        f.raw('<circle class="wash" cx="118" cy="100" r="72"/>')
        f.raw('<circle class="l" cx="118" cy="100" r="72" fill="none"/>')
        f.raw('<circle class="x" cx="136" cy="100" r="90" fill="none"/>')
        f.dot(118, 100, "a", 3.4); f.dot(136, 100, "c", 3.4)
        f.text(110, 96, "_x_"); f.text(147, 96, "_y_")
    with Fig("tents", 170) as f:
        g = Graph(f, 128, 146, 112, 92)
        g.line(-1, 0, 1, 0)
        for e in (.4, .2, .07):
            tip = math.exp(-1.35 / e)
            for s in (-1, 1):
                pts = [(s * tip ** (1 - i / 60), e * math.log(1 / tip ** (1 - i / 60))) for i in range(61)]
                g.through(pts, "l")
        g.dot(0, 1, "a"); g.dot(-1, 0, "c", 3); g.dot(1, 0, "c", 3)
        g.text(0, 1, "1", 12, 5)

if reading("dev.ana.spread.shock.two-films"):
    with Fig("films", 250) as f:
        for i, t in enumerate((0, .5, 1, 1.5)):
            y = 44 + 58 * i
            for left, first in ((12, True), (140, False)):
                g = Graph(f, left + 22, y, 38, 30)
                s = (1 + t) / 2
                pts = [(-.55, 1), (s, 1), (s, 0), (2.1, 0)] if first or t >= 1 else [(-.55, 1), (t, 1), (1, 0), (2.1, 0)]
                g.line(-.55, 0, 2.1, 0)
                g.through(pts, "l")
    with Fig("lines", 210) as f:
        g = Graph(f, 70, 186, 66, 84)
        g.line(-1, 0, 2.6, 0)
        for i in range(-9, 15):
            y = i / 6
            c = 1 if y <= 0 else 0 if y >= 1 else 1 - y
            end = 1 if 0 <= y <= 1 else 2 * y - 1 if y > 1 else 1 - 2 * y  # where the way meets the jump
            t0, t1 = max(0, -1 - y if c else 0), min(end, 2)
            if t1 > t0 and y < 2.6:
                g.line(y + c * t0, t0, y + c * t1, t1, "l")
        g.line(1, 1, 1.5, 2, "x", ' stroke-width="3.5"')
        g.text(-1, 0, "0", -10, 4, size=13); g.text(-1, 1, "1", -10, 4, size=13)
    with Fig("fan", 130) as f:
        for left, jump in ((6, True), (136, False)):
            g = Graph(f, left + 42, 112, 36, 88)
            g.line(-1.1, 0, 1.9, 0)
            for i in (-4, -3, -2, -1):
                g.line(i / 4, 0, i / 4, 1, "l")
            for i in range(1, 8):
                y = i / 4
                g.line(y, 0, min(1.9, y + 1), min(1, 1.9 - y), "l")
            if jump:
                for t in (.25, .5, .75):
                    g.line(t / 2, t, t / 2, 1, "l"); g.line(t / 2, t, t / 2 + 1 - t, 1, "l")
                g.line(0, 0, .5, 1, "x", ' stroke-width="3"')
            else:
                for i in range(6):
                    g.line(0, 0, i / 5, 1, "l")
    with Fig("step", 110) as f:
        g = Graph(f, 128, 92, 38, 66)
        g.line(-3, 0, 3, 0)
        for e, k in ((.2, "l"), (.04, "x")):
            g.curve(lambda y: 1 / (1 + math.exp(y / (2 * e))), -3, 3, k, 240)

if reading("dev.ana.spread.segment.shadow-of-a-circle"):
    with Fig("shadow", 190) as f:
        r, x0, y0 = 72, 128, 90
        f.raw(f'<circle class="h" cx="{x0}" cy="{y0}" r="{r}" fill="none"/>')
        f.path(f"M{x0 - r} {y0}h{2 * r}", "l")
        for i in range(12):
            t = math.pi * (i + .5) / 6
            x, y = x0 + r * math.cos(t), y0 - r * math.sin(t)
            f.path(f"M{n1(x)} {n1(y)}V{y0}", "x", DASH)
            f.dot(x, y, "c", 3.4)
            if y < y0:
                f.dot(x, y0, "a", 3.4)
    with Fig("four", 100) as f:
        rest = 1 / math.sqrt(5)
        assert abs(1 / (1 + rest) + 1 / (2 * rest) - 1 / (1 - rest)) < 1e-12
        for i, x in enumerate((1 / 3, rest)):
            g = Graph(f, 128, 30 + 42 * i, 104, 1)
            g.line(-1, 0, 1, 0)
            for s in (-1, -x, x, 1):
                g.dot(s, 0, "a" if i else "c")
    with Fig("density", 150) as f:
        g = Graph(f, 128, 128, 100, 62)
        g.line(-1.15, 0, 1.15, 0)
        g.through([(-math.cos(t), 1 / (math.pi * math.sin(t))) for t in (.17 + (math.pi - .34) * i / 100 for i in range(101))], "l")
        g.line(-1, .5, 1, .5, "x", DASH)
        for x in (-1, 0, 1):
            g.text(x, 0, str(x).replace("-", "−"), 0, 18, size=13)
