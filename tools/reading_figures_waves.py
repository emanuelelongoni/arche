"""Draw the figures of the readings on one complex variable and on Fourier series.
Positions are computed from the mathematics.

    python3 tools/reading_figures_waves.py [name of a reading, or a part of it]
"""
import cmath
import math
import sys

import drill_figures as df

DEVS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


class Plane:
    """A window on the complex plane: `z` goes to a point of the figure."""

    def __init__(self, f, cx, cy, unit):
        self.f, self.cx, self.cy, self.unit = f, cx, cy, unit

    def at(self, z):
        z = complex(z)
        return self.cx + self.unit * z.real, self.cy - self.unit * z.imag

    def curve(self, g, a, b, k="l", n=60, more=""):
        pts = [self.at(g(a + (b - a) * i / n)) for i in range(n + 1)]
        self.f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k, ' fill="none"' + more)

    def line(self, z, w, k="l", more=""):
        self.curve(lambda t: z + t * (w - z), 0, 1, k, 1, more)

    def dot(self, z, k="a", r=4):
        self.f.dot(*self.at(z), k, r)

    def text(self, z, s, dx=0, dy=5, at="middle", size=None):
        x, y = self.at(z)
        self.f.text(x + dx, y + dy, s, at, size)

    def arrow(self, z, w, k="l", cut=(0, 0), head=4.2):
        self.f.arrow(*self.at(z), *self.at(w), 0, k, cut, head)

    def circle(self, c, r, k="l", more=""):
        x, y = self.at(c)
        self.f.raw(f'<circle class="{k}" fill="none" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r * self.unit)}"{more}/>')

    def region(self, pts):
        self.f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(self.at, pts)) + "Z", "wash")


DASH = ' stroke-dasharray="3 4"'
turn = lambda t: cmath.exp(1j * t)

if reading("dev.ana.complex.cauchy-riemann.square-every-point"):
    with Fig("lines", 372) as f:
        p = Plane(f, 128, 80, 36)
        p.line(-3.2, 3.2, "h"); p.line(-1.9j, 1.9j, "h")
        p.line(1 - 1.9j, 1 + 1.9j); p.line(-3.2 + 1j, 3.2 + 1j, "x")
        for z, k in ((1 + 1j, "a"), (1 - 1j, "c"), (-1 + 1j, "c")):
            p.dot(z, k)
        p.text(1 + 1j, "1 + _i_", 7, -7, "start"); p.text(1 - 1j, "1 − _i_", 9, 5, "start")
        p.text(-1 + 1j, "−1 + _i_", 0, -8)
        q = Plane(f, 128, 262, 24)
        q.line(-5, 5, "h"); q.line(-4.1j, 4.1j, "h")
        q.curve(lambda t: (1 + 1j * t) ** 2, -2, 2); q.curve(lambda t: (t + 1j) ** 2, -2, 2, "x")
        q.dot(2j, "a"); q.dot(-2j, "c")
        q.text(2j, "2_i_", 0, -15); q.text(-2j, "−2_i_", -3, 26)

    with Fig("ellipse", 150) as f:
        a, b = 2 / 3, 1 / 3
        p = Plane(f, 128, 75, 100)
        p.circle(0, a, "h")
        p.curve(lambda t: a * turn(t) + b * turn(-t), 0, 2 * math.pi, "l", 90)
        for t in (0, math.pi / 5, math.pi / 2, math.pi * 4 / 5, math.pi * 1.3):
            z, w = a * turn(t), b * turn(-t)
            p.arrow(0, z, "h", head=3.6); p.arrow(z, z + w, "x", head=3.6); p.dot(z + w, "a", 3)

    with Fig("net", 372) as f:
        s = math.pi / 8
        p = Plane(f, 128, 80, 44)
        xs, ys = [k * s for k in range(-3, 3)], [k * s for k in range(-4, 5)]
        for x in xs:
            p.line(x + ys[0] * 1j, x + ys[-1] * 1j, "l")
        for y in ys:
            p.line(xs[0] + 1j * y, xs[-1] + 1j * y, "h")
        c = s * 1 + s * 1j
        sq = lambda t: c + s * [t, 1 + 1j * (t - 1), 3 - t + 1j, 1j * (4 - t)][min(int(t), 3)]
        q = Plane(f, 104, 262, 46)
        for x in xs:
            q.curve(lambda y: cmath.exp(x + 1j * y), ys[0], ys[-1], "l")
        for y in ys:
            q.line(cmath.exp(xs[0] + 1j * y), cmath.exp(xs[-1] + 1j * y), "h")
        for w, g in ((p, sq), (q, lambda t: cmath.exp(sq(t)))):
            w.curve(g, 0, 4, "x", 80); w.dot(g(0), "a", 3)
        q.dot(0, "c", 3)
