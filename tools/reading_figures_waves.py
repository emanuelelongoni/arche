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

if reading("dev.ana.complex.goursat.round-trip"):
    tri = (0, 4, 1.1 + 3.1j)
    mids = lambda t: tuple((t[i] + t[(i + 1) % 3]) / 2 for i in range(3))

    def parts(t):
        """The four triangles between the corners and the midpoints of the sides, all in the same sense."""
        m = mids(t)
        return [(t[0], m[0], m[2]), (m[0], t[1], m[1]), (m[2], m[1], t[2]), (m[0], m[1], m[2])]

    with Fig("cancel", 190) as f:
        p = Plane(f, 20, 178, 54)
        for t in parts(tri):
            c = sum(t) / 3
            q = [c + .84 * (z - c) for z in t]
            for i in range(3):
                v, w = q[i], q[(i + 1) % 3]
                p.line(v, w); p.arrow(v, v + .58 * (w - v), "l")

    with Fig("nest", 190) as f:
        p = Plane(f, 20, 178, 54)
        t = tri
        for k, i in enumerate((1, 3, 0, 2, 3, 3)):
            for j in range(3):
                p.line(t[j], t[(j + 1) % 3], "l" if k else "h")
            t = parts(t)[i]
        p.region(t)
        p.dot(sum(t) / 3, "a", 2.6)

    with Fig("spoke", 200) as f:
        p = Plane(f, 128, 100, 90)
        a, z, h = 0, .62 + .3j, -.16 + .36j
        p.circle(0, 1, "h")
        p.region((a, z, z + h))
        p.arrow(a, z, "l", (6, 6)); p.arrow(z, z + h, "x", (6, 6)); p.arrow(a, z + h, "l", (6, 6))
        for w in (a, z, z + h):
            p.dot(w, "a", 3.6)
        p.text(a, "_a_", -10, 4); p.text(z, "_z_", 12, 6); p.text(z + h, "_z_ + _h_", 0, -9)

if reading("dev.ana.complex.cauchy-formula.four-points"):
    with Fig("weights", 178) as f:
        for cx, z in ((62, 0), (184, .55 + .28j)):
            p = Plane(f, cx, 88, 38)
            p.circle(0, 1, "l")
            for k in range(32):
                w = turn(2 * math.pi * k / 32)
                p.line(w, w * (1 + .36 * abs(w / (w - z))), "x")
            p.dot(z, "a", 3.6)
            p.text(z, "_z_", -10, 5)

    with Fig("holes", 190) as f:
        p = Plane(f, 104, 95, 58)
        p.line(-1.7, 2.55, "h")
        p.circle(0, 1); p.circle(1, math.sqrt(2), "x")
        for z, s, dx, dy in ((1j, "_i_", 0, -10), (-1j, "−_i_", -2, 19)):
            p.dot(z, "c"); p.text(z, s, dx, dy)
        for z, s, dx in ((0, "0", 0), (1, "1", 9)):
            p.dot(z, "a", 3.4); p.text(z, s, dx, 17)

if reading("dev.ana.complex.identity.halving-each-time"):
    with Fig("smooth", 150) as f:
        X, Y = lambda x: 60 + 80 * x, lambda y: 122 - 150 * y
        f.line(X(-.6), Y(0), X(2.3), Y(0), "h"); f.line(X(0), Y(-.05), X(0), Y(.75), "h")
        pts = [(-.6, 0), (0, 0)] + [(k / 60, 2 ** (-60 / k)) for k in range(1, 134)]
        f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in pts), "l", ' fill="none"')
        for n in range(1, 9):
            f.dot(X(1 / n), Y(2.0 ** -n), "a", 3)
        f.text(X(1), 140, "1"); f.text(X(.5), 140, "½"); f.text(X(0), 140, "0")

    with Fig("crowd", 150) as f:
        X, Y = lambda x: 14 + 142 * x, lambda y: 70 - 48 * y
        f.line(X(-.03), Y(0), X(1.62), Y(0), "h"); f.line(X(0), Y(-1.1), X(0), Y(1.1), "h")
        g = lambda x: math.sin(math.pi / x)
        pts = [1 / (10 - 9.375 * k / 900) for k in range(901)]
        f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(g(x)))}" for x in pts), "l", ' fill="none"')
        for n in range(1, 11):
            f.dot(X(1 / n), Y(0), "a", 2.6)
        f.text(X(1), 90, "1"); f.text(X(.5) - 10, 90, "½")

    with Fig("discs", 190) as f:
        p = Plane(f, 114, 95, 84)
        d = .3 + .12j
        p.circle(0, 1); p.circle(d, 1, "x")
        p.dot(0, "a", 3.6); p.dot(d, "c", 3.6)
        p.text(0, "0", -10, 5); p.text(d, "_z_", 12, 5)

if reading("dev.ana.complex.open-mapping.pins-on-a-table"):
    with Fig("table", 200) as f:
        p = Plane(f, 128, 100, 46)
        pins = [turn(t) for t in (.5, 1.5, 4.2)]
        prod = lambda w: math.prod(abs(w - q) for q in pins)
        p.region([turn(2 * math.pi * k / 90) for k in range(90)]); p.circle(0, 1)
        for k in range(48):
            w = turn(2 * math.pi * k / 48)
            p.line(w, w * (1 + .23 * prod(w)), "x")
        for q in pins:
            p.dot(q, "a", 4)
        p.dot(0, "c", 3.4); p.text(0, "1", 0, -8)

    with Fig("landscape", 236) as f:
        import contourpy  # pip install contourpy; only this figure needs it
        import numpy as np
        roots = (-1 - .35j, .95 - .55j, .15 + 1.05j)
        poly = np.poly(roots)
        p = Plane(f, 128, 124, 56)
        xs, ys = np.linspace(-2.2, 2.2, 177), np.linspace(-2, 2, 161)
        X, Y = np.meshgrid(xs, ys)
        gen = contourpy.contour_generator(xs, ys, abs(np.polyval(poly, X + 1j * Y)))
        saddles = np.roots(np.polyder(poly))
        levels = sorted([.15, .5, 1.05, 2.6, 4.2, 6.2] + [abs(np.polyval(poly, s)) for s in saddles])
        for v in levels:
            for c in gen.lines(v):
                if len(c) > 8:
                    pts = [p.at(complex(*q)) for q in c[::3]] + [p.at(complex(*c[-1]))]
                    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l", ' fill="none"')
        for r in roots:
            p.dot(r, "a", 3.6)
        for s in saddles:
            p.dot(s, "c", 3.6)

    with Fig("inside", 190) as f:
        p = Plane(f, 128, 95, 86)
        z = .55 + .3j
        f.raw(f'<circle class="wash" cx="128" cy="95" r="{n1(abs(z) * 86)}"/>')
        p.circle(0, 1); p.circle(0, abs(z), "h")
        p.dot(0, "c", 3.4); p.text(0, "0", -10, 5); p.dot(z, "a"); p.text(z, "_z_", 11, 0)
