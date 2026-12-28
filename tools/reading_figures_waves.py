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


class Graph:
    """A window on the graph of real functions, with its own unit in each direction."""

    def __init__(self, f, left, base, ux, uy):
        self.f, self.left, self.base, self.ux, self.uy = f, left, base, ux, uy

    def at(self, x, y):
        return self.left + self.ux * x, self.base - self.uy * y

    def curve(self, g, a, b, k="l", n=120, more=""):
        pts = [self.at(a + (b - a) * i / n, g(a + (b - a) * i / n)) for i in range(n + 1)]
        self.f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k, ' fill="none"' + more)

    def line(self, x, y, u, v, k="h", more=""):
        self.curve(lambda t: y + (v - y) * ((t - x) / (u - x)), x, u, k, 1, more) if u != x else self.f.path(
            "M" + "L".join(f"{n1(a)} {n1(b)}" for a, b in (self.at(x, y), self.at(u, v))), k, ' fill="none"' + more)

    def dot(self, x, y, k="a", r=4):
        self.f.dot(*self.at(x, y), k, r)

    def text(self, x, y, s, dx=0, dy=5, at="middle", size=None):
        a, b = self.at(x, y)
        self.f.text(a + dx, b + dy, s, at, size)

    def bar(self, x, y, k="l", more=' style="stroke-width:5;stroke-linecap:butt"'):
        self.line(x, 0, x, y, k, more)


def shares(g, top, m=2048):
    """The Fourier coefficients of g for 0 <= n <= top, by a sum over m points of the circle."""
    v = [g(i / m) for i in range(m)]
    return [sum(v[i] * turn(-2 * math.pi * n * i / m) for i in range(m)) / m for n in range(top + 1)]


def partial(c, top):
    """The partial sum of a real function with the coefficients c."""
    return lambda x: c[0].real + 2 * sum((c[n] * turn(2 * math.pi * n * x)).real for n in range(1, top + 1))


if reading("dev.ana.fourier.bessel.the-constant-stays"):
    with Fig("stays", 170) as f:
        p = Graph(f, 128, 140, 108, 118)
        p.line(-1.1, 0, 1.1, 0)
        p.line(-1.1, .2, 1.1, .2, "h", DASH)
        p.curve(lambda x: x ** 4, -1, 1, "h")
        p.curve(lambda x: 6 / 7 * x * x - 3 / 35, -1, 1, "x")
        b = -8 / math.pi ** 2 + 48 / math.pi ** 4
        p.curve(lambda x: .2 + b * math.cos(math.pi * x), -1, 1, "l")

    with Fig("shadows", 420) as f:
        knots = [(0, .25), (.12, .95), (.3, .55), (.42, .7), (.62, .02), (.85, .1), (1, .25)]

        def hill(x):
            x %= 1
            for (a, u), (b, v) in zip(knots, knots[1:]):
                if x <= b:
                    return u + (v - u) * (x - a) / (b - a)

        c = shares(hill, 8)
        for i, top in enumerate((1, 2, 5)):
            p = Graph(f, 18, 90 + 105 * i, 220, 72)
            p.line(0, 0, 1, 0)
            p.curve(hill, 0, 1, "l", 200)
            p.curve(partial(c, top), 0, 1, "x")
        p = Graph(f, 34, 392, 24, 130)
        p.line(-.5, 0, 8.6, 0)
        for n, z in enumerate(c):
            p.bar(n, abs(z), "x")
            p.text(n, 0, str(n), 0, 17)

if reading("dev.ana.fourier.unique.invisible-to-powers"):
    with Fig("weights", 338) as f:
        dirichlet = lambda t: 1 + 2 * sum(math.cos(2 * math.pi * n * t) for n in range(1, 9))
        fejer = lambda t: abs(sum(turn(2 * math.pi * k * t) for k in range(9))) ** 2 / 9
        for g, base in ((dirichlet, 165), (fejer, 300)):
            p = Graph(f, 128, base, 230, 8.6)
            p.line(-.5, 0, .5, 0)
            p.curve(g, -.5, .5, "x" if g is fejer else "l", 400)
            p.text(-.5, 0, "−½", 6, 30); p.text(.5, 0, "½", -4, 30); p.text(0, 0, "0", 0, 30)

    with Fig("peaks", 210) as f:
        d = 1 / 8
        peak = lambda x: 1 + math.cos(2 * math.pi * x) - math.cos(2 * math.pi * d)
        p = Graph(f, 128, 178, 230, 19)
        p.line(-.5, 0, .5, 0)
        p.line(-.5, 1, .5, 1, "h", DASH)
        for k, c in ((1, "h"), (4, "l"), (8, "x")):
            p.curve(lambda x: peak(x) ** k, -.5, .5, c, 300)
        for s in (-1, 1):
            p.line(s * d, -.35, s * d, .35, "l")
        p.text(-d, 0, "−_δ_", -4, 24); p.text(d, 0, "_δ_", 0, 24)

    with Fig("roof", 130) as f:
        p = Graph(f, 128, 105, 110, 160)
        p.line(-1.08, 0, 1.08, 0)
        p.curve(lambda x: abs(x - round(x)), -1, 1, "l", 200)
        p.curve(lambda x: .25 - 2 / math.pi ** 2 * math.cos(2 * math.pi * x), -1, 1, "x")
        for x, s in ((-1, "−1"), (0, "0"), (1, "1")):
            p.text(x, 0, s, 0, 18)

if reading("dev.ana.fourier.smooth.same-waves-moved"):
    with Fig("moved", 300) as f:
        for wave, k, base in ((math.sin, "l", 75), (math.cos, "x", 262)):
            p = Graph(f, 18, base, 220, 34)
            p.line(0, 0, 1, 0)
            p.curve(lambda x: sum(wave(2 * math.pi * n * x) / n for n in range(1, 21)), 0, 1, k, 500)
            p.text(0, 0, "0", -8, 5); p.text(1, 0, "1", 10, 5)

    with Fig("falls", 250) as f:
        smooth = shares(lambda x: math.exp(math.cos(2 * math.pi * x)), 9)
        p = Graph(f, 30, 20, 136, 40)
        p.line(-.05, 0, 1.55, 0); p.line(-.05, 0, -.05, -5.3)
        for g, k, top in ((lambda n: 1 / (2 * math.pi * n), "c", 31), (lambda n: 1 / (math.pi * n) ** 2, "b", 31),
                          (lambda n: abs(smooth[n]), "a", 5)):
            for n in range(1, top + 1, 2):
                p.dot(math.log10(n), math.log10(g(n)), k, 3)
        for n in (1, 3, 9, 31):
            p.text(math.log10(n), 0, str(n), 0, -7)
        for e in (2, 4):
            p.line(-.08, -e, -.02, -e, "l")
            p.text(-.05, -e, {2: "10⁻²", 4: "10⁻⁴"}[e], 8, 5, "start")


if reading("dev.ana.fourier.isoperimetric.always-improve"):
    with Fig("dent", 150) as f:
        p = Plane(f, 128, 75, 62)
        a, b = turn(.75), turn(2.39)
        flip = lambda z: a + (b - a) * ((z - a) / (b - a)).conjugate()
        p.curve(turn, 2.39, .75 + 2 * math.pi, "l")
        p.curve(turn, .75, 2.39, "x")
        p.curve(lambda t: flip(turn(t)), .75, 2.39, "l")
        p.line(a, b, "h", DASH)

    with Fig("motions", 210) as f:
        c = {1: 1, -1: .28, -2: .2j, 3: .1}
        z = lambda t: sum(r * turn(n * t) for n, r in c.items())
        p = Plane(f, 128, 105, 68)
        p.curve(z, 0, 2 * math.pi, "l", 160)
        for t in (.62, 2.75):
            w = 0
            for n, r in c.items():
                v = w + r * turn(n * t)
                p.circle(w, abs(r), "h")
                p.arrow(w, v, "x" if n != 1 else "l", head=3.2)
                w = v
            p.dot(w, "a", 3.4)

if reading("dev.ana.fourier.heat.fine-pattern-gone"):
    with Fig("profiles", 330) as f:
        c = [.5, .16, .02j, .1, 0, .06j, 0, 0, .05, .04, .03]
        for i, t in enumerate((0, .0008, .006)):
            d = [a * math.exp(-4 * math.pi ** 2 * n * n * t) for n, a in enumerate(c)]
            p = Graph(f, 14, 92 + 106 * i, 142, 66)
            p.line(0, 0, 1, 0)
            p.curve(partial([complex(a) for a in d], 10), 0, 1, "x", 240)
            q = Graph(f, 176, 92 + 106 * i, 7, 420)
            q.line(.2, 0, 10.8, 0)
            for n in range(1, 11):
                if abs(d[n]) > .002:
                    q.bar(n, abs(d[n]), "l", ' style="stroke-width:3.4;stroke-linecap:butt"')

    with Fig("poisson", 180) as f:
        p = Graph(f, 128, 150, 230, 13)
        p.line(-.5, 0, .5, 0)
        for r, k in ((.3, "h"), (.6, "l"), (.8, "x")):
            p.curve(lambda t: (1 - r * r) / abs(1 - r * turn(2 * math.pi * t)) ** 2, -.5, .5, k, 300)
        p.text(-.5, 0, "−½", 6, 18); p.text(.5, 0, "½", -4, 18); p.text(0, 0, "0", 0, 18)

bell = lambda x: math.exp(-math.pi * x * x)

if reading("dev.ana.transform.inversion.four-times-back"):
    with Fig("bells", 300) as f:
        for i, s in enumerate((.5, 1, 2)):
            base = 84 + 98 * i
            for cx, g, k in ((66, lambda x: bell(s * x), "l"), (190, lambda x: bell(x / s) / s, "x")):
                p = Graph(f, cx, base, 26, 32)
                p.line(-2.1, 0, 2.1, 0); p.line(0, -.12, 0, .12)
                p.curve(g, -2.1, 2.1, k, 160)

    with Fig("nolimit", 170) as f:
        p = Graph(f, 16, 85, 33, 46)
        p.line(0, 0, 6.6, 0)
        p.curve(lambda r: math.sin(2 * math.pi * r), 0, 6.5, "l", 400)
        e, m = .28, 3000
        steps, total = [0], 0
        for i in range(m):
            r = (i + .5) * 6.5 / m
            total += 2 * math.pi * math.cos(2 * math.pi * r) * bell(e * r) * 6.5 / m
            steps.append(total)
        p.curve(lambda r: steps[round(r / 6.5 * m)], 0, 6.5, "x", 400)
        p.text(6.6, 0, "_R_", 9, 5)

    with Fig("hermite", 380) as f:
        polys = [[1.0]]  # p_(n+1) = 4 pi x p_n - p_n'
        for _ in range(3):
            q = polys[-1]
            up = [0.0] + [4 * math.pi * c for c in q]
            for j in range(1, len(q)):
                up[j - 1] -= j * q[j]
            polys.append(up)
        for n, q in enumerate(polys):
            size = math.sqrt((4 * math.pi) ** n * math.factorial(n) / math.sqrt(2))
            p = Graph(f, 128, 62 + 94 * n, 58, 36)
            p.line(-2, 0, 2, 0); p.line(0, -.1, 0, .1)
            p.curve(lambda x: sum(c * x ** j for j, c in enumerate(q)) * bell(x) / size, -2, 2, "x" if n else "l", 200)
            p.text(-2, 0, f"_h_{'₀₁₂₃'[n]}", 4, -8, "start")

if reading("dev.ana.transform.poisson.almost-ten"):
    with Fig("wrap", 170) as f:
        g = lambda x: bell(x / math.sqrt(2))
        p = Graph(f, 128, 145, 38, 86)
        p.line(-3.1, 0, 3.1, 0)
        for n in range(-5, 6):
            p.curve(lambda x: g(x - n), max(-3, n - 2.6), min(3, n + 2.6), "h" if n else "l", 120)
            if abs(n) < 4:
                p.text(n, 0, str(n).replace("-", "−"), 0, 17)
        p.curve(lambda x: sum(g(x - n) for n in range(-8, 9)), -3, 3, "x", 240)

    with Fig("alias", 130) as f:
        p = Graph(f, 14, 58, 45, 40)
        p.line(0, 0, 5.1, 0)
        for s, k in ((.2, "x"), (1.2, "l")):
            p.curve(lambda x: math.cos(2 * math.pi * s * x), 0, 5, k, 400)
        for n in range(6):
            p.dot(n, math.cos(.4 * math.pi * n), "a", 3.6)
            p.text(n, -1, str(n), 0, 24)

    with Fig("sinc", 190) as f:
        s = lambda x: math.sin(math.pi * x) / (math.pi * x) if abs(x) > 1e-9 else 1
        v = {-2: .35, -1: .8, 0: 1.25, 1: .3, 2: -.5}  # the alternating sum is 0, so the density is continuous
        p = Graph(f, 128, 120, 27, 76)
        p.line(-4.6, 0, 4.6, 0)
        for n, c in v.items():
            p.curve(lambda x: c * s(x - n), -4.5, 4.5, "h", 200)
        p.curve(lambda x: sum(c * s(x - n) for n, c in v.items()), -4.5, 4.5, "x", 240)
        for n in range(-4, 5):
            p.dot(n, v.get(n, 0), "a", 3.2)

if reading("dev.ana.complex.removable.mended-by-a-square"):
    with Fig("circles", 200) as f:
        p = Plane(f, 128, 100, 92)
        p.line(-1.06j, 1.06j, "h")
        for c in (1, 2, 4):
            r = 1 / (2 * c)
            p.circle(r, r, "l"); p.circle(-r, r, "x")
        p.dot(0, "c", 3.4)

    with Fig("disc", 200) as f:
        p = Plane(f, 128, 100, 88)
        p.circle(0, 1)
        holes = (-.45 + .3j, .4 + .42j, .12 - .48j)
        for k, a in enumerate(holes):
            p.circle(a, .2, "x"); p.dot(a, "c", 3.4)
        for t in (.3, 2.4, 4.5):
            p.arrow(turn(t - .02), turn(t + .02), "l")
        for a in holes:
            p.arrow(a + .2 * turn(.5), a + .2 * turn(.7), "x", (0, 0), 3.4)

    with Fig("cosine", 130) as f:
        p = Graph(f, 24, 104, 33, 78)
        p.line(-.2, 0, 6.5, 0); p.line(0, 0, 0, 1.1)
        p.line(0, 1 / math.sqrt(3), 2 * math.pi, 1 / math.sqrt(3), "h", DASH)
        p.curve(lambda t: 1 / (2 + math.cos(t)), 0, 2 * math.pi)
        p.text(0, 0, "0", 0, 18); p.text(math.pi, 0, "_π_", 0, 18); p.text(2 * math.pi, 0, "2_π_", 0, 18)

if reading("dev.ana.fourier.pointwise.far-half-changed"):
    with Fig("cut", 250) as f:
        half = lambda x: max(math.cos(2 * math.pi * x), 0)
        c = shares(half, 4)
        for base, top in ((90, 1), (212, 4)):
            p = Graph(f, 128, base, 220, 62)
            p.line(-.52, 0, .52, 0)
            for s in (-1, 1):
                p.curve(lambda x: math.cos(2 * math.pi * x), s * .25, s * .31, "h", 40, DASH)
            p.curve(half, -.5, .5, "l", 200)
            p.curve(partial(c, top), -.5, .5, "x", 200)
        p.text(0, 0, "0", 0, 18); p.text(-.5, 0, "−½", 6, 18); p.text(.5, 0, "½", -4, 18)

    with Fig("half", 130) as f:
        p = Graph(f, 14, 66, 228, 46)
        slow = lambda x: .55 + .4 * math.sin(2.6 * x + .4)
        p.line(0, 0, 1, 0)
        p.curve(slow, 0, 1, "h"); p.curve(lambda x: -slow(x), 0, 1, "h", 120, DASH)
        p.curve(lambda x: slow(x) * math.sin(2 * math.pi * 9 * x), 0, 1, "l", 500)

    with Fig("envelope", 220) as f:
        p = Graph(f, 128, 90, 226, 12.5)
        edge = lambda t: math.sqrt(abs(t)) / math.sin(math.pi * abs(t))
        p.line(-.52, 0, .52, 0)
        for s in (-1, 1):
            for v in (-1, 1):
                p.curve(lambda t: v * edge(t), s * .0022, s * .5, "h", 400)
        p.curve(lambda t: math.sqrt(abs(t)) * (1 + 2 * sum(math.cos(2 * math.pi * n * t) for n in range(1, 13))), -.5, .5, "x", 600)

if reading("dev.ana.complex.argument.dog-on-a-leash"):
    with Fig("park", 210) as f:
        p = Plane(f, 128, 106, 74)
        walker = lambda t: (1 + .12 * math.cos(3 * t + 1)) * turn(t) * complex(1, 0) + .06
        leash = lambda t: (.42 + .16 * math.sin(2 * t)) * turn(5 * t + .8)
        p.curve(walker, 0, 2 * math.pi, "l", 160)
        p.curve(lambda t: walker(t) + leash(t), 0, 2 * math.pi, "x", 300)
        for k in range(7):
            t = 2 * math.pi * (k + .3) / 7
            p.line(walker(t), walker(t) + leash(t), "h"); p.dot(walker(t), "a", 3); p.dot(walker(t) + leash(t), "c", 3)
        x, y = p.at(0)
        f.dot(x, y, "a", 5)

    with Fig("half", 170) as f:
        p = Plane(f, 88, 85, 66)
        p.region([1 + turn(2 * math.pi * k / 90) for k in range(90)])
        p.circle(1, 1, "h", DASH)
        p.line(-1.15j, 1.15j, "h"); p.line(-.5, 2.3, "h")
        q = 1.3 + .62j
        p.line(0, q, "x"); p.dot(q, "c"); p.dot(0, "a"); p.dot(1, "a", 3)
        p.text(0, "0", -10, 17); p.text(1, "1", 0, 18)

    with Fig("values", 170) as f:
        p = Plane(f, 58, 85, 46)
        cubic = lambda z: z ** 3 + .3 * z + .25
        p.circle(0, 1)
        roots = [1, .4 + .9j, (.4 + .9j) ** 2]
        for _ in range(80):
            for k in range(3):
                roots[k] -= cubic(roots[k]) / math.prod(roots[k] - roots[j] for j in range(3) if j != k)
        for r in roots:
            p.dot(r, "c", 3.6)
        p.arrow(turn(.77), turn(.8), "l")
        q = Plane(f, 180, 85, 46)
        q.curve(lambda t: cubic(turn(t)), 0, 2 * math.pi, "x", 300)
        q.dot(0, "a"); q.text(0, "0", -9, 16)

if reading("dev.ana.complex.residue-paths.beside-the-line"):
    with Fig("half", 178) as f:
        p = Plane(f, 128, 126, 104)
        p.line(-1.18, 1.18, "h")
        p.region([turn(math.pi * k / 60) for k in range(61)])
        p.line(-1, 1); p.curve(turn, 0, math.pi)
        p.arrow(-.12, .02, "l"); p.arrow(turn(1.7), turn(1.75), "l")
        for k in range(4):
            p.dot(.42 * turn(math.pi / 4 + k * math.pi / 2), "c" if k < 2 else "b", 4)
        p.text(-1, "−_R_", -4, 20); p.text(1, "_R_", 2, 20)

    with Fig("sector", 190) as f:
        p = Plane(f, 118, 160, 116)
        z = turn(2 * math.pi / 3)
        p.region([0] + [turn(2 * math.pi / 3 * k / 40) for k in range(41)])
        p.line(-.5, 1.1, "h")
        p.line(0, 1); p.line(z, 0); p.curve(turn, 0, 2 * math.pi / 3)
        p.arrow(.55, .62, "l"); p.arrow(.5 * z, .44 * z, "l"); p.arrow(turn(.8), turn(.85), "l")
        p.dot(.42 * turn(math.pi / 3), "c"); p.dot(-.42, "b")
        p.text(0, "0", 0, 20); p.text(1, "_R_", 0, 20)

    with Fig("circle", 196) as f:
        p = Plane(f, 128, 98, 24)
        p.line(-4.9, 4.9, "h")
        p.circle(0, 3.5)
        for n in range(-4, 5):
            p.dot(n, "a", 3.4)
        for z in (1j, -1j):
            p.dot(z, "c")
        p.arrow(3.5 * turn(.9), 3.5 * turn(.95), "l")

if reading("dev.ana.complex.winding.never-a-half"):
    knots = (-.95 + .1j, -.8 - .6j, -.1 - .95j, .42 - .55j, .5 + .12j, .72 + .42j, .92 - .05j, 1.1 - .42j,
             1.36 - .05j, 1.15 + .62j, .3 + .95j, -.6 + .72j)

    def wire(t):
        """A smooth closed curve through the knots, for 0 <= t <= 1."""
        k, u = divmod(t * len(knots), 1)
        a, b, c, d = (knots[(int(k) + i) % len(knots)] for i in (-1, 0, 1, 2))
        return b + u * ((c - a) + u * ((2 * a - 5 * b + 4 * c - d) + u * (3 * b - a - 3 * c + d))) / 2

    steps = [wire(k / 1200) for k in range(1201)]
    turns = [cmath.phase(steps[0]) / (2 * math.pi)]
    for z, w in zip(steps, steps[1:]):
        turns.append(turns[-1] + cmath.phase(w / z) / (2 * math.pi))
    crossings = [(k, steps[k].imag < 0) for k in range(1200)
                 if steps[k].real > 0 and (steps[k].imag < 0) != (steps[k + 1].imag < 0)]
    with Fig("ray", 200) as f:
        p = Plane(f, 106, 100, 88)
        p.line(0, 1.62, "h")
        p.curve(wire, 0, 1, "l", 360)
        for t in (.12, .46, .84):
            p.arrow(wire(t - .006), wire(t), "l")
        for k, up in crossings:
            p.dot(steps[k], "a" if up else "c", 3.8)
        p.dot(0, "a"); p.text(0, "0", -10, 5)

    with Fig("graph", 170) as f:
        low = math.floor(turns[0])
        p = Graph(f, 34, 146, 206, 62)
        for n in (0, 1, 2):
            p.line(0, n, 1, n); p.text(0, n, str(n), -12)
        p.curve(lambda t: turns[round(1200 * t)] - low, 0, 1, "l", 300)
        for k, up in crossings:
            p.dot(k / 1200, 1, "a" if up else "c", 3.8)
        for t in (0, 1):
            p.dot(t, turns[1200 * t] - low, "b")

    with Fig("regions", 190) as f:
        p = Plane(f, 88, 95, 50)
        snail = lambda t: (1 + 1.75 * math.cos(t)) * turn(t)
        p.curve(snail, 0, 2 * math.pi, "l", 200)
        p.arrow(snail(1.0), snail(1.04), "l")
        p.text(.4, "2"); p.text(1.75, "1"); p.text(-.75 + 1j, "0")

if reading("dev.ana.fourier.gibbs.getting-worse"):
    saw = lambda n: lambda x: sum(math.sin(2 * math.pi * k * x) / (math.pi * k) for k in range(1, n + 1))
    with Fig("saw", 200) as f:
        p = Graph(f, 24, 166, 1080, 240)
        p.line(0, 0, .205, 0); p.line(0, 0, 0, .62)
        p.line(0, .5, .205, .295, "h"); p.line(0, .5, .205, .5, "h", DASH)
        for n, k in ((5, "l"), (10, "l"), (50, "x")):
            p.curve(saw(n), 0, .2, k, 400)
        p.text(0, .5, "½", -10); p.text(0, 0, "0", 0, 18); p.text(.2, 0, "0.2", 0, 18)

    with Fig("zoom", 190) as f:
        p = Graph(f, 24, 158, 54, 220)
        p.line(0, 0, 4.1, 0); p.line(0, 0, 0, .64); p.line(0, .5, 4.1, .5, "h", DASH)
        for n, k in ((5, "l"), (10, "l"), (50, "x")):
            p.curve(lambda s: saw(n)(s / (2 * n)), 0, 4, k, 300)
        p.text(0, .5, "½", -10)
        for s in range(5):
            p.text(s, 0, str(s), 0, 18)

    with Fig("arch", 170) as f:
        p = Graph(f, 24, 136, 66, 108)
        sinc = lambda u: math.sin(u) / u if u else 1
        for k in range(1, 11):
            a, b = math.pi * (k - 1) / 10, math.pi * k / 10
            h = max(sinc(b), 0)
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (p.at(a, 0), p.at(a, h), p.at(b, h), p.at(b, 0))) + "Z", "wash")
            p.line(a, h, b, h, "x"); p.line(a, 0, a, h, "x")
        p.line(0, 0, 3.3, 0); p.curve(sinc, 0, math.pi)
        p.text(0, 0, "0", 0, 18); p.text(math.pi, 0, "_π_", 0, 18)

if reading("dev.ana.fourier.divergence.half-of-a-small-sum"):
    with Fig("blocks", 180) as f:
        p = Graph(f, 14, 88, 11.6, 62)
        p.line(0, 0, 20, 0)
        for k in range(1, 7):
            p.bar(12 - k, 1 / k, "l"); p.bar(12 + k, -1 / k, "x")
        p.line(12.5, -1.12, 12.5, 1.2, "h", DASH)
        for n, dy in ((0, 18), (6, 18), (18, -8)):
            p.text(n, 0, str(n), 0, dy)
        p.text(12.5, -1.12, "12", 0, 18)

if reading("dev.ana.fourier.lacunary.weighing-with-powers-of-three"):
    with Fig("bars", 280) as f:
        p = Graph(f, 20, 140, 216, 15)
        p.line(0, 0, 1, 0)
        p.curve(lambda x: math.prod(1 + math.cos(2 * math.pi * k * x) for k in (1, 3, 9)), 0, 1, "l", 700)
        p.text(0, 0, "0", 0, 17); p.text(1, 0, "1", 0, 17)
        q = Graph(f, 128, 252, 8.6, 78)
        q.line(-14, 0, 14, 0)
        for used in range(27):
            signs = (used % 3 - 1, used // 3 % 3 - 1, used // 9 - 1)
            q.bar(sum(s * k for s, k in zip(signs, (1, 3, 9))), .5 ** sum(map(abs, signs)), "x")
        for n in (-13, -9, 0, 9, 13):
            q.text(n, 0, str(n).replace("-", "−"), 0, 18)

    with Fig("rough", 170) as f:
        p = Graph(f, 20, 100, 216, 36)
        p.line(0, 0, 1, 0)
        p.curve(lambda x: sum(2 ** -k * math.cos(2 * math.pi * 2 ** k * x) for k in range(10)), 0, 1, "l", 1024)
        p.text(0, 0, "0", 0, 60); p.text(1, 0, "1", 0, 60)

if reading("dev.ana.fourier.carleson.running-intervals"):
    with Fig("running", 250) as f:
        p = Graph(f, 24, 236, 212, 13.6)
        p.line(0, 0, 0, 16.4); p.line(1, 0, 1, 16.4)
        start = 0.0
        for k in range(1, 17):
            a, b, y = start % 1, start % 1 + 1 / k, 16.4 - k
            for u, v in ([(a, b)] if b <= 1 else [(a, 1), (0, b - 1)]):
                p.line(u, y, v, y, "x")
            start += 1 / k
        p.text(0, 0, "0", 0, 14); p.text(1, 0, "1", 0, 14)

    with Fig("largest", 190) as f:
        p = Graph(f, 130, 160, 220, 112)
        p.line(-.5, 0, .5, 0)

        def largest(x, top=200):
            s = best = .25
            for n in range(1, top + 1):
                s += 2 * math.sin(math.pi * n / 4) / (math.pi * n) * math.cos(2 * math.pi * n * x)
                best = max(best, abs(s))
            return best
        p.curve(largest, -.5, .5, "x", 800)
        for u, y, v, z in ((-.5, 0, -.125, 0), (-.125, 1, .125, 1), (.125, 0, .5, 0)):
            p.line(u, y, v, z, "l")
        p.line(-.125, 0, -.125, 1, "h", DASH); p.line(.125, 0, .125, 1, "h", DASH)
        p.text(-.5, 0, "−½", 4, 18); p.text(0, 0, "0", 0, 18); p.text(.5, 0, "½", -4, 18)
        p.text(0, 1, "1", 0, 18)
