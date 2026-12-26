"""Draw the figures of the readings on motions that are held at both ends.
Every shape is computed from its equation.

    python3 tools/reading_figures_ends.py [name of a reading, or a part of it]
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

    def __init__(self, f, left, base, sx, sy, upright=False):
        self.f, self.left, self.base, self.sx, self.sy, self.upright = f, left, base, sx, sy, upright

    def at(self, x, y):
        if self.upright:  # x runs upwards and y to the right
            return self.left + self.sy * y, self.base - self.sx * x
        return self.left + self.sx * x, self.base - self.sy * y

    def curve(self, g, a, b, k="l", n=80, more=""):
        pts = [self.at(a + (b - a) * i / n, g(a + (b - a) * i / n)) for i in range(n + 1)]
        self.f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k, ' fill="none"' + more)

    def line(self, x, y, u, v, k="h", more=""):
        self.curve(lambda t: y + (v - y) * ((t - x) / (u - x)), x, u, k, 1, more) if u != x else self.f.path(
            "M{} {}L{} {}".format(*map(n1, self.at(x, y) + self.at(u, v))), k, more)

    def dot(self, x, y, k="a", r=4):
        self.f.dot(*self.at(x, y), k, r)

    def text(self, x, y, s, dx=0, dy=5, at="middle", size=None):
        a, b = self.at(x, y)
        self.f.text(a + dx, b + dy, s, at, size)


if reading("dev.ana.ends.green.two-places"):
    low = lambda x: math.log(1 + 7 * x)
    high = lambda x: math.log(8) - low(x)
    G = lambda x, s: low(min(x, s)) * high(max(x, s)) / math.log(8)
    P, Q = 1 / 7, 3 / 7
    assert abs(G(P, Q) - math.log(2) / 3) < 1e-12 and abs(G(Q, P) - G(P, Q)) < 1e-12
    with Fig("places", 250) as f:
        for left, s, m in ((48, P, Q), (176, Q, P)):
            g = Graph(f, left, 228, 206, 92, upright=True)
            g.line(0, 0, 1, 0, "h", DASH)
            for x in (0, 1):
                g.line(x, -.2, x, .75, "h")
            g.curve(lambda x: G(x, s), 0, s, "l", 40)
            g.curve(lambda x: G(x, s), s, 1, "l", 60)
            g.line(m, 0, m, G(m, s), "x"); g.dot(s, G(s, s), "a")
            x, y = g.at(s, 0)
            f.arrow(x - 34, y, x + 2, y, 0, "l", (0, 0))
    with Fig("shapes", 170) as f:
        g = Graph(f, 28, 140, 200, 54)
        g.line(0, 0, 1, 0)
        g.curve(low, 0, 1, "l"); g.curve(high, 0, 1, "x")
        g.text(.8, low(.8), "_u_₁", 0, 20); g.text(.8, high(.8), "_u_₂", 6, -6)
        g.text(0, 0, "floor", 0, 20); g.text(1, 0, "ceiling", -4, 20)
    with Fig("shots", 176) as f:
        g = Graph(f, 28, 96, 200, 128)
        g.line(0, 0, 1, 0)
        for m in (-1.2, -.3, .6, 1.4, 2.0):
            u = lambda x: (math.cos(math.pi * x) - 1) / math.pi ** 2 + m / math.pi * math.sin(math.pi * x)
            assert abs(u(1) + 2 / math.pi ** 2) < 1e-12
            g.curve(u, 0, 1, "l")
        g.dot(0, 0, "a"); g.dot(1, 0, "c"); g.dot(1, -2 / math.pi ** 2, "x")
        g.text(0, 0, "0", -12); g.text(1, 0, "1", 13)


def shot(lam, p, w=lambda x: 1.0, start=(1.0, 0.0), a=0.0, b=1.0, n=800):
    """Solve -(p u')' = lam w u from (p u', u) = start at a. Returns the points (x, p u', u); classical Runge-Kutta."""
    h, x, (v, u), out = (b - a) / n, a, start, [(a, *start)]
    f = lambda x, v, u: (-lam * w(x) * u, v / p(x))
    for _ in range(n):
        k1 = f(x, v, u)
        k2 = f(x + h / 2, v + h / 2 * k1[0], u + h / 2 * k1[1])
        k3 = f(x + h / 2, v + h / 2 * k2[0], u + h / 2 * k2[1])
        k4 = f(x + h, v + h * k3[0], u + h * k3[1])
        v += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        u += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        x += h
        out.append((x, v, u))
    return out


def turns(path):
    """The angle of (p u', u) at the end of the path, in half turns, followed without a jump."""
    t = math.atan2(path[0][2], path[0][1])
    for _, v, u in path:
        t += math.remainder(math.atan2(u, v) - t, 2 * math.pi)
    return t / math.pi


rope = lambda x: 1 / 7 + x
trace = lambda f, pts, k="l", more="": f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k, ' fill="none"' + more)

if reading("dev.ana.ends.tones.half-turns"):
    with Fig("miss", 380) as f:
        for i, (lam, name) in enumerate(((2, "2"), (5.0346, "5.03"), (12, "12"), (20.519, "20.52"), (30, "30"))):
            pts = shot(lam, rope)
            top = max(abs(u) for _, _, u in pts)
            y0 = 44 + 74 * i
            f.path(f"M52 {y0}H222", "h")
            hit = abs(pts[-1][2]) < 1e-3 * top
            trace(f, [(52 + 170 * x, y0 - 30 * u / top) for x, _, u in pts[::8]], "x" if hit else "l")
            f.dot(222, y0 - 30 * pts[-1][2] / top, "a" if hit else "c", 3.6)
            f.text(40, y0 + 5, name, "end", 13)
    with Fig("plane", 190) as f:
        pts = shot(20.519, rope)
        s = 88 / max(abs(v) for _, v, _ in pts)
        t = 72 / max(abs(u) for *_, u in pts)
        P = [(118 + s * v, 96 - t * u) for _, v, u in pts]
        f.path("M10 96H246M118 180V12", "h")
        trace(f, P[::8], "l")
        i = 150
        f.line(118, 96, *P[i], "x"); f.dot(*P[i], "x", 3); f.dot(*P[0], "a"); f.dot(*P[-1], "c")
        f.text(246, 90, "_pu′_", "end"); f.text(126, 20, "_u_", "start")
    with Fig("arrival", 190) as f:
        g = Graph(f, 60, 160, 2.6, 36)
        g.line(-10, 0, 62, 0); g.line(0, 0, 0, 3.6)
        for k in (1, 2, 3):
            g.line(-10, k, 62, k, "h", DASH); g.text(-10, k, str(k), -12)
        data = [(lam, turns(shot(lam, rope))) for lam in range(-10, 61, 2)]
        assert all(q[1] > p[1] > 0 for p, q in zip(data, data[1:]))
        trace(f, [g.at(*d) for d in data], "l")
        for k, lam in ((1, 5.0346), (2, 20.519), (3, 46.346)):
            assert abs(turns(shot(lam, rope)) - k) < 1e-3
            g.dot(lam, k, "a")
        for lam in (0, 20, 40, 60):
            g.text(lam, 0, str(lam), 0, 20, size=13)
    with Fig("drum", 190) as f:
        x0, y0, a = 48, 12, 160
        f.box(x0, y0 + a / 3, a, a / 3, "wash", 0)
        f.box(x0, y0, a, a, 'l" fill="none', 0)
        f.path(f"M{x0} {n1(y0 + a / 3)}H{x0 + a}M{x0} {n1(y0 + 2 * a / 3)}H{x0 + a}", "x")
        for i, c in enumerate("+−+"):
            f.text(x0 + a / 2, y0 + a * (2 * i + 1) / 6 + 6, c)
