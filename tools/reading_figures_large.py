"""Draw the figures of the readings on integrals with one large number in them. All curves are computed.

    python3 tools/reading_figures_large.py
"""
import cmath
import math

from reading_figures_fixed import Fig, poly, reading


def curve(f, g, X, Y, a, b, k="l", n=160):
    poly(f, [(X(a + (b - a) * i / n), Y(g(a + (b - a) * i / n))) for i in range(n + 1)], k)


def walk(phase, a, b, n):
    z, out, h = 0j, [0j], (b - a) / n
    for i in range(n):
        z += h * cmath.exp(1j * phase(a + (i + .5) * h))
        out.append(z)
    return out


def airy(x):
    f, g, s, t = 1, x, 1, x
    for k in range(1, 90):
        s *= x ** 3 / ((3 * k - 1) * 3 * k)
        t *= x ** 3 / (3 * k * (3 * k + 1))
        f, g = f + s, g + t
    return .3550280538878172 * f - .2588194037928068 * g


def main():
    reading("dev.ana.asymptotics.laplace.copy-of-a-copy")
    with Fig("needle", 196) as f:
        X, Y = lambda t: 128 + 27 * t, lambda b: 92 - 80 * b
        f.line(10, 92, 246, 92, "h")
        for n in (1, 4, 16, 64):
            curve(f, lambda t: (1 + t * t) ** -n, X, Y, -4.3, 4.3, "m" if n == 64 else "l", 300)
        Z = lambda b: 186 - 72 * b
        f.line(10, 186, 246, 186, "h")
        for n in (4, 16, 64):
            curve(f, lambda u: (1 + u * u / n) ** -n, X, Z, -4.3, 4.3, "m" if n == 64 else "l", 200)

    reading("dev.ana.asymptotics.edge.just-past-the-border")
    with Fig("edges", 96) as f:
        for left, g, a in ((8, lambda u: math.exp(-u * u), -1), (100, lambda u: math.exp(-u), 0), (178, lambda u: math.exp(-u * u), 0)):
            w = 72 if a else 66
            X, Y = (lambda u, L=left, a=a, w=w: L + w * (u + 2.2) / 4.4 if a else L + w * u / 3), lambda b: 82 - 68 * b
            lo, hi = (-2.2, 2.2) if a else (0, 3)
            f.line(left, 82, left + w, 82, "h")
            if not a:
                f.line(left, 82, left, 14, "h")
            curve(f, g, X, Y, lo, hi, "m", 80)

    reading("dev.ana.asymptotics.involutions.who-is-watching")
    with Fig("hill", 116) as f:
        X, Y = lambda x: 24 + 17.5 * x, lambda b: 98 - 82 * b
        f.line(10, 98, 250, 98, "h")
        for n in (4, 25, 100):
            h = lambda x: n * math.log1p(x) - x * x / 2
            r = math.sqrt(n + .25) - .5
            curve(f, lambda x: math.exp(h(x) - h(r)), X, Y, max(-.8, r - 3.1), r + 3.1, "m" if n == 100 else "l")
            f.line(X(r), 98, X(r), 103)

    reading("dev.ana.asymptotics.stationary-phase.thirteen-metres")
    with Fig("spiral", 236) as f:
        way = walk(lambda t: math.pi / 360 * t * t, 0, 48, 2400)
        P = lambda z: (16 + 20 * z.real, 220 - 20 * z.imag)
        poly(f, [P(z) for z in way[::8]], "m")
        c = math.sqrt(90) * cmath.exp(1j * math.pi / 4)
        f.line(*P(0), *P(c), "h")
        f.dot(*P(0), "a", 4), f.dot(*P(c), "b", 4)

    reading("dev.ana.asymptotics.van-der-corput.wheel-to-the-left")
    with Fig("drift", 84) as f:
        z, pts, n = 0j, [], 200
        for i in range(4 * n + 1):
            pts.append(z)
            x = (i + .5) * 2 * math.pi / n
            z += 2 * math.pi / n * (2 + math.cos(x)) / 3 * cmath.exp(1j * x)
        P = lambda z: (58 + 33 * z.real, 70 - 33 * z.imag)
        poly(f, [P(z) for z in pts], "m")
        f.dot(*P(0), "a", 4), f.dot(*P(pts[-1]), "b", 4)

    reading("dev.ana.asymptotics.saddle.twenty-steps-home")
    with Fig("pass", 216) as f:
        # Lines of equal height of |1/z + 1 + z|, followed in small steps at right angles to the gradient.
        g = lambda z: math.log(abs(1 / z + 1 + z))
        P = lambda z: (128 + 150 * (z.real - 1), 108 - 150 * z.imag)
        inside = lambda z: abs(z.real - 1) < .72 and abs(z.imag) < .66

        def grad(z, e=1e-5):
            return complex(g(z + e) - g(z - e), g(z + 1j * e) - g(z - 1j * e)) / (2 * e)

        def level(c, z):
            for _ in range(30):
                d = grad(z)
                z -= (g(z) - c) * d / abs(d) ** 2
            for sign in (1, -1):
                w, pts = z, []
                while inside(w) and len(pts) < 900:
                    pts.append(P(w))
                    d = grad(w)
                    w += sign * .006j * d / abs(d)
                    d = grad(w)
                    w -= (g(w) - c) * d / abs(d) ** 2
                if len(pts) > 2:
                    poly(f, pts[::3] + [pts[-1]], "l")

        top = math.log(3)
        for x in (.45, .6, .75, 1.3, 1.5, 1.68):
            level(math.log(1 / x + 1 + x), x)
        for t in (.25, .42, .58):
            for s in (1, -1):
                level(math.log(1 + 2 * math.cos(t)), cmath.exp(1j * s * t))
        assert g(1) == top
        poly(f, [P(cmath.exp(1j * (i - 40) / 40 * .7)) for i in range(81)], "m")
        f.dot(*P(1), "b", 4.4)
        f.text(36, 112, "up", size=14), f.text(187, 112, "up", size=14)
        f.text(176, 32, "down", size=14), f.text(176, 196, "down", size=14)

    reading("dev.ana.asymptotics.airy.inside-the-rainbow")
    with Fig("brightness", 130) as f:
        X, Y = lambda x: 12 + 19.4 * (x + 8.4), lambda y: 116 - 340 * y
        f.line(10, 116, 248, 116, "h"), f.line(X(0), 8, X(0), 120, "h")
        curve(f, lambda x: 1 / (2 * math.pi * math.sqrt(-x)), X, Y, -8.4, -.26, "h", 120)
        curve(f, lambda x: airy(x) ** 2, X, Y, -8.4, 3.7, "m", 300)

    reading("dev.ana.asymptotics.liouville-green.turning-the-peg")
    with Fig("octave", 126) as f:
        w = lambda t: 1 + t * t * (3 - 2 * t)
        n, lam = 6000, 2 * math.pi * 12 / 1.5
        X, Y = lambda t: 12 + 232 * t, lambda u: 63 - 52 * u
        u, v, pts = 1, 0, []
        for i in range(n + 1):
            pts.append((X(i / n), Y(u)))
            k = w((i + .5) / n)
            c, s = math.cos(lam * k / n), math.sin(lam * k / n)
            u, v = u * c + v / k * s, v * c - u * k * s
        for s in (1, -1):
            curve(f, lambda t: s / math.sqrt(w(t)), X, Y, 0, 1, "h", 80)
        poly(f, pts[::10], "m")


if __name__ == "__main__":
    main()
