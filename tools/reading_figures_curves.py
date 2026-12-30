"""Draw the figures of the readings on curves. Positions are computed from the mathematics.

    python3 tools/reading_figures_curves.py [name of a reading, or a part of it]
"""
import cmath
import math

from reading_figures_linear import Fig, reading
from reading_figures_triangle import DASH, MOSS, WARM, dots, frame, name, poly, ring, seg

SOFT = ' style="stroke:var(--moss);stroke-width:1.2"'
TAU = 2 * math.pi


def way(velocity, a, b, n=400):
    """The places of a road from 0 with this velocity, by Simpson's rule."""
    h, z, out = (b - a) / n, 0, [0]
    for k in range(n):
        t = a + k * h
        z += h / 6 * (velocity(t) + 4 * velocity(t + h / 2) + velocity(t + h))
        out.append(z)
    return out


def fit(zs, x, y, w, h):
    """A frame that puts the points into the box with the corner (x, y)."""
    xs, ys = [complex(z).real for z in zs], [complex(z).imag for z in zs]
    s = min(w / (max(xs) - min(xs)), h / (max(ys) - min(ys)))
    return frame(x + w / 2 - s * (max(xs) + min(xs)) / 2, y + h / 2 + s * (max(ys) + min(ys)) / 2, s)


def close(a, b, e=1e-6):
    assert abs(a - b) < e, (a, b)


def oval(rho):
    return way(lambda t: rho(t) * cmath.exp(1j * t), 0, TAU)


D = "dev.geo.curves."
if reading(D + "wheel.three-drivers"):
    with Fig("drivers", 190, 560) as f:
        for i, (c, n) in enumerate(((0, 2), (1 / 3, 3), (1, 3))):
            zs = way(lambda s: cmath.exp(1j * (math.sin(s) + c * s)), 0, TAU * n, 200 * n)
            close(zs[-1], [2 * 4.80788, 0, -3 * 2.76492][i], 1e-3)
            at = fit(zs, 20 + 190 * i, 14, 140, 150)
            poly(f, at, zs, "h", "", False)
            poly(f, at, zs[:201], "l", MOSS, False)
            dots(f, at, zs[::200], "b", 3)
            dots(f, at, [0], "a", 4.2)
            f.arrow(*at(0), at(0)[0] + 20, at(0)[1], cut=(0, 0))
            f.text(90 + 190 * i, 184, ("cos _s_", "cos _s_ + ⅓", "cos _s_ + 1")[i], size=14)

snail = lambda t: (1 + 2 * math.cos(t)) * cmath.exp(1j * t)
if reading(D + "turn.outer-lane"):
    with Fig("snail", 190) as f:
        at = frame(48, 95, 46)
        poly(f, at, [snail(TAU * k / 200) for k in range(200)], "l", MOSS)
        for t in (0, 1.1, 2.6, math.pi, 3.7, 5.2):
            v = 1j * snail(t) - 2 * math.sin(t) * cmath.exp(1j * t)
            z, u = snail(t), 0.36 * v / abs(v)
            x, y = at(z)
            f.arrow(x, y, *at(z + 1.6 * u), cut=(0, 0))
            f.dot(x, y, "a", 3)
    # The triangle of pairs, with the directions of the chords, for an egg-shaped road that begins at a lowest point.
    with Fig("triangle", 250, 560) as f:
        N = 720
        zs = [2.1 * cmath.exp(1j * t) * (1 + 0.24 * math.cos(3 * t + 0.6)) for t in (TAU * k / N for k in range(N))]
        low = min(range(N), key=lambda k: zs[k].imag)
        zs = zs[low:] + zs[:low]
        zs = [z - zs[0] for z in zs] + [0]
        lens = [0]
        for a, b in zip(zs, zs[1:]):
            lens.append(lens[-1] + abs(b - a))

        def g(s):
            s = s % 1 * lens[-1]
            k = next(i for i in range(N) if lens[i + 1] >= s)
            return zs[k] + (s - lens[k]) / (lens[k + 1] - lens[k]) * (zs[k + 1] - zs[k])

        def psi(s, t):
            v = -(g(0.002) - g(-0.002)) if t - s > 0.998 else g(t + 0.002) - g(s - 0.002) if t - s < 0.002 else g(t) - g(s)
            return v / abs(v)
        at = frame(150, 214, 38)
        poly(f, at, zs[:-1], "l")
        dots(f, at, [0], "a", 4.4)
        p, q = g(0.24), g(0.62)
        for t in (0.2, 0.42, 0.7, 0.88):
            seg(f, at, 0, g(t), "h", DASH)
        seg(f, at, p, q, "l", WARM)
        dots(f, at, [p, q], "b")
        name(f, at, p, "_s_", 12, 6)
        name(f, at, q, "_t_", -13, 0)
        f.line(40, 214, 260, 214, "h")
        ox, oy, S = 330, 222, 196
        T = lambda s, t: (ox + S * s, oy - S * t)
        f.path(f"M{ox} {oy}L{ox} {oy - S}L{ox + S} {oy - S}Z", "wash")
        f.path(f"M{ox} {oy}L{ox + S} {oy - S}", "l", MOSS)
        f.path(f"M{ox} {oy}L{ox} {oy - S}L{ox + S} {oy - S}", "l", WARM)
        for i in range(9):
            for j in range(i, 9):
                s, t = i / 8, j / 8
                u = psi(s, t)
                x, y = T(s, t)
                f.arrow(x - 7 * u.real, y + 7 * u.imag, x + 7 * u.real, y - 7 * u.imag, cut=(0, 0), head=3)
        f.text(ox - 22, oy - S / 2 + 14, "_t_")
        f.text(ox + S / 2, oy - S - 14, "_s_")
        for t in (0.1, 0.3, 0.5, 0.7, 0.9):
            assert psi(0, t).imag >= 0 >= psi(t, 1).imag

if reading(D + "oval.up-once-down-once"):
    with Fig("drift", 170) as f:
        zs = oval(lambda t: 2 + math.cos(t))
        close(zs[-1], math.pi)
        at = fit(zs, 20, 18, 216, 130)
        poly(f, at, zs, "l", MOSS, False)
        seg(f, at, 0, zs[-1], "l", DASH)
        dots(f, at, [0], "a", 4.4)
        dots(f, at, [zs[-1]], "b", 4.4)
        name(f, at, 0, "start", 0, 17, size=13)
        name(f, at, zs[-1], "end", 0, 17, size=13)
    with Fig("waves", 270, 560) as f:
        for row, (rho, cuts) in enumerate(((lambda t: 2 + math.cos(t), (0, math.pi)), (lambda t: 2 + math.cos(2 * t), (0, math.pi / 2, math.pi, 1.5 * math.pi)))):
            oy = 118 + 132 * row
            X = lambda t: 24 + 300 * (t + 0.5) / (TAU + 0.01)
            f.line(18, oy, 332, oy, "h")
            pts = [-0.5 + TAU * k / 160 for k in range(161)]
            f.path("M" + "L".join(f"{X(t):.1f} {oy - 28 * rho(t):.1f}" for t in pts), "l", MOSS)
            if row == 0:
                f.path("M" + "L".join(f"{X(t):.1f} {oy - 56 + 26 * math.sin(t):.1f}" for t in pts), "l", WARM)
                f.line(18, oy - 56, 332, oy - 56, "h")
            for c in cuts:
                f.path(f"M{X(c):.1f} {oy}L{X(c):.1f} {oy - 28 * rho(c):.1f}", "h", DASH)
                f.dot(X(c), oy - 28 * rho(c), "a", 4)
            zs = oval(rho)
            at = fit(zs, 380, oy - 100, 150, 100)
            poly(f, at, zs, "l", MOSS, False)
            if row:
                close(zs[-1], 0)
                dots(f, at, [zs[round(c / TAU * 400)] for c in cuts], "a", 4)
            else:
                dots(f, at, [0], "a", 4)
                dots(f, at, [zs[-1]], "b", 4)

R3 = 1 / math.sqrt(3)


def reuleaux(m=40):
    out = []
    for k in range(3):
        z = R3 * cmath.exp(1j * (TAU * k / 3 + math.pi / 2))
        a = TAU * k / 3 + 1.5 * math.pi
        out += [z + cmath.exp(1j * (a + math.pi / 3 * (j / m - 0.5))) for j in range(m)]
    return out


if reading(D + "rollers.not-round"):
    shape = reuleaux()
    with Fig("square", 150, 560) as f:
        for i, a in enumerate((0, 10, 20, 30)):
            zs = [z * cmath.exp(-1j * math.radians(a)) for z in shape]
            xs, ys = [z.real for z in zs], [z.imag for z in zs]
            close(max(xs) - min(xs), 1, 1e-3)
            close(max(ys) - min(ys), 1, 1e-3)
            zs = [z - complex(min(xs), min(ys)) for z in zs]
            at = frame(27 + 136 * i, 128, 106)
            poly(f, at, zs, "wash")
            poly(f, at, zs, "l", MOSS)
            poly(f, at, [0, 1, 1 + 1j, 1j], "l")
            k = [round(40 * j) for j in range(3)]
            for m in (min(range(120), key=lambda q: zs[q].real), max(range(120), key=lambda q: zs[q].real), min(range(120), key=lambda q: zs[q].imag), max(range(120), key=lambda q: zs[q].imag)):
                dots(f, at, [zs[m]], "a", 3.2)

E = lambda t: 2 * math.cos(t) + 1j * math.sin(t)


def inner(t, d):
    v = math.sqrt(4 * math.sin(t) ** 2 + math.cos(t) ** 2)
    return E(t) + d / v * complex(-math.cos(t), -2 * math.sin(t))


star = lambda t: complex(1.5 * math.cos(t) ** 3, -3 * math.sin(t) ** 3)
ALL = [TAU * k / 360 for k in range(360)]
if reading(D + "centres.star-in-the-park"):
    with Fig("star", 330) as f:
        at = frame(128, 165, 52)
        poly(f, at, [star(t) for t in ALL], "l", WARM)
        for d in (0.25, 1, 2):
            poly(f, at, [inner(t, d) for t in ALL], "h" if d != 1 else "l", MOSS if d == 1 else SOFT)
        poly(f, at, [E(t) for t in ALL], "l")
        for t in ALL:
            v = 4 * math.sin(t) ** 2 + math.cos(t) ** 2
            close(inner(t, v ** 1.5 / 2), star(t))
    with Fig("nested", 260, 560) as f:
        # the road with the curvature growing like e^{s}: circles only
        zs, cs = [0], []
        kap = lambda s: 0.16 * math.exp(0.16 * s)
        th = lambda s: math.exp(0.16 * s)
        zs = way(lambda s: cmath.exp(1j * th(s)), 0, 24, 2400)
        cs = [(zs[k] + 1j * cmath.exp(1j * th(k / 100)) / kap(k / 100), 1 / kap(k / 100)) for k in range(0, 2401, 60)]
        for (c, r), (e, q) in zip(cs, cs[1:]):
            assert abs(c - e) < r - q
        c0, r0 = cs[0]
        at = frame(280 - 119 / r0 * c0.real, 130 + 119 / r0 * c0.imag, 119 / r0)
        for c, r in cs:
            ring(f, at, c, r, "l", SOFT)
    with Fig("cheeks", 250, 560) as f:
        at = frame(280, 226, 52)
        cyc = lambda p: complex(p + math.sin(p), 1 - math.cos(p))
        mid = lambda p: complex(p - math.sin(p), 3 + math.cos(p))
        ps = [-math.pi + TAU * k / 120 for k in range(121)]
        f.path("M" + "L".join("%.1f %.1f" % at(mid(p)) for p in ps[60:]) + "L%.1f %.1f" % at(complex(math.pi, 4)) + "Z", "wash")
        f.path("M" + "L".join("%.1f %.1f" % at(mid(p)) for p in ps[:61]) + "L%.1f %.1f" % at(complex(-math.pi, 4)) + "Z", "wash")
        poly(f, at, [mid(p) for p in ps], "l", "", False)
        poly(f, at, [cyc(p) for p in ps], "l", MOSS, False)
        for p, col in ((0, SOFT), (0.8, SOFT), (1.7, WARM), (-1.3, SOFT)):
            wound = [mid(p * k / 20) for k in range(21)] + [cyc(p)]
            close(sum(abs(b - a) for a, b in zip(wound, wound[1:])), 4, 2e-2)
            poly(f, at, wound, "l", col, False)
            dots(f, at, [cyc(p)], "b" if col == WARM else "a", 5)

if reading(D + "knots.two-full-turns"):
    with Fig("lunes", 200, 560) as f:
        a = math.radians(50)
        at = frame(110, 120, 74)
        u, v = 1, cmath.exp(1j * a)
        seg(f, at, -1.1, 0, "l", MOSS)
        seg(f, at, 0, 1.1 * v, "l", WARM)
        seg(f, at, 0, 1.1, "h", DASH)
        ring(f, at, 0, 0.42, "l", "", 0, 50)
        dots(f, at, [0], "a")
        name(f, at, 0.62 * cmath.exp(0.5j * a), "_α_", 0, 5)
        name(f, at, -0.6, "_u_", 0, -9)
        name(f, at, 0.7 * v, "_v_", -11, -4)
        # The sphere seen a little from the side of the common axis of the four slices.
        tilt = math.radians(62)
        at = frame(400, 90, 78)

        def see(x, y, z):
            return complex(x, y * math.sin(tilt) + z * math.cos(tilt)), z * math.sin(tilt) - y * math.cos(tilt)
        great = lambda b: [see(math.cos(b) * math.sin(t), math.sin(b) * math.sin(t), math.cos(t)) for t in (math.pi * k / 60 for k in range(61))]
        # a direction e has different signs with u and v if its angle lies between those of the two planes: 90°..90°+α and opposite
        for b0 in (math.pi / 2, 1.5 * math.pi):
            cells = []
            for i in range(12):
                for j in range(60):
                    p = [see(math.cos(b) * math.sin(t), math.sin(b) * math.sin(t), math.cos(t)) for b, t in ((b0 + a * i / 12, math.pi * j / 60), (b0 + a * (i + 1) / 12, math.pi * j / 60), (b0 + a * (i + 1) / 12, math.pi * (j + 1) / 60), (b0 + a * i / 12, math.pi * (j + 1) / 60))]
                    if all(q[1] >= -0.02 for q in p):
                        cells.append("M" + "L".join("%.1f %.1f" % at(q[0]) for q in p) + "Z")
            if cells:
                f.path("".join(cells), "tone", ' style="fill:var(--moss-soft);stroke:none"')
        for b, col in ((math.pi / 2, MOSS), (math.pi / 2 + a, WARM), (1.5 * math.pi, MOSS), (1.5 * math.pi + a, WARM)):
            poly(f, at, [q for q, z in great(b) if z >= 0], "l", col, False)
        ring(f, at, 0, 1)
        q = see(math.cos(math.pi / 2 + a / 2) * math.sin(.36), math.sin(math.pi / 2 + a / 2) * math.sin(.36), math.cos(.36))[0]
        name(f, at, q, "_α_", 0, 5)
        for b, s in ((1.5 * math.pi, "⟂ _u_"), (1.5 * math.pi + a, "⟂ _v_")):
            q = [q for q, z in great(b) if z >= 0][-1]
            name(f, at, 1.16 * q / abs(q), s, 6 if b < 5 else 14, 5)
    with Fig("trefoil", 200) as f:
        at = frame(95, 92, 27)
        T = lambda t: (math.sin(t) + 2 * math.sin(2 * t), math.cos(t) - 2 * math.cos(2 * t), -math.sin(3 * t))
        flat = lambda t: complex(*T(t)[:2])
        N = 1200
        zs = [flat(TAU * k / N) for k in range(N)]
        # the three crossings, each as a pair of parameters with the lower one first
        found = []
        for i in range(N):
            for j in range(i + 40, N):
                if abs(zs[i] - zs[j]) < 0.012 and j - i < N - 40 and all(abs(i - p) + abs(j - q) > 20 for p, q in found):
                    found.append((i, j))
        assert len(found) == 3, found
        under = sorted(i if T(TAU * i / N)[2] < T(TAU * j / N)[2] else j for i, j in found)
        for n, col in enumerate((MOSS, WARM, "")):
            p, q = under[n], under[(n + 1) % 3]
            q += N if q < p else 0
            part = [zs[k % N] for k in range(p, q + 1)]
            part = [z for z in part if abs(z - part[0]) > 0.3 and abs(z - part[-1]) > 0.3]
            poly(f, at, part, "l", col, False)
            # in the middle of the outer loop, inside it
            m = max(part, key=abs)
            name(f, at, m * (1 - 0.5 / abs(m)), str(n), 0, 5)
    with Fig("untangle", 230, 560) as f:
        H = [0, .5, 1, 1.5, 2, 2.5, 3, 3.5, 4]
        ph = lambda h: 1.1 * TAU * min(max((h - 0.5) / 3, 0), 1)
        w = lambda h: 0.9 * min(h, 0.5, 4 - h) / 0.5 * (1 + 0.35 * math.sin(2 * h))
        m = lambda h: 0.5 * math.sin(1.3 * h)
        arm = lambda h, s: (m(h) + s * w(h) * math.cos(ph(h)), h, s * w(h) * math.sin(ph(h)))
        at = frame(130, 212, 48)
        P = lambda q: complex(q[0], q[1] + 0.22 * q[2])
        level = (0.72, 2, 3.28)
        for h in level:
            f.path("M%.1f %.1fL%.1f %.1fL%.1f %.1fL%.1f %.1fZ" % (*at(complex(-1.7, h - .3)), *at(complex(1.2, h - .3)), *at(complex(1.8, h + .3)), *at(complex(-1.1, h + .3))), "wash")
        hs = [4 * k / 28 for k in range(29)]
        for s, col in ((1, MOSS), (-1, WARM)):
            # Where the arms cross, the one farther away is interrupted. The eye is in front and a little above, so the smaller depth is nearer.
            run, fine = [], [4 * k / 400 for k in range(401)]
            for h in fine:
                p = P(arm(h, s))
                hid = 0.3 < h < 3.7 and any(abs(p - P(arm(g, -s))) < 0.11 and arm(g, -s)[2] < arm(h, s)[2] - .2 for g in fine)
                if hid and len(run) > 12:
                    poly(f, at, run, "l", col, False)
                run = [] if hid else run + [p]
            poly(f, at, run, "l", col, False)
            dots(f, at, [P(arm(h, s)) for h in level], "a" if s > 0 else "b")
        dots(f, at, [P(arm(0, 1)), P(arm(4, 1))], "c", 4.5)
        f.arrow(246, 116, 320, 116)
        at = frame(430, 212, 48)
        for h in level:
            f.path("M%.1f %.1fL%.1f %.1fL%.1f %.1fL%.1f %.1fZ" % (*at(complex(-2.2, h - .3)), *at(complex(1.9, h - .3)), *at(complex(2.4, h + .3)), *at(complex(-1.7, h + .3))), "wash")
        for s, col in ((1, MOSS), (-1, WARM)):
            poly(f, at, [0, 2 * s + 2j, 4j], "l", col, False)
            dots(f, at, [complex(s * min(h, 4 - h), h) for h in level], "a" if s > 0 else "b")
        dots(f, at, [0, 4j], "c", 4.5)
