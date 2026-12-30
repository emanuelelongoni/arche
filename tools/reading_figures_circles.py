"""Draw the figures of the readings on circles. Positions are computed from the mathematics.

    python3 tools/reading_figures_circles.py [name of a reading, or a part of it]
"""
import cmath
import math

from reading_figures_linear import Fig, reading
from reading_figures_triangle import DASH, MOSS, WARM, circum, dots, frame, name, poly, ring, seg

SOFT = ' style="stroke:var(--moss);stroke-width:1.2"'


def disc(f, at, c, r, k="h", more="", fill=True):
    """A circle, lightly filled."""
    zs = [c + r * cmath.exp(2j * math.pi * i / 60) for i in range(60)]
    if fill:
        poly(f, at, zs, "wash")
    poly(f, at, zs, k, more)


def inv(z, c=0, r=1.0):
    return c + r * r / (z - c).conjugate()


def inv_circle(a, s, c=0, r=1.0):
    """Centre and radius of the image of a circle that does not go through c."""
    k = r * r / (abs(a - c) ** 2 - s * s)
    return c + k * (a - c), abs(k) * s


def close(a, b, e=1e-9):
    assert abs(a - b) < e, (a, b)


D = "dev.geo.circles."
if reading(D + "keeps.chain-of-coins"):
    chain = [inv_circle(-0.25 + 0.5j * n, 0.25, -1) for n in range(-7, 8)]
    for n, (c, r) in zip(range(-7, 8), chain):
        close(r, 1 / (n * n + 2))
        close(abs(c) + r, 1)
    with Fig("chain", 236) as f:
        at = frame(128, 118, 108)
        for n, (c, r) in zip(range(-7, 8), chain):
            disc(f, at, c, r)
            if 0 <= n <= 4:
                name(f, at, c, str(n * n + 2), 0, 5 if n < 3 else 4, size=[18, 16, 13, 10, 8][n])
        disc(f, at, -0.5, 0.5, "l", fill=False)
        ring(f, at, 0, 1)
        name(f, at, -0.5, "2", 0, 6, size=18)
    with Fig("stack", 236) as f:
        at = frame(78, 112, 66)
        for c, r in chain:
            disc(f, at, c, r)
        ring(f, at, 0, 1, "l", MOSS)
        ring(f, at, -0.5, 0.5, "l", MOSS)
        dots(f, at, [-1], "a")
        at = frame(208, 112, 100)
        for n in range(-2, 3):
            disc(f, at, 0.5j * n, 0.25)
            name(f, at, 0.5j * n, str(n).replace("-", "−"), 0, 4, size=12)
        for x in (-0.25, 0.25):
            seg(f, at, x - 1.05j, x + 1.05j, "l", MOSS)

if reading(D + "four.three-marks"):
    with Fig("angles", 156) as f:
        for ox, t3, t4, sums in ((64, 60, 130, 0), (192, 75, 290, 180)):
            at = frame(ox, 78, 48)
            z1, z2, z3, z4 = (cmath.exp(1j * math.radians(t)) for t in (205, 335, t3, t4))
            a3, a4 = (abs(math.degrees(cmath.phase((z1 - z) / (z2 - z)))) for z in (z3, z4))
            close(a3 + a4 if sums else a3 - a4, sums, 1e-6)
            ring(f, at, 0, 1, "h")
            seg(f, at, z1, z2)
            for z, col in ((z3, MOSS), (z4, WARM)):
                seg(f, at, z1, z, "l", col)
                seg(f, at, z, z2, "l", col)
            dots(f, at, [z1, z2, z3, z4])
            for z, s in ((z1, "1"), (z2, "2"), (z3, "3"), (z4, "4")):
                name(f, at, 1.2 * z, s, 0, 5, size=13)
    with Fig("cube", 200) as f:
        low = {"∞": (62, 160), "a": (150, 160), "f": (194, 122), "b": (106, 122)}
        high = {"c": (62, 72), "e": (150, 72), "m": (194, 34), "d": (106, 34)}
        L, H = list(low.values()), list(high.values())
        f.path("M" + "L".join(f"{x} {y}" for x, y in H) + "Z", "wash")
        for i in range(4):
            back = i == 3 or i == 2
            f.path(f"M{L[i][0]} {L[i][1]}L{L[(i + 1) % 4][0]} {L[(i + 1) % 4][1]}", "h" if back else "l", DASH if back else "")
            f.path(f"M{H[i][0]} {H[i][1]}L{H[(i + 1) % 4][0]} {H[(i + 1) % 4][1]}", "l")
            f.path(f"M{L[i][0]} {L[i][1]}L{H[i][0]} {H[i][1]}", "h" if i == 3 else "l", DASH if i == 3 else "")
        for q, (x, y) in {**low, **high}.items():
            f.dot(x, y, "a", 3.6)
            f.text(x + (-13 if x < 110 else 13), y + (15 if q in "∞af" else -4), q)

R, r, d = 6, 1, 1
zz = 18 + 12 * math.sqrt(2)
AA, ra = inv_circle(0, R, zz, 30)
BB, rb = inv_circle(d, r, zz, 30)
close(AA, BB)
if reading(D + "beads.four-in-a-ring"):
    img = [(AA + (ra + rb) / 2 * cmath.exp(0.5j * math.pi * j), (ra - rb) / 2) for j in range(4)]
    four = [inv_circle(c, s, zz, 30) for c, s in img]
    assert sorted(round(s, 9) for _, s in four) == [2, 2.4, 2.4, 3]
    with Fig("four", 150) as f:
        for at, big, small, bs in ((frame(66, 75, 10), (0, R), (d, r), four), (frame(192 - 60 / ra * AA.real, 75, 60 / ra), (AA, ra), (BB, rb), img)):
            for c, s in bs:
                disc(f, at, c, s)
            ring(f, at, *big)
            disc(f, at, *small, "l", MOSS)
        for c, s in four:
            name(f, frame(66, 75, 10), c, {3: "3", 2: "2"}.get(round(s, 6), "2.4"), 0, 4, size=11)
    with Fig("moved", 150) as f:
        # A milder example, in which the point outside of the ring is not far away.
        R1, r1, d1 = 16, 5, 7
        close((8 - d1) * (32 - d1), r1 * r1)
        at = frame(86, 75, 4.3)
        ring(f, at, 0, R1)
        disc(f, at, d1, r1, "l", MOSS)
        seg(f, at, -18, 38, "h", DASH)
        dots(f, at, [0, d1], "c")
        dots(f, at, [8, 32], "b")
        name(f, at, 8, "z", 5, -7)
        name(f, at, 32, "z′", 0, -9)
        name(f, at, 0, "0", 0, 16, size=12)
        name(f, at, d1, "δ", -2, 16, size=12)

if reading(D + "number.six-beads-twice"):
    A6, r6 = inv_circle(0, 10, 30, 12 * math.sqrt(5))
    B6, s6 = inv_circle(3, 3, 30, 12 * math.sqrt(5))
    close(A6, B6)
    close(r6, 9)
    close(s6, 3)
    img = [(A6 + 6 * cmath.exp(1j * math.pi * j / 3), 3) for j in range(6)]
    six = [inv_circle(c, s, 30, 12 * math.sqrt(5)) for c, s in img]
    with Fig("six", 150) as f:
        for at, big, small, bs, text in ((frame(66, 75, 6), (0, 10), (3, 3), six, ("10", "3")), (frame(192 - 6 * A6.real, 75, 6), (A6, 9), (A6, 3), img, ("9", "3"))):
            for c, s in bs:
                disc(f, at, c, s)
            ring(f, at, *big)
            disc(f, at, *small, "l", MOSS)
            dots(f, at, [big[0]], "c", 2.4)
            name(f, at, small[0], text[1], 6 if small[0] != big[0] else 0, 5 if small[0] != big[0] else -4, size=12)

if reading(D + "vectors.circle-and-line"):
    with Fig("three", 176) as f:
        top = [frame(44, 46, 30), frame(128, 46, 30), frame(212, 46, 30)]
        low = [frame(44, 132, 30), frame(128, 132, 30), frame(212, 132, 30)]
        ring(f, top[0], -0.4, 0.8, "l", MOSS); ring(f, top[0], 0.45, 0.7, "l", WARM)
        ring(f, top[1], 0, 1.1, "l", MOSS); ring(f, top[1], 0.5, 0.6, "l", WARM)
        ring(f, top[2], -0.55, 0.6, "l", MOSS); ring(f, top[2], 0.85, 0.45, "l", WARM)
        # the angle of the two circles that cross
        g = (0.64 + 0.49 - 0.85 ** 2) / (2 * 0.8 * 0.7)
        t = math.acos(abs(g)) / 2
        for s, col in ((1, MOSS), (-1, WARM)):
            z = 1.15 * cmath.exp(1j * (math.pi / 2 + s * t))
            seg(f, low[0], -z, z, "l", col)
        for x, col in ((-0.35, MOSS), (0.35, WARM)):
            seg(f, low[1], x - 1.1j, x + 1.1j, "l", col)
        g = abs((0.36 + 0.2025 - 1.96) / (2 * 0.6 * 0.45))
        rho = g + math.sqrt(g * g - 1)
        ring(f, low[2], 0, 1.15, "l", MOSS); ring(f, low[2], 0, 1.15 / rho, "l", WARM)

if reading(D + "radii.never-a-quarter"):
    with Fig("gap", 214) as f:
        P, rs = [0, 5, None], [3, 2, 2.4]
        a, b, c = rs
        x = ((a + c) ** 2 - (b + c) ** 2 + (a + b) ** 2) / (2 * (a + b))
        P[2] = complex(x, math.sqrt((a + c) ** 2 - x * x))
        ks = [1 / s for s in rs]
        root = 2 * math.sqrt(ks[0] * ks[1] + ks[1] * ks[2] + ks[2] * ks[0])
        both = []
        for sg in (1, -1):
            k = sum(ks) + sg * root
            # the centre from two linear equations: |u - P|^2 = (1/k + s)^2
            rho = 1 / k
            def rhs(i):
                return (abs(P[i]) ** 2 - abs(P[0]) ** 2 - (rho + rs[i]) ** 2 + (rho + rs[0]) ** 2) / 2
            v, w = P[1] - P[0], P[2] - P[0]
            det = v.real * w.imag - v.imag * w.real if isinstance(v, complex) else v * w.imag
            v = complex(v)
            u = complex((rhs(1) * w.imag - rhs(2) * v.imag) / det, (v.real * rhs(2) - w.real * rhs(1)) / det)
            for i in range(3):
                close(abs(u - P[i]), abs(rho + rs[i]), 1e-6)
            both.append((u, abs(rho)))
        T = [P[0] + (P[1] - P[0]) * 3 / 5, P[1] + (P[2] - P[1]) * 2 / 4.4, P[0] + (P[2] - P[0]) * 3 / 5.4]
        o = circum(*T)
        s = 100 / both[1][1]
        at = frame(128 - s * both[1][0].real, 107 + s * both[1][0].imag, s)
        for p, q in zip(P, rs):
            disc(f, at, p, q)
        for u, q in both:
            ring(f, at, u, q, "l", WARM)
        ring(f, at, o, abs(o - T[0]), "l", MOSS + DASH)
        dots(f, at, T, "a", 3)

if reading(D + "balls.always-six"):
    with Fig("ring", 208) as f:
        # The plane x = 0 halfway between the two large balls: heights measured from the small ball's side.
        ks = [24, 19, 9, 4, 9, 19]
        # A ball that touches both large balls has its centre at the distance q with q^2 + 1 = (1 + s)^2.
        q = lambda s: math.sqrt((1 + s) ** 2 - 1)
        C, c0 = q(1 / 12), 1 / 12
        pts = []
        for j, k in enumerate(ks):
            s = 1 / k
            Q = q(s)
            x = (Q * Q + C * C - (s + c0) ** 2) / (2 * C)
            y = math.sqrt(max(0, Q * Q - x * x)) * (1 if j < 3 else -1)
            pts.append((complex(y, x), s))
        for i in range(6):
            close(abs(pts[i][0] - pts[(i + 1) % 6][0]), pts[i][1] + pts[(i + 1) % 6][1], 1e-6)
        at = frame(76, 200, 186)
        for (z, s), k in zip(pts, ks):
            disc(f, at, z, s)
            name(f, at, z, str(k), 0, 4, size=14 if k < 15 else 10)
        disc(f, at, 1j * C, c0, "l", MOSS)
        name(f, at, 1j * C, "12", 0, 4, size=12)
        dots(f, at, [0], "b", 3)
        at = frame(196, 104, 2)
        for j, k in enumerate(ks):
            z = 20 * cmath.exp(1j * math.pi * j / 3)
            close(14 + 10 * math.cos(math.pi * j / 3), k)
            seg(f, at, 0, z, "l", MOSS)
            name(f, at, 1.32 * z, str(k), 0, 4, size=11)
    with Fig("walls", 132) as f:
        at = frame(66, 66, 15)
        disc(f, at, 0, 1, "l", MOSS)
        for j in range(6):
            disc(f, at, 2 * cmath.exp(1j * math.pi * j / 3), 1)
        at = frame(196, 66, 15)
        for x in (-2, 0, 2):
            disc(f, at, x, 1, "l" if x == 0 else "h", MOSS if x == 0 else "")
        for y in (-1, 1):
            seg(f, at, -3.8 + 1j * y, 3.8 + 1j * y, "l", WARM)
        f.text(66, 126, "from above", size=12)
        f.text(196, 126, "from the side", size=12)

if reading(D + "maps.everything-moved"):
    with Fig("net", 138) as f:
        at = frame(66, 69, 28)
        for k in range(-2, 3):
            seg(f, at, complex(k, -2.1) / 1, complex(k, 2.1), "h" if k else "l", MOSS if k == 0 else "")
            seg(f, at, complex(-2.1, k), complex(2.1, k), "h" if k else "l", WARM if k == 0 else "")
        dots(f, at, [1], "a")
        at = frame(192, 69, 32)
        for k in (-2, -1, 1, 2):
            ring(f, at, 1 / (2 * k), 1 / (2 * abs(k)), "h")
            ring(f, at, -1j / (2 * k), 1 / (2 * abs(k)), "h")
        for k in (-0.5, 0.5):
            ring(f, at, 1 / (2 * k), 1, "h")
            ring(f, at, -1j / (2 * k), 1, "h")
        seg(f, at, -2.1j, 2.1j, "l", MOSS)
        seg(f, at, -1.98, 1.98, "l", WARM)
        dots(f, at, [1], "a")

if reading(D + "globe.home-in-four"):
    with Fig("globe", 190) as f:
        tilt = 0.36
        ca, sa = math.cos(0.42), math.sin(0.42)
        eye = lambda x, y, t: complex(ca * x + sa * y, t * math.cos(tilt) + (-sa * x + ca * y) * math.sin(tilt))
        deep = lambda x, y, t: (-sa * x + ca * y) * math.cos(tilt) - t * math.sin(tilt)
        at = frame(100, 96, 62)
        lift = lambda z: (2 * z.real / (1 + abs(z) ** 2), 2 * z.imag / (1 + abs(z) ** 2), (abs(z) ** 2 - 1) / (abs(z) ** 2 + 1))
        flat = lambda p, q: eye(ca * p - sa * q, sa * p + ca * q, 0)
        poly(f, at, [flat(-1.5, -1.9), flat(2.45, -1.9), flat(2.45, 1.9), flat(-1.5, 1.9)], "wash")
        ring(f, at, 0, 1, "h")

        def curve(ps, more):
            for a, b in zip(ps, ps[1:]):
                seg(f, at, eye(*a), eye(*b), "l", more + (' opacity="0.3"' if deep(*a) > 0 else ""))

        eq = [(math.cos(math.radians(t)), math.sin(math.radians(t)), 0) for t in range(0, 361, 8)]
        for a, b in zip(eq, eq[1:]):
            seg(f, at, eye(*a), eye(*b), "h")
        c0, r0 = 1.35 - 0.75j, 0.42
        shade = [c0 + r0 * cmath.exp(1j * math.radians(t)) for t in range(0, 361, 10)]
        poly(f, at, [eye(z.real, z.imag, 0) for z in shade], "l", WARM)
        up = [lift(z) for z in shade]
        curve(up, WARM)
        N = eye(0, 0, 1)
        for i in (0, 18):
            seg(f, at, N, eye(shade[i].real, shade[i].imag, 0), "h", DASH)
        great = [(math.cos(math.radians(t)), 0, math.sin(math.radians(t))) for t in range(0, 361, 8)]
        curve(great, SOFT)
        for z, s, dx, dy in ((3, "3", 9, 0), (-2, "−2", -13, 0), (-1 / 3, "−⅓", -10, 13), (0.5, "½", 8, 13)):
            p = eye(*lift(complex(z)))
            dots(f, at, [p], "a", 3)
            name(f, at, p, s, dx, dy, size=12)
        dots(f, at, [N], "b", 3.4)
        name(f, at, N, "N", 0, -7)

if reading(D + "home.five-steps"):
    with Fig("ways", 104) as f:
        for ox in (44, 128, 212):
            at = frame(ox, 52, 17)
            if ox == 44:
                # u with |u| fixed, u = (z - 1)/(z + 1)
                for q in (0.2, 0.4, 2.5, 5):
                    c = (1 + q * q) / (1 - q * q)
                    ring(f, at, c, abs(2 * q / (1 - q * q)), "l", MOSS)
                seg(f, at, -1.9j, 1.9j, "l", MOSS)
                dots(f, at, [1, -1], "b")
            elif ox == 128:
                # u = t e^{i a}: arcs from -1 to 1
                for a in (0, 35, 70, 110, 145, 180, 215, 250, 290, 325):
                    zs = []
                    for i in range(-30, 31):
                        u = math.exp(i / 6) * cmath.exp(1j * math.radians(a))
                        if abs(1 - u) > 0.35:
                            z = (1 + u) / (1 - u)
                            if abs(z.real) < 1.95 and abs(z.imag) < 2.2:
                                zs.append(z)
                                continue
                        if len(zs) > 1:
                            poly(f, at, zs, "l", MOSS, False)
                        zs = []
                    if len(zs) > 1:
                        poly(f, at, zs, "l", MOSS, False)
                dots(f, at, [1, -1], "b")
            else:
                for q in (0.45, 0.8, 1.4):
                    ring(f, at, 1j * q * 0.7, q * 0.7, "l", MOSS)
                    ring(f, at, -1j * q * 0.7, q * 0.7, "l", MOSS)
                seg(f, at, -1.9, 1.9, "l", MOSS)
                dots(f, at, [0], "b")

if reading(D + "touch.where-are-six"):
    S2 = math.sqrt(2)
    s = math.sqrt(28 / 3)
    sets = [[(2 + 2j, 2 * S2 - 1), (2 + 2j, 2 * S2 + 1)],
            [((2 + (2 + 3 * S2) / 2) * (1 + 1j), 2 + 3 * S2), ((2 + (2 - 3 * S2) / 2) * (1 + 1j), 3 * S2 - 2)],
            [(complex(2 + s / 2, 2), s), (complex(2 - s / 2, 2), s)],
            [(complex(2, 2 + s / 2), s), (complex(2, 2 - s / 2), s)]]
    for pair in sets:
        for x, rho in pair:
            for a in (0, 4, 4j):
                assert min(abs(abs(x - a) - rho - 1), abs(abs(x - a) - abs(rho - 1))) < 1e-9
    with Fig("eight", 250) as f:
        for i, pair in enumerate(sets):
            sc = 7.2 if i == 1 else 11.5
            mid = 4.2 + 4.2j if i == 1 else 2 + 2j
            ox, oy = 66 + 124 * (i % 2), 62 + 126 * (i // 2)
            at = frame(ox - sc * mid.real, oy + sc * mid.imag, sc)
            for a in (0, 4, 4j):
                disc(f, at, a, 1)
            for (x, rho), col in zip(pair, (MOSS, WARM)):
                ring(f, at, x, rho, "l", col)
