"""Draw the figures of the readings on the triangle. Positions are computed from the mathematics.

    python3 tools/reading_figures_triangle.py [name of a reading, or a part of it]
"""
import cmath
import math

from reading_figures_linear import Fig, n1, reading

MOSS = ' style="stroke:var(--moss);stroke-width:2"'
WARM = ' style="stroke:var(--other);stroke-width:2"'
DASH, THIN = ' stroke-dasharray="4 4"', ' stroke-width="1"'
W = cmath.exp(2j * math.pi / 3)


def frame(ox, oy, s):
    """From a complex number to the drawing."""
    return lambda z: (ox + s * complex(z).real, oy - s * complex(z).imag)


def poly(f, at, zs, k="l", more="", closed=True):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, zs)) + ("Z" if closed else ""), k, more)


def seg(f, at, p, q, k="l", more=""):
    poly(f, at, [p, q], k, more, False)


def ring(f, at, c, r, k="l", more="", a=0, b=360):
    zs = [c + r * cmath.exp(1j * math.radians(a + (b - a) * i / 60)) for i in range(61)]
    poly(f, at, zs[:-1] if b - a == 360 else zs, k, more, b - a == 360)


def dots(f, at, zs, k="a", r=3.4):
    for z in zs:
        f.dot(*at(z), k, r)


def name(f, at, z, s, dx=0, dy=0, **kw):
    x, y = at(z)
    f.text(x + dx, y + dy, s, **kw)


def turn(z, c, deg):
    return c + cmath.exp(1j * math.radians(deg)) * (z - c)


def dot(p, q):
    return (p * q.conjugate()).real


def foot(p, a, b):
    return a + dot(p - a, b - a) / abs(b - a) ** 2 * (b - a)


def circum(a, b, c):
    u, v = b - a, c - a
    return a + (abs(u) ** 2 * v - abs(v) ** 2 * u) * 1j / (2 * (u.conjugate() * v).imag) * -1


def false_point(a, b, c):
    u = (b - a) / abs(b - a) + (c - a) / abs(c - a)
    n = c - b
    return a + dot((b + c) / 2 - a, n) / dot(u, n) * u


assert abs(circum(0, 4, 3j) - (2 + 1.5j)) < 1e-9

if reading("dev.geo.triangle.sides.rods-with-a-hinge"):
    with Fig("halves", 100) as f:
        for ox, w, h in ((62, 3, 4), (188, 4, 3)):
            at = frame(ox, 74, 14)
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, (-w, w, 1j * h))) + "Z", "wash")
            poly(f, at, [-w, w, 1j * h])
            seg(f, at, 0, 1j * h, "h", DASH)
            assert abs(abs(w - 1j * h) - 5) < 1e-9
            name(f, at, -w / 2, str(w), 0, 17)
            name(f, at, w / 2, str(w), 0, 17)
            name(f, at, 1j * h / 2, str(h), 8, 4)
            name(f, at, (-w + 1j * h) / 2, "5", -10, -4)
            name(f, at, (w + 1j * h) / 2, "5", 10, -4)
    with Fig("cone", 176) as f:
        # A section through the axis: the boundary has the angle whose cosine is the root of 2/3.
        t = math.degrees(math.acos(math.sqrt(2 / 3)))
        at = frame(28, 88, 1)
        far = 190
        ends = [far / math.cos(math.radians(t)) * cmath.exp(1j * math.radians(s * t)) for s in (1, -1)]
        ends = [z * 0.62 for z in ends]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, [0, *ends])) + "Z", "wash")
        for z in ends:
            seg(f, at, 0, z, "l")
        seg(f, at, 0, 206, "h", DASH)
        dots(f, at, [0], "a")
        name(f, at, 206, "x = y = z", -30, -8, size=12)
        name(f, at, ends[0], "D = 0", 28, 6, size=12)
        name(f, at, 78, "D > 0", 0, -10, size=12)
        name(f, at, 40 - 66j, "D < 0", 0, 0, size=12)

if reading("dev.geo.triangle.drawing.every-triangle-isosceles"):
    with Fig("false", 200) as f:
        # Drawn wrongly on purpose, as in the false proof: K inside, both feet on the sides.
        at = frame(0, 200, 1)
        A, B, C, K = 118 + 182j, 28 + 26j, 222 + 26j, 125 + 74j
        E, F = foot(K, A, B), foot(K, A, C)
        poly(f, at, [A, B, C])
        for p, q in ((A, K), (K, B), (K, C), (K, (B + C) / 2)):
            seg(f, at, p, q, "h")
        for p in (E, F):
            seg(f, at, K, p, "l", MOSS)
        dots(f, at, [K, E, F])
        for z, s, dx, dy in ((A, "A", 0, -5), (B, "B", -10, 10), (C, "C", 10, 10), (K, "K", 13, 2), (E, "E", -11, 0), (F, "F", 11, 0)):
            name(f, at, z, s, dx, dy)
    with Fig("exterior", 190) as f:
        a, b, c = 19 + math.sqrt(41), 50, 40
        A, B = 0, c
        C = complex((b * b + c * c - a * a) / (2 * c), 0)
        C += 1j * math.sqrt(b * b - C.real ** 2)
        D, E = (b * B - c * C) / (b - c), (a * A - c * C) / (a - c)
        assert abs(abs(C - B) - a) < 1e-9 and abs(abs(D - A) - abs(E - B)) < 1e-9
        pts = [A, B, C, D, E]
        lo, hi = [min(complex(z).real for z in pts), min(complex(z).imag for z in pts)], [max(complex(z).real for z in pts), max(complex(z).imag for z in pts)]
        s = min(216 / (hi[0] - lo[0]), 156 / (hi[1] - lo[1]))
        at = frame(128 - s * (lo[0] + hi[0]) / 2, 95 + s * (lo[1] + hi[1]) / 2, s)
        seg(f, at, C, D, "h")
        seg(f, at, C, E, "h")
        poly(f, at, [A, B, C])
        seg(f, at, A, D, "l", MOSS)
        seg(f, at, B, E, "l", WARM)
        dots(f, at, [D, E])
        for z, t, dx, dy in ((A, "A", -9, 4), (B, "B", 9, 12), (C, "C", 8, -4), (D, "D", 10, 4), (E, "E", -9, 2)):
            name(f, at, z, t, dx, dy)

if reading("dev.geo.triangle.line.three-coins"):
    x, y, z = (cmath.exp(1j * math.radians(t)) for t in (100, 215, 330))
    s = x + y + z
    with Fig("rhombi", 216) as f:
        at = frame(124, 112, 56)
        for c in (x, y, z):
            ring(f, at, c, 1, "h")
        ring(f, at, s, 1, "l", WARM)
        for p, q in ((x, y), (y, z), (z, x)):
            poly(f, at, [0, p, p + q, q], "l", THIN)
            assert abs(abs(s - p - q) - 1) < 1e-9
        dots(f, at, [x + y, y + z, z + x])
        dots(f, at, [0], "b", 4.5)
        for c, t in ((x, "x"), (y, "y"), (z, "z")):
            name(f, at, c, t, 9 if c is not y else -9, -4)
        name(f, at, 0, "0", 10, 14)
    with Fig("nine", 200) as f:
        A, B, C = 5 + 12j, 0, 14
        O = circum(A, B, C)
        H = A + B + C - 2 * O
        N, G = (O + H) / 2, (A + B + C) / 3
        assert abs(O - (7 + 33j / 8)) < 1e-9 and abs(H - (5 + 3.75j)) < 1e-9
        at = frame(28, 172, 14.2)
        poly(f, at, [A, B, C])
        for p, q, r in ((A, B, C), (B, C, A), (C, A, B)):
            seg(f, at, p, foot(p, q, r), "h", DASH)
        ring(f, at, N, 65 / 16, "l", WARM)
        nine = [(A + B) / 2, (B + C) / 2, (C + A) / 2, foot(A, B, C), foot(B, C, A), foot(C, A, B), (A + H) / 2, (B + H) / 2, (C + H) / 2]
        for q in nine:
            assert abs(abs(q - N) - 65 / 16) < 1e-9
        dots(f, at, nine, "a", 3)
        dots(f, at, [O, G, N, H], "b", 3)
        u = (O - H) / abs(O - H)
        seg(f, at, H - 1.5 * u, O + 1.5 * u, "l", THIN)
    with Fig("four", 200) as f:
        A, B, C = 4.2 + 11j, 0, 14
        H = A + B + C - 2 * circum(A, B, C)
        at = frame(30, 172, 14)
        for p, q in ((A, B), (B, C), (C, A), (H, A), (H, B), (H, C)):
            seg(f, at, p, q)
        N = (A + B + C + H) / 4 + 0
        N = (circum(A, B, C) + H) / 2
        ring(f, at, N, abs(N - (A + B) / 2), "l", WARM)
        for p, q, r in ((A, B, C), (H, B, C), (A, H, C), (A, B, H)):
            assert abs(abs((p + q) / 2 - N) - abs(N - (B + C) / 2)) < 1e-9
        for p, q, r in ((A, B, C), (B, C, A), (C, A, B)):
            seg(f, at, p, foot(p, q, r), "h", DASH)
        dots(f, at, [A, B, C, H], "a", 4)

if reading("dev.geo.triangle.centres.seventy-thousand-points"):
    with Fig("three", 134) as f:
        at = frame(44, 92, 40)
        T = [1j * W ** k for k in range(3)]
        T = [0.62 * t + 0.35j for t in T]
        poly(f, at, T)
        dots(f, at, [sum(T) / 3], "b", 4)
        at = frame(126, 92, 40)
        seg(f, at, 1.95j, -0.6j, "l", WARM)
        poly(f, at, [-0.42, 0.42, 1.35j])
        x0, y0 = 172, 14
        f.raw(f'<rect class="wash" x="{x0}" y="{y0}" width="76" height="100" rx="3"/>')
        at = frame(180, 92, 40)
        poly(f, at, [0, 1.5, 0.3 + 1.1j])
        for x, t in ((44, "one point"), (126, "a line"), (210, "everything")):
            f.text(x, 126, t, size=11)

if reading("dev.geo.triangle.turns.gallows-are-gone"):
    with Fig("mirrors", 164) as f:
        at = frame(40, 124, 1)
        a, phi = 33, -14
        for t, m in ((0, ""), (a, "")):
            seg(f, at, -20 * cmath.exp(1j * math.radians(t)), 172 * cmath.exp(1j * math.radians(t)), "l", MOSS)
        p = [120 * cmath.exp(1j * math.radians(t)) for t in (phi, -phi, 2 * a + phi)]
        poly(f, at, p, "h", DASH, False)
        dots(f, at, p, "b", 4)
        dots(f, at, [0], "a", 4)
        ring(f, at, 0, 40, "h", "", 0, a)
        name(f, at, 52 * cmath.exp(1j * math.radians(a / 2)), "α", 0, 5)
        ring(f, at, 0, 138, "l", WARM, phi, 2 * a + phi)
        name(f, at, 150 * cmath.exp(1j * math.radians(a + phi)), "2α", 6, 5)
    with Fig("sides", 220) as f:
        A, B, C = 0, 5.4 + 0.6j, 1.6 + 2.5j
        tip = lambda p, q: (p + W * -q) / (1 - W)
        # The turn by 120 degrees about P carries C to B, about Q it carries A to C, about R it carries B to A.
        P, Q, R = (B - W * C) / (1 - W), (C - W * A) / (1 - W), (A - W * B) / (1 - W)
        for p, x, y in ((P, C, B), (Q, A, C), (R, B, A)):
            assert abs(turn(x, p, 120) - y) < 1e-9
        assert abs(abs(P - Q) - abs(Q - R)) < 1e-9 and abs(abs(P - Q) - abs(P - R)) < 1e-9
        pts = [A, B, C, P, Q, R]
        lo = min(complex(z).real for z in pts), min(complex(z).imag for z in pts)
        hi = max(complex(z).real for z in pts), max(complex(z).imag for z in pts)
        s = min(216 / (hi[0] - lo[0]), 180 / (hi[1] - lo[1]))
        at = frame(128 - s * (lo[0] + hi[0]) / 2, 110 + s * (lo[1] + hi[1]) / 2, s)
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, (A, B, C))) + "Z", "wash")
        poly(f, at, [A, R, B, P, C, Q], "h")
        poly(f, at, [A, B, C])
        poly(f, at, [P, Q, R], "l", WARM)
        dots(f, at, [P, Q, R], "b", 4)
        for z, t, dx, dy in ((P, "P", 10, 0), (Q, "Q", -10, 0), (R, "R", 0, 17)):
            name(f, at, z, t, dx, dy)

if reading("dev.geo.triangle.parts.two-that-run-round"):
    with Fig("sum", 220) as f:
        a, b, c = -1 + 3j, -3, 4 - 3j
        g = (a + b + c) / 3
        Q, P = (a + W * W * b + W * c) / 3, (a + W * b + W * W * c) / 3
        one, two = [Q, W * Q, W * W * Q], [P, W * W * P, W * P]
        at = frame(118, 112, 27)
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, (a, b, c))) + "Z", "wash")
        poly(f, at, [a, b, c])
        poly(f, at, [g + q for q in one], "l", MOSS)
        poly(f, at, [g + p for p in two], "l", WARM)
        for q, p, z in zip(one, two, (a, b, c)):
            assert abs(g + q + p - z) < 1e-9
            seg(f, at, g + q, z, "l", WARM + DASH)
            seg(f, at, g, g + q, "h")
        dots(f, at, [g], "a", 3)
        for z, t, dx, dy in ((a, "a", 0, -7), (b, "b", -9, 6), (c, "c", 9, 8)):
            name(f, at, z, t, dx, dy)

if reading("dev.geo.triangle.well.where-it-was"):
    with Fig("straight", 236) as f:
        a, b, c = 1, 2 * W, 3 * W * W
        L = 3 * abs((a + W * W * b + W * c) / 3)
        assert abs(L - 6) < 1e-9
        at = frame(128, 84, 24)
        poly(f, at, [a, b, c], "h", DASH)
        for z, m in ((a, MOSS), (b, WARM), (c, "")):
            seg(f, at, 0, z, "l", m)
        dots(f, at, [a, b, c], "a", 4)
        dots(f, at, [0], "b", 4)
        for y, p, t in ((178, 0, "at the best place"), (206, 0.4 - 0.7j, "elsewhere")):
            steps = [a - p, W * W * (b - p), W * (c - p)]
            assert abs(sum(steps) - 6) < 1e-9
            at = frame(56, y, 24)
            z = 0
            if p:
                seg(f, at, 0, 6, "h", DASH)
            for q, m in zip(steps, (MOSS, WARM, "")):
                seg(f, at, z, z + q, "l", m)
                z += q
