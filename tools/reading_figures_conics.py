"""Draw the figures of the readings on conics. Positions are computed from the mathematics.

    python3 tools/reading_figures_conics.py [name of a reading, or a part of it]
"""
import math

from reading_figures_linear import Fig, n1, reading

MOSS = ' style="stroke:var(--moss);stroke-width:2"'
DASH, THIN = ' stroke-dasharray="4 4"', ' stroke-width="1"'
A, B, C = 4, 3, math.sqrt(7)
F1, F2 = (C, 0), (-C, 0)


def frame(ox, oy, s):
    return lambda p: (ox + s * p[0], oy - s * p[1])


def seg(f, at, p, q, k="l", more=""):
    (x, y), (u, v) = at(p), at(q)
    f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", k, more)


def curve(f, at, ps, k="l", more="", closed=False):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, ps)) + ("Z" if closed else ""), k, more)


def ell(f, at, a, b, k="l", more="", mid=(0, 0)):
    curve(f, at, [(mid[0] + a * math.cos(math.radians(4 * i)), mid[1] + b * math.sin(math.radians(4 * i))) for i in range(90)], k, more, True)


def on(t, a=A, b=B):
    return (a * math.cos(math.radians(t)), b * math.sin(math.radians(t)))


def cut(l, m):
    """The common point of two lines u x + v y = w."""
    d = l[0] * m[1] - l[1] * m[0]
    return ((l[2] * m[1] - l[1] * m[2]) / d, (l[0] * m[2] - l[2] * m[0]) / d)


def through(p, q):
    u, v = q[1] - p[1], p[0] - q[0]
    return (u, v, u * p[0] + v * p[1])


def chord(l, a=A, b=B):
    """The two points of the ellipse on the line u x + v y = w."""
    u, v, w = l[0] * a, l[1] * b, l[2]
    n = math.hypot(u, v)
    h = math.sqrt(max(0, 1 - (w / n) ** 2))
    return [(a * (u * w / n - s * v * h) / n, b * (v * w / n + s * u * h) / n) for s in (1, -1)]


def bounce(p, q, a=A, b=B):
    """The next point of the ball that comes from p to q."""
    d, n = (q[0] - p[0], q[1] - p[1]), (q[0] / a**2, q[1] / b**2)
    l = 2 * (d[0] * n[0] + d[1] * n[1]) / (n[0] ** 2 + n[1] ** 2)
    e = (d[0] - l * n[0], d[1] - l * n[1])
    t = -2 * (q[0] * e[0] / a**2 + q[1] * e[1] / b**2) / (e[0] ** 2 / a**2 + e[1] ** 2 / b**2)
    return (q[0] + t * e[0], q[1] + t * e[1])


def null(rows):
    """A solution other than zero of n homogeneous equations in n + 1 unknowns."""
    m, n, piv = [list(r) for r in rows], len(rows[0]), []
    for c in range(n):
        r = max(range(len(piv), len(m)), key=lambda i: abs(m[i][c]), default=None)
        if r is None or abs(m[r][c]) < 1e-9:
            continue
        k = len(piv)
        m[k], m[r] = m[r], m[k]
        m[k] = [x / m[k][c] for x in m[k]]
        for i in range(len(m)):
            if i != k:
                m[i] = [x - m[i][c] * y for x, y in zip(m[i], m[k])]
        piv.append(c)
    free = next(c for c in range(n) if c not in piv)
    x = [0] * n
    x[free] = 1
    for i, c in enumerate(piv):
        x[c] = -m[i][free]
    return x


def conic(ps):
    """The coefficients of x^2, xy, y^2, xz, yz, z^2 for the conic through five points."""
    return null([(x * x, x * y, y * y, x * z, y * z, z * z) for x, y, z in ps])


def step(t, R, a=A, b=B):
    """The angle of the next point of the chain around the ellipse, on the circle of radius R."""
    h = lambda s: math.hypot(a * math.cos(s), b * math.sin(s))
    lo, hi = t, t + 2
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if m - math.acos(h(m) / R) < t else (lo, m)
    return lo + math.acos(h(lo) / R)


ring = lambda t, R: (R * math.cos(t), R * math.sin(t))

if reading("dev.geo.conics.cone.same-at-both-ends"):
    r7, r2 = math.sqrt(7), math.sqrt(2)
    lo, hi = 9 * r2 / (5 + r7), 9 * r2 / (5 - r7)
    assert abs(math.dist((lo, lo), (-hi, hi)) - 8) < 1e-9
    with Fig("side", 206) as f:
        at = frame(150, 192, 18)
        curve(f, at, [(-9.6, 9.6), (0, 0), (5.4, 5.4)])
        ell(f, at, 1, 1, "wash", mid=(0, r2)); ell(f, at, 1, 1, "l", mid=(0, r2))
        k = (hi - lo) / (hi + lo)
        seg(f, at, (4.4, lo + (lo - 4.4) * k), (-7.8, lo + (lo + 7.8) * k), "l", THIN)
        seg(f, at, (lo, lo), (-hi, hi), "l", ' stroke-width="2.4"')
        f.dot(*at((lo, lo))); f.dot(*at((-hi, hi)))
        x, y = at((-1.7, 4.1)); f.text(x, y, "8")
    with Fig("space", 214) as f:
        at = frame(128, 204, 30)
        top, low, high = 6.2, 1.7, 5.4
        w = .62                                      # half the width of the cone at the height 1
        flat = .28                                   # a circle seen from the side and a little from above
        seg(f, at, (0, 0), (-w * top, top)); seg(f, at, (0, 0), (w * top, top))
        for h in (low, high):
            ell(f, at, w * h, w * h * flat, "h", "", (0, h))
        s = lambda t, h: (w * h * math.cos(t), h + w * h * flat * math.sin(t))
        plane = lambda t: 3 / (1 + .42 * math.cos(t))   # a point of the cone at the height h0 + k x
        a = [(t := math.radians(5 * i), plane(t)) for i in range(72)]
        curve(f, at, [s(t, h) for t, h in a], "l", ' stroke-width="1.8"', True)
        t = math.radians(-68); h = plane(t)
        seg(f, at, s(t, low), s(t, high), "l", ' stroke-width="1.8"'); seg(f, at, (0, 0), s(t, low), "l", DASH)
        f.dot(*at(s(t, low)), "c", 3.8); f.dot(*at(s(t, high)), "c", 3.8); f.dot(*at(s(t, h)))
        x, y = at(s(t, h)); f.text(x + 14, y - 5, "_X_")
    with Fig("steep", 226) as f:
        at = frame(118, 122, 24)
        # the plane z = (x - p) tan 70, the cone x^2 = z^2, the balls with centre (0, s) and radius |s| / sqrt 2
        sl, p = math.tan(math.radians(72)), 1.1
        n = math.hypot(sl, 1)
        s1, s2 = sl * p / (n / r2 - 1), -sl * p / (n / r2 + 1)
        for z in (s1, s2):
            assert abs(abs(z + sl * p) / n - abs(z) / r2) < 1e-9
            ell(f, at, abs(z) / r2, abs(z) / r2, "wash", mid=(0, z)); ell(f, at, abs(z) / r2, abs(z) / r2, "l", mid=(0, z))
        seg(f, at, (-4.6, -4.6), (4.9, 4.9)); seg(f, at, (-4.9, 4.9), (4.4, -4.4))
        g = lambda x: (x, sl * (x - p))
        seg(f, at, g(p - 4.3 / sl), g(p + 4.9 / sl), "l", ' stroke-width="1.8"')
        for x in (sl * p / (sl - 1), sl * p / (sl + 1)):
            assert abs(abs(g(x)[1]) - abs(x)) < 1e-9
            f.dot(*at(g(x)))

if reading("dev.geo.conics.light.forty-folds"):
    with Fig("one", 224) as f:
        at = frame(164, 112, 13.6)
        m, c2 = (C, 0), (-C, 0)
        t = math.radians(58)
        G = (c2[0] + 8 * math.cos(t), 8 * math.sin(t))
        mid = ((G[0] + m[0]) / 2, (G[1] + m[1]) / 2)
        l = (G[0] - m[0], G[1] - m[1], (G[0] - m[0]) * mid[0] + (G[1] - m[1]) * mid[1])
        P = cut(l, through(c2, G))
        assert abs(math.dist(P, m) + math.dist(P, c2) - 8) < 1e-9
        ell(f, at, 8, 8, "l", THIN, c2); ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "h")
        n = math.hypot(l[0], l[1]); d = (-l[1] / n, l[0] / n)
        ends = [(P[0] + s * d[0], P[1] + s * d[1]) for s in (-5.6, 7.6)]
        seg(f, at, *ends, "l", DASH); seg(f, at, c2, G); seg(f, at, P, m)
        for p, name, dx, dy in ((m, "F_₁", 4, 18), (c2, "F_₂", -4, 18), (G, "G", 12, -4), (P, "P", 1, -11)):
            f.dot(*at(p)); f.text(at(p)[0] + dx, at(p)[1] + dy, "_" + name + ("" if "_" in name else "_"))
    with Fig("parabola", 176) as f:
        at = frame(60, 88, 22)
        F = (2, 0)
        for i in range(-9, 10):
            y0 = i * .72
            # equally far from (2, 0) and (0, y0): 4x - 2 y0 y = 4 - y0^2
            for_y = lambda y: ((4 - y0 * y0 + 2 * y0 * y) / 4, y)
            if y0 == 0:
                seg(f, at, (1, -3.9), (1, 3.9), "l", THIN)
                continue
            ys = sorted([-3.9, 3.9, (4 * -1 - 4 + y0 * y0) / (2 * y0), (4 * 8.6 - 4 + y0 * y0) / (2 * y0)])[1:3]
            seg(f, at, for_y(ys[0]), for_y(ys[1]), "l", THIN)
        seg(f, at, (0, -3.9), (0, 3.9), "l", ' stroke-width="2.4"'); f.dot(*at(F)); f.text(at(F)[0] + 14, at(F)[1] + 5, "_F_")
    with Fig("ray", 170) as f:
        at = frame(128, 85, 28)
        ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
        pts = [F1, (C, 9 / 4)]
        for _ in range(4):
            pts.append(bounce(pts[-2] if len(pts) > 2 else F1, pts[-1]))
        curve(f, at, pts, "l", ' stroke-width="1.6"')
        f.dot(*at(F1)); f.dot(*at(F2))

if reading("dev.geo.conics.table.never-forgets"):
    with Fig("mirror", 190) as f:
        at = frame(128, 104, 26)
        P = on(62)
        ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
        n = (P[0] / 16, P[1] / 9); k = math.hypot(*n); n = (n[0] / k, n[1] / k); t = (n[1], -n[0])
        seg(f, at, (P[0] - 3.2 * t[0], P[1] - 3.2 * t[1]), (P[0] + 2.4 * t[0], P[1] + 2.4 * t[1]), "l", THIN)
        seg(f, at, P, (P[0] - 3.4 * n[0], P[1] - 3.4 * n[1]), "l", DASH)
        seg(f, at, P, F1, "h"); seg(f, at, P, F2, "h")
        Q = on(226); R = bounce(Q, P)
        seg(f, at, Q, P, "l", ' stroke-width="1.8"'); seg(f, at, P, R, "l", ' stroke-width="1.8"')
        x, y = at(((Q[0] * 4 + P[0]) / 5, (Q[1] * 4 + P[1]) / 5)); f.text(x - 9, y - 6, "_L_")
        x, y = at(((R[0] * 4 + P[0]) / 5, (R[1] * 4 + P[1]) / 5)); f.text(x + 14, y, "_L_′")
        f.dot(*at(F1)); f.dot(*at(F2)); f.dot(*at(P)); f.text(at(P)[0] + 6, at(P)[1] - 12, "_P_")
        f.text(at(F1)[0] - 4, at(F1)[1] + 20, "_F_₁"); f.text(at(F2)[0], at(F2)[1] + 20, "_F_₂")
    with Fig("three", 392) as f:
        for i, (t, n) in enumerate(((3.4, 9), (C, 5), (1.6, 8))):
            at = frame(128, 62 + 134 * i, 19.5)
            ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
            p = (0, 3)
            q = max(chord(through(p, (t, 0))), key=lambda z: math.dist(z, p))
            k = 9 * (t * t - 7) / (9 + t * t)
            pts = [p, q]
            for _ in range(n):
                pts.append(bounce(pts[-2], pts[-1]))
            for a, b in zip(pts, pts[1:]):
                u, v, w = through(a, b); assert abs((w * w - 7 * u * u) / (u * u + v * v) - k) < 1e-6
            curve(f, at, pts, "l", ' stroke-width="1.2"')
            if k > .01:
                ell(f, at, math.sqrt(k + 7), math.sqrt(k), "l", MOSS)
            elif k < -.01:
                a, b = math.sqrt(7 + k), math.sqrt(-k)
                for s in (1, -1):
                    ys = [y / 10 for y in range(-30, 31) if (a * a * (1 + y * y / 100 / b / b)) / 16 + y * y / 900 < 1]
                    curve(f, at, [(s * a * math.sqrt(1 + y * y / b / b), y) for y in ys], "l", MOSS)
            f.dot(*at(F1), r=3.6); f.dot(*at(F2), r=3.6)


def box(P):
    """The four bounces from P and the corners of the rectangle of tangents."""
    n = (P[0] / 16, P[1] / 9)
    T = chord((n[0], n[1], 1), 5, 5)
    Q = []
    for t in T:
        l = (n[1], -n[0], n[1] * t[0] - n[0] * t[1])
        q = (16 * l[0] / l[2], 9 * l[1] / l[2])
        assert abs(q[0] ** 2 / 16 + q[1] ** 2 / 9 - 1) < 1e-9
        Q.append(q)
    neg = lambda p: (-p[0], -p[1])
    path = [P, Q[0], neg(P), Q[1]]
    assert math.dist(Q[1], neg(Q[0])) < 1e-9
    assert abs(sum(math.dist(path[i], path[(i + 1) % 4]) for i in range(4)) - 20) < 1e-9
    return path, [T[0], neg(T[1]), neg(T[0]), T[1]]


if reading("dev.geo.conics.box.always-twenty"):
    with Fig("box", 226) as f:
        at = frame(128, 113, 21.6)
        path, corners = box(on(28))
        ell(f, at, 5, 5, "l", DASH); ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN); ell(f, at, 3.2, 1.8, "l", MOSS)
        curve(f, at, corners, "l", THIN, True); curve(f, at, path, "l", ' stroke-width="1.9"', True)
        for p in path: f.dot(*at(p))
        for p in corners: f.dot(*at(p), "c", 3.6)
    with Fig("find", 226) as f:
        at = frame(128, 113, 21.6)
        P = on(68); path, corners = box(P)
        ell(f, at, 5, 5, "l", DASH); ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
        seg(f, at, corners[0], corners[3], "l", ' stroke-width="1.8"')
        for c, q in ((corners[0], path[1]), (corners[3], path[3])):
            seg(f, at, c, (c[0] + 1.35 * (q[0] - c[0]), c[1] + 1.35 * (q[1] - c[1]))); seg(f, at, P, q, "l", MOSS)
            f.dot(*at(c), "c", 3.8); f.dot(*at(q))
        f.dot(*at(P)); f.text(at(P)[0] + 4, at(P)[1] - 10, "_P_₀")
        a, b = sorted((corners[0], corners[3])); f.text(at(a)[0] - 12, at(a)[1] - 3, "_T_′"); f.text(at(b)[0] + 12, at(b)[1] - 3, "_T_")

if reading("dev.geo.conics.five.moved-nail"):
    with Fig("family", 220) as f:
        at = frame(128, 110, 20)

        def member(lam, k, more=""):
            """x^2/16 + lam xy + y^2/9 = 1, drawn in all directions in which it has points."""
            part = []
            for i in range(361):
                t = math.radians(i)
                c, s = math.cos(t), math.sin(t)
                v = c * c / 16 + lam * c * s + s * s / 9
                r = 1 / math.sqrt(v) if v > 1e-9 else 99
                if r * max(abs(c) / 6, abs(s) / 5.2) < 1:
                    part.append((r * c, r * s))
                elif part:
                    curve(f, at, part, k, more); part = []
            if part: curve(f, at, part, k, more)
        member(0, "l", ' stroke-width="1.8"'); member(47 / 432, "l", MOSS); member(-71 / 288, "l", DASH)
        member(1 / 6 - 1e-12, "l", THIN)
        seg(f, at, (-6, 0), (6, 0), "l", THIN); seg(f, at, (0, -5.2), (0, 5.2), "l", THIN)
        for p in ((4, 0), (-4, 0), (0, 3), (0, -3)): f.dot(*at(p))
    with Fig("walk", 178) as f:
        at = frame(128, 89, 36)
        ell(f, at, 2, 1, "wash"); ell(f, at, 2, 1, "l", THIN)
        out = []
        for i in range(120):
            t = math.radians(3 * i); n = (math.cos(t) / 2, math.sin(t)); k = math.hypot(*n)
            out.append((2 * math.cos(t) + n[0] / k, math.sin(t) + n[1] / k))
        curve(f, at, out, "l", ' stroke-width="1.7"', True); ell(f, at, 3, 2, "l", DASH)
        x, y = 4 / math.sqrt(5) + 1 / math.sqrt(2), 1 / math.sqrt(5) + 1 / math.sqrt(2)
        assert min(math.dist((x, y), p) for p in out) < .06
        for p in ((3, 0), (-3, 0), (0, 2), (0, -2), (x, y), (-x, y), (x, -y), (-x, -y)): f.dot(*at(p), r=4)
    with Fig("sweep", 200) as f:
        at = frame(122, 108, 26)
        ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
        for t in (1 / 4, 1 / 2, 3 / 4, 1, 3 / 2):
            q = ((36 - 64 * t * t) / (9 + 16 * t * t), 72 * t / (9 + 16 * t * t))
            assert abs(q[0] ** 2 / 16 + q[1] ** 2 / 9 - 1) < 1e-9
            k = min(8.6 / (q[0] + 4), 3.8 / q[1]) if t < .3 else 3.8 / q[1]
            seg(f, at, (-4, 0), (-4 + k * (q[0] + 4), k * q[1])); f.dot(*at(q))
        f.dot(*at((-4, 0)), "b", 5.4)


def hexagon(p):
    side = [through(p[i], p[(i + 1) % 6]) for i in range(6)]
    X = [cut(side[i], side[i + 3]) for i in range(3)]
    (a, b), (c, d), (e, g) = X
    assert abs((c - a) * (g - b) - (e - a) * (d - b)) < 1e-6
    return X


if reading("dev.geo.conics.ruler.sixth-point"):
    with Fig("table", 126) as f:
        at = frame(128, 62, 14)
        p = [(4, 0), (0, 3), (0, -3), (-4, 0), (3.2, -1.8), (-3.2, 1.8)]
        X = hexagon(p)
        assert math.dist(X[0], (8, -3)) < 1e-9 and math.dist(X[2], (-8, 3)) < 1e-9
        ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
        for i in range(6):
            ends = sorted([p[i], p[(i + 1) % 6], X[i % 3]]); seg(f, at, ends[0], ends[-1], "l", THIN) if i % 3 != 1 else seg(f, at, p[i], p[(i + 1) % 6], "l", THIN)
        seg(f, at, (-8.6, 8.6 * 3 / 8), (8.6, -8.6 * 3 / 8), "l", ' stroke-width="1.9"')
        for q in p: f.dot(*at(q), r=3.8)
        for q in X: f.dot(*at(q), "b", 5)
    with Fig("ruler", 210) as f:
        at = frame(128, 105, 26)
        p = [on(t) for t in (20, 195, 70, 300, 120)]
        g = through(p[0], on(230))
        X = cut(through(p[0], p[1]), through(p[3], p[4])); Z = cut(through(p[2], p[3]), g)
        Y = cut(through(X, Z), through(p[1], p[2])); q = cut(through(p[4], Y), g)
        assert abs(q[0] ** 2 / 16 + q[1] ** 2 / 9 - 1) < 1e-9
        ell(f, at, 4, 3, "l", DASH)
        far = lambda *z: (min(z), max(z))
        for z in ((p[0], p[1], X), (p[3], p[4], X), (p[2], p[3], Z), (p[1], p[2], Y)): seg(f, at, *far(*z), "l", THIN)
        seg(f, at, *far(p[0], q, Z), "h"); seg(f, at, *far(X, Y, Z), "l", ' stroke-width="1.9"'); seg(f, at, *far(p[4], Y, q))
        for i, z in enumerate(p):
            f.dot(*at(z)); k = 1 + .42 / math.hypot(*z) * 1.3; f.text(at((z[0] * k, z[1] * k))[0], at((z[0] * k, z[1] * k))[1] + 5, "₁₂₃₄₅"[i], size=17)
        for z, name, dx, dy in ((X, "X", 6, -10), (Y, "Y", -2, -11), (Z, "Z", 6, 20)):
            f.dot(*at(z), "b", 4.6); f.text(at(z)[0] + dx, at(z)[1] + dy, f"_{name}_")
        f.dot(*at(q), "c", 5.4)
    with Fig("brianchon", 218) as f:
        at = frame(128, 108, 21)
        ts = [math.radians(t) for t in (10, 62, 128, 178, 236, 304)]
        l = [(math.cos(t) / 4, math.sin(t) / 3, 1) for t in ts]
        K = [cut(l[i], l[(i + 1) % 6]) for i in range(6)]
        O = cut(through(K[0], K[3]), through(K[1], K[4]))
        u, v, w = through(K[2], K[5]); assert abs(u * O[0] + v * O[1] - w) < 1e-9
        ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN); curve(f, at, K, "l", ' stroke-width="1.7"', True)
        for i in range(3): seg(f, at, K[i], K[i + 3], "l", MOSS)
        for z in K: f.dot(*at(z), "c", 4)
        f.dot(*at(O), "b", 5)

if reading("dev.geo.conics.triangles.five-tangents"):
    with Fig("uvw", 236) as f:
        at = frame(128, 136, 25)
        a, b, c = map(on, (52, 108, 236)); a2, b2, c2 = map(on, (200, 352, 84))
        X = hexagon([b, c, a, c2, a2, b2])
        lines = [through(*z) for z in ((a, b), (b, c), (c, a), (a2, b2), (b2, c2), (c2, a2))]
        q = conic([(u, v, -w) for u, v, w in lines[:5]])
        val = lambda u, v, w: q[0] * u * u + q[1] * u * v + q[2] * v * v - q[3] * u * w - q[4] * v * w + q[5] * w * w
        assert all(abs(val(*l)) < 1e-6 for l in lines)
        # the points of the inner curve: for each direction the two lines with val = 0, and their points of contact
        inner = []
        for i in range(180):
            t = math.radians(2 * i); u, v = math.cos(t), math.sin(t)
            aa, bb, cc = q[5], -(q[3] * u + q[4] * v), q[0] * u * u + q[1] * u * v + q[2] * v * v
            d = bb * bb - 4 * aa * cc
            assert d > 0
            w = (-bb + math.sqrt(d)) / 2 / aa
            g = (2 * q[0] * u + q[1] * v - q[3] * w, q[1] * u + 2 * q[2] * v - q[4] * w, -q[3] * u - q[4] * v + 2 * q[5] * w)
            inner.append((-g[0] / g[2], -g[1] / g[2]))
        curve(f, at, inner, "wash", "", True); curve(f, at, inner, "l", THIN, True)
        ell(f, at, 4, 3, "l", THIN)
        curve(f, at, (a, b, c), "l", ' stroke-width="1.6"', True); curve(f, at, (a2, b2, c2), "l", MOSS, True)
        seg(f, at, a, c2, "l", DASH); seg(f, at, b, b2, "l", DASH)
        far = sorted(X); print("uvw", [tuple(round(z, 2) for z in x) for x in X])
        seg(f, at, far[0], far[-1], "l", ' stroke-width="1.9"')
        for z, n, dx, dy in zip(X, "UVW", (12, 0, 12), (12, -9, 12)):
            f.dot(*at(z), "b", 4.8); f.text(at(z)[0] + dx, at(z)[1] + dy, f"_{n}_")
        for z, n in zip((a, b, c, a2, b2, c2), ("_A_", "_B_", "_C_", "_A_′", "_B_′", "_C_′")):
            f.dot(*at(z), r=3.8); k = 1 + .55 / math.hypot(*z); f.text(at((z[0] * k, 0))[0], at((0, z[1] * k))[1] + 5, n)
    with Fig("ring", 230) as f:
        at = frame(128, 115, 12.2)
        ell(f, at, 9, 9, "l", THIN); ell(f, at, 4, 4, "wash", mid=(3, 0)); ell(f, at, 4, 4, "l", THIN, (3, 0))
        for i, t0 in enumerate((180, 146, 214)):
            P = ring(math.radians(t0), 9); e = math.dist(P, (3, 0)); mid = math.atan2(-P[1], 3 - P[0]); s = math.asin(4 / e)
            T = [P]
            for w in (mid + s, mid - s):
                d = (math.cos(w), math.sin(w)); k = -2 * (P[0] * d[0] + P[1] * d[1]); T.append((P[0] + k * d[0], P[1] + k * d[1]))
            u, v, w = through(T[1], T[2]); assert abs(abs(3 * u - w) / math.hypot(u, v) - 4) < 1e-9
            curve(f, at, T, "l", MOSS if i else ' stroke-width="1.8"', True)

if reading("dev.geo.conics.chains.another-measure"):
    with Fig("turn", 226) as f:
        at = frame(128, 113, 101)
        a, b, R = .62, .4, 1
        ell(f, at, 1, 1, "l", THIN); ell(f, at, a, b, "wash", mid=(.08, .1)); ell(f, at, a, b, "l", THIN, (.08, .1))

        def ch(t):
            t = math.radians(t); u, v = math.cos(t), math.sin(t); h = .08 * u + .1 * v + math.hypot(a * u, b * v)
            w = math.sqrt(1 - h * h); m = (.08 + a * a * u / math.hypot(a * u, b * v), .1 + b * b * v / math.hypot(a * u, b * v))
            return (h * u + w * v, h * v - w * u), (h * u - w * v, h * v + w * u), m
        P, Q, M = ch(118); P1, Q1, _ = ch(127)
        seg(f, at, P, Q, "l", ' stroke-width="1.9"'); seg(f, at, P1, Q1, "l", DASH)
        assert math.dist(Q, Q1) > math.dist(P, P1) if math.dist(Q, M) > math.dist(P, M) else math.dist(Q, Q1) < math.dist(P, P1)
        for z, n in ((P, "_P_"), (Q, "_P_′")):
            f.dot(*at(z)); s = 1.11; f.text(at((z[0] * s, 0))[0], at((0, z[1] * s))[1] + 4, n)
        f.dot(*at(P1), "c", 3.8); f.dot(*at(Q1), "c", 3.8); f.dot(*at(M), "b", 5); f.text(at(M)[0] + 8, at(M)[1] + 18, "_M_")
    with Fig("marks", 230) as f:
        at = frame(128, 115, 15)
        R, n = 7, 12
        g = lambda t: 1 / math.sqrt(R * R * (math.cos(t) ** 2 / 16 + math.sin(t) ** 2 / 9) - 1)
        N = 24000; h = 2 * math.pi / N; acc, G = 0, [0]
        t0 = math.radians(15)
        for i in range(N): acc += h * g(t0 + (i + .5) * h); G.append(acc)
        marks, i = [], 0
        for j in range(n):
            while G[i] < acc * j / n: i += 1
            marks.append(t0 + i * h)
        for j in range(n):
            assert abs((step(marks[j], R) - marks[(j + 4) % n]) % (2 * math.pi) - 0) < 3e-3 or abs((step(marks[j], R) - marks[(j + 4) % n]) % (2 * math.pi) - 2 * math.pi) < 3e-3
        ell(f, at, 7, 7, "l", THIN); ell(f, at, 4, 3, "wash"); ell(f, at, 4, 3, "l", THIN)
        curve(f, at, [ring(marks[j], R) for j in (0, 4, 8)], "l", ' stroke-width="1.6"', True)
        curve(f, at, [ring(marks[j], R) for j in (2, 6, 10)], "l", MOSS, True)
        for j, t in enumerate(marks): f.dot(*at(ring(t, R)), "a" if j % 2 == 0 and j % 4 == 0 else "b" if j % 4 == 2 else "c", 4)
