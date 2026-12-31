"""Draw the figures of the readings on convex sets. Positions are computed from the mathematics.

    python3 tools/reading_figures_convex.py [name of a reading, or a part of it]
"""
import itertools as it
import math

from reading_figures_linear import Fig, n1, reading

DASH, DOTS = ' stroke-dasharray="5 4"', ' stroke-dasharray="1.5 4"'
cross = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points):
    """The corners of the hull, turning to the left."""
    p = sorted(set(points))
    def half(q):
        h = []
        for x in q:
            while len(h) > 1 and cross(h[-2], h[-1], x) <= 1e-9:
                h.pop()
            h.append(x)
        return h[:-1]
    return half(p) + half(p[::-1]) if len(p) > 1 else p


def frame(ox, oy, s):
    """The place on the paper of a point of the plane."""
    return lambda p: (ox + s * p[0], oy - s * p[1])


def poly(f, at, points, k="l", more="", close=True):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, points)) + ("Z" if close else ""), k, more)


def ring(f, at, c, r, s, k="l", more=""):
    x, y = at(c)
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r * s)}"{more}/>')


def clip(points, a, b, c):
    """The part of a convex polygon with ax + by <= c."""
    out = []
    for p, q in zip(points, points[1:] + points[:1]):
        u, v = (a * x + b * y - c for x, y in (p, q))
        if u <= 0:
            out.append(p)
        if u * v < 0:
            t = u / (u - v)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


if reading("dev.geo.helly.few.crumbs-and-coin"):
    with Fig("sides", 132) as f:
        at = frame(128, 118, 46)
        t = [(-1.8, 0), (1.8, 0), (0.3, 2)]
        for i in range(3):                      # each side a little longer than itself, so that one sees three sets
            a, b = t[i], t[(i + 1) % 3]
            f.line(*at(a), *at(b))
        for p in t:
            f.dot(*at(p))

    with Fig("compromise", 172) as f:
        s = 34
        at = frame(48, 146, s)
        x = [(0, 0), (4, 0), (0, 4), (1, 1)]
        poly(f, at, [x[0], x[2], x[3]], "wash")
        poly(f, at, [x[0], x[2], x[3]])
        m = tuple(sum(p[i] for p in x) / 4 for i in (0, 1))
        assert m == (1.25, 1.25) and max(p[0] for p in (x[0], x[2], x[3])) == 1
        for p in x:
            f.dot(*at(p))
        f.dot(*at(m), "c")
        for p, name, dx, dy, a in ((x[0], "_x_₁", -10, 5, "end"), (x[1], "_x_₂", 10, 5, "start"), (x[2], "_x_₃", -10, 5, "end"), (x[3], "_x_₄", 8, 16, "start"), (m, "the middle", 10, -5, "start")):
            f.text(at(p)[0] + dx, at(p)[1] + dy, name, a)

    with Fig("square", 132) as f:
        s = 74
        for ox, big in ((26, (0, 2)), (156, (1, 3))):
            at = frame(ox, 104, s)
            c = [(0, 0), (1, 0), (1, 1), (0, 1)]
            poly(f, at, c, "h")
            f.line(*at(c[big[0]]), *at(c[big[1]]))
            for i, (p, name) in enumerate(zip(c, "abcd")):
                f.dot(*at(p), "a" if i in big else "c", 6.5 if i in big else 3)
                f.text(at(p)[0] + (-13 if p[0] == 0 else 13), at(p)[1] + 5, f"_{name}_")
            f.dot(*at((.5, .5)), "b")
            f.text(at((.5, .5))[0], at((.5, .5))[1] + 19, "_p_")

if reading("dev.geo.helly.smallest.five-seventy-eight"):
    with Fig("flat", 176) as f:
        s = 15
        at = frame(128, 92, s)
        ring(f, at, (0, 0), 5, s, "wash")
        ring(f, at, (0, 0), 5, s)
        c, r = (0, -12), 13
        arc = [(r * math.cos(a), -12 + r * math.sin(a)) for a in (math.radians(58 + i) for i in range(65))]
        poly(f, at, arc, "l", DASH, False)
        for p in ((-5, 0), (5, 0), (0, 1)):
            assert abs(math.dist(p, c) - r) < 1e-9
            f.dot(*at(p))
        f.dot(*at((0, 0)), "c", 3.5)
        f.text(at((0, 0))[0], at((0, 0))[1] + 20, "radius 5")
        f.text(252, 84, "radius 13", "end", 12)

    with Fig("jung", 164) as f:
        x0, y0, s = 34, 128, 13.5
        lim = 10 / math.sqrt(2)
        f.path(f"M{x0} {y0}H246", "h")
        f.path(f"M{x0} {n1(y0 - s * lim)}H246", "h", DASH)
        for n in range(1, 13):
            r = 10 * math.sqrt(n / (2 * n + 2))
            assert r < lim
            f.dot(x0 + 17 * n - 6, y0 - s * r, "a", 4)
            if n in (1, 2, 3, 6, 12):
                f.text(x0 + 17 * n - 6, y0 + 16, str(n), size=12)
        f.text(x0 - 6, y0 - s * 5 + 4, "5", "end", 12)
        f.text(x0 - 6, y0 - s * lim + 4, "7.07", "end", 12)
        f.text(140, y0 + 30, "dimension", size=11.5)

A, B, C3 = (0, 0), (1.8, 0), (.9, 1.5)
if reading("dev.geo.helly.walls.nearly-one-point"):
    with Fig("almost", 196) as f:
        s = 47
        at = frame(128 - .9 * s, 130, s)
        for c, name, dx, dy in ((A, "_a_", -12, 10), (B, "_b_", 12, 10), (C3, "_c_", 0, -10)):
            ring(f, at, c, 1, s)
            f.dot(*at(c), "a", 3.5)
            f.text(at(c)[0] + dx, at(c)[1] + dy, name)
    with Fig("gap", 168) as f:
        t = math.sqrt(.19)
        s = 780
        at = frame(128 - .9 * s, 60 + .5 * s, s)
        L = (1 - t * .5) / .9
        tri = [(.9, t), (L, .5), (1.8 - L, .5)]
        for x, y in tri:
            assert 1 - .9 * x - t * y <= 1e-9 and 1 + .9 * (x - 1.8) - t * y <= 1e-9 and y <= .5 + 1e-9
        poly(f, at, tri, "wash")
        far = lambda p, q, k: (p[0] + k * (q[0] - p[0]), p[1] + k * (q[1] - p[1]))
        f.path("M20 60H236", "l")
        f.line(*at(far(tri[0], tri[1], -1.2)), *at(far(tri[0], tri[1], 1.6)))
        f.line(*at(far(tri[0], tri[2], -1.2)), *at(far(tri[0], tri[2], 1.6)))
        f.text(128, 30, "the third disc")
        f.text(36, 128, "the first")
        f.text(222, 128, "the second")
    with Fig("hexagon", 186) as f:
        s = 21
        at = frame(150, 100, s)
        pts = [(a - c, b - c) for a in (0, 1) for b in (2, 3) for c in (0, 3)]
        h = hull(pts)
        assert len(h) == 6 and all(q - p >= 1 for p, q in pts)
        f.path("M40 100H240M150 14V176", "h")
        poly(f, at, h, "wash")
        poly(f, at, h)
        f.line(*at((-3.9, -3.4)), *at((3.2, 3.7)), "l")
        f.dot(*at((0, 0)))
        f.text(at((0, 0))[0] + 10, at((0, 0))[1] + 17, "0", "start")
        f.text(238, 116, "_z_₁")
        f.text(136, 22, "_z_₂")

if reading("dev.geo.helly.corners.rubber-band"):
    with Fig("band", 128) as f:
        s = 42
        at = frame(128, 62, s)
        x0, x1 = at((-1, 0))[0], at((1, 0))[0]
        d = f"M{x0} {62 - s}H{x1}A{s} {s} 0 0 1 {x1} {62 + s}H{x0}A{s} {s} 0 0 1 {x0} {62 - s}Z"
        f.path(d, "wash")
        for c in ((-1, 0), (1, 0)):
            ring(f, at, c, 1, s, "h")
        f.path(d, "l")
        for p in ((-1, 1), (1, 1), (-1, -1), (1, -1)):
            f.dot(*at(p))
        f.path("M20 20H236", "l", DASH)
        f.text(at((1, 1))[0] + 6, 14, "(1, 1)", "start", 12)
    with Fig("cube", 162) as f:
        ex, ey, ez = (72, 14), (34, -26), (0, -72)
        at = lambda p: (62 + sum(c * e[0] for c, e in zip(p, (ex, ey, ez))), 126 + sum(c * e[1] for c, e in zip(p, (ex, ey, ez))))
        V = list(it.product((0, 1), repeat=3))
        face = [(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, face)) + "Z", "wash")
        for a, b in it.combinations(V, 2):
            if sum(map(lambda x, y: x != y, a, b)) == 1:
                hidden = (0, 1, 0) in (a, b)
                f.path("M{} {}L{} {}".format(*map(n1, (*at(a), *at(b)))), "h" if hidden else "l", DASH if hidden else "")
        f.raw('<path class="l" style="stroke-width:3" d="M{} {}L{} {}"/>'.format(*map(n1, (*at((1, 0, 1)), *at((1, 1, 1))))))
        f.dot(*at((1, 1, 1)), "a", 5.5)
    with Fig("needle", 170) as f:
        rx, ry, cx, cy = 78, 24, 146, 88
        f.path(f"M{cx - rx} 24V152", "l")
        f.raw(f'<ellipse class="l" cx="{cx}" cy="{cy}" rx="{rx}" ry="{ry}"/>')
        for a in (40, 90, 150, -40, -90, -150, 0):
            q = (cx + rx * math.cos(math.radians(a)), cy - ry * math.sin(math.radians(a)))
            f.dot(*q, "a", 3.6)
        for y in (24, 152):
            f.dot(cx - rx, y)
        f.dot(cx - rx, cy, "c", 5)

if reading("dev.geo.helly.middle.endless-vote"):
    with Fig("foot", 150) as f:
        at = frame(38, 118, 36)
        a, b, c, p = (0, 0), (5, 0), (1.6, 2.6), (2.7, 1.3)
        poly(f, at, [a, b, c], "h")
        for x, name, dx, dy in ((a, "_A_", -12, 8), (b, "_B_", 13, 8), (c, "_C_", 0, -10)):
            f.dot(*at(x))
            f.text(at(x)[0] + dx, at(x)[1] + dy, name)
        for x in (a, b):
            f.line(*at(p), *at(x))
        f.arrow(*at(p), *at((p[0], 0)), 0, "l", (7, 6))
        f.dot(*at(p), "b")
        f.dot(*at((p[0], 0)), "c")
        f.text(at(p)[0] + 11, at(p)[1] - 5, "_p_", "start")
        f.text(at(p)[0], at((0, 0))[1] + 19, "_q_")
    with Fig("false", 186) as f:
        s = 40
        at = frame(118, 108, s)
        f.path("M24 108H236M118 16V176", "h")
        f.line(*at((-1.9, 1.9)), *at((1.65, -1.65)))
        for (x, y), n in (((-1, 2), 50), ((2, -1), 50)):
            for k in range(n):                     # a heap of fifty
                r, w = 1.9 * math.sqrt(k), k * 2.39996
                X, Y = at((x, y))
                f.dot(X + r * math.cos(w), Y + r * math.sin(w), "a", 1.5)
        f.dot(*at((0, 0)), "a", 4)
        f.text(146, 60, "50", "start")
        f.text(at((2, -1))[0], at((2, -1))[1] - 20, "50")
        f.text(42, 156, "_x_ + _y_ ≤ 0", "start", 12)
    with Fig("region", 186) as f:
        P = [(0, 0), (6, 1), (2, 6), (3, 2.4), (4.4, 3.4), (1.4, 2.8), (2.6, 4), (5.4, 5.2), (3.6, .9)]
        area = [(-9, -9), (15, -9), (15, 15), (-9, 15)]
        # A line through two of the crumbs with at most two crumbs strictly on one side: the good places are not on this side.
        for a, b in it.permutations(P, 2):
            if sum(cross(a, b, q) < -1e-9 for q in P) <= 2:
                area = clip(area, b[1] - a[1], a[0] - b[0], (b[1] - a[1]) * a[0] - (b[0] - a[0]) * a[1])
        assert len(area) > 2
        cen = tuple(sum(p[i] for p in area) / len(area) for i in (0, 1))
        for k in range(720):
            w = math.pi * k / 360
            assert sum((q[0] - cen[0]) * math.cos(w) + (q[1] - cen[1]) * math.sin(w) >= 0 for q in P) >= 3
        at = frame(46, 164, 24.5)
        poly(f, at, hull(P), "h")
        poly(f, at, area, "b")
        for q in P:
            f.dot(*at(q), "a", 4)

if reading("dev.geo.helly.groups.seven-crumbs"):
    with Fig("seven", 176) as f:
        P = [(0, 3.4), (-2.6, 1.8), (-2.9, -1.2), (-.9, -2.4), (1.9, -2.2), (3.3, .2), (1.9, 2.2)]
        at = frame(124, 96, 24)
        t, s1, s2 = (P[0], P[3], P[4]), (P[1], P[5]), (P[2], P[6])
        u = cross(*s2, s1[0]) / (cross(*s2, s1[0]) - cross(*s2, s1[1]))
        z = tuple(s1[0][i] + u * (s1[1][i] - s1[0][i]) for i in (0, 1))
        assert 0 < u < 1 and len({cross(t[i], t[(i + 1) % 3], z) > 0 for i in range(3)}) == 1
        assert cross(*s1, s2[0]) * cross(*s1, s2[1]) < 0
        poly(f, at, t, "wash")
        poly(f, at, t)
        f.line(*at(s1[0]), *at(s1[1]))
        f.line(*at(s2[0]), *at(s2[1]))
        for q in P:
            f.dot(*at(q))
        f.dot(*at(z), "c")
    with Fig("colours", 150) as f:
        R, G, U = [(1, 3), (-3, .5), (1.5, -2.5)], [(1, -2), (-2.6, -2), (.8, 2.4)], [(3.4, 0), (-2, 1.4), (-1, -2.8)]
        inside = lambda t: len({cross(t[i], t[(i + 1) % 3], (0, 0)) > 0 for i in range(3)}) == 1
        assert inside(R) and inside(G) and inside(U)
        bad, good = (R[0], G[0], U[0]), (R[0], G[0], U[1])
        assert not inside(bad) and inside(good)
        for ox, pick in ((62, bad), (192, good)):
            at = frame(ox, 78, 18)
            poly(f, at, pick, "wash")
            for t, more in ((R, ""), (G, DASH), (U, DOTS)):
                poly(f, at, t, "l", more)
            for q in pick:
                f.dot(*at(q), "a", 4.4)
            f.dot(*at((0, 0)), "c", 3.8)
