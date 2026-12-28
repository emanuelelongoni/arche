"""Draw the figures of the readings that join several subjects. Positions are computed from the mathematics.

    python3 tools/reading_figures_bridges.py [name of a reading, or a part of it]
"""
import math
import sys

import drill_figures as df

DEVS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    if WANTED not in dev:
        return False
    df.HERE.mkdir(parents=True, exist_ok=True)
    return True


def clock(k, n, cx, cy, r):
    """Place k/n of a full turn on a circle, clockwise, beginning at the top."""
    a = 2 * math.pi * k / n
    return cx + r * math.sin(a), cy - r * math.cos(a)


if reading("dev.lin.dimension.chains.the-trail"):
    # Which pairs of whole numbers are a sum and a difference: computed by going through all pairs.
    with Fig("lattice", 190) as f:
        reached = {(x + y, x - y) for x in range(-9, 10) for y in range(-9, 10)}
        g = 26
        f.line(24, 95, 232, 95, "h"); f.line(128, 8, 128, 182, "h")
        for a in range(-4, 5):
            for b in range(-3, 4):
                hit = (a, b) in reached
                f.dot(128 + g * a, 95 - g * b, "a" if hit else "c", 4.6 if hit else 3.4)
        f.text(128 + g + 2, 95 + 19, "(1, 0)", size=12)
    # Images inside each other, one point of the trail in each ring.
    with Fig("trail", 176) as f:
        boxes = [(8, 8, 240, 160), (62, 28, 178, 120), (112, 46, 120, 84), (158, 62, 66, 52)]
        for i, (x, y, w, h) in enumerate(boxes):
            f.box(x, y, w, h, "l\" fill=\"none" if i else "wash", 24)
        pts = [(35, 88), (87, 88), (135, 88), (180, 88)]
        for p, q in zip(pts, pts[1:]):
            f.arrow(*p, *q, -22)
        for i, p in enumerate(pts):
            f.dot(*p, "b" if i == 0 else "a", 5.4)
        for (x, y), s in zip(pts, ("_y_", "_f_(_y_)", "_f_²(_y_)", "_f_³(_y_)")):
            f.text(x, y + 21, s, size=12)
        f.text(206, 92, "…")
    # Points that keep a distance delta: no disc of radius delta contains a later point.
    with Fig("clear", 176) as f:
        f.box(6, 6, 244, 164, "wash", 30)
        r, pts = 44, [(58, 62), (118, 52), (92, 116), (166, 98), (214, 60)]
        assert all(math.dist(p, q) > r for i, p in enumerate(pts) for q in pts[i + 1:])
        for i, (x, y) in enumerate(pts):
            f.raw(f'<circle class="h" fill="none" cx="{x}" cy="{y}" r="{r / 2}"/>')
            f.dot(x, y, "b" if i == 0 else "a", 5)
        f.text(58, 34, "_y_", size=13)
        f.line(58, 62, 58 - r / 2 * .8, 62 + r / 2 * .6, "x"); f.text(27, 92, "_δ_/2", size=12)
    # The fractions with a power of 2 as denominator, as positions of a hand, up to the sixteenths.
    with Fig("clock", 188) as f:
        f.raw('<circle class="h" fill="none" cx="128" cy="94" r="70"/>')
        for k in range(16):
            d = 16 // math.gcd(k, 16)
            x, y = clock(k, 16, 128, 94, 70)
            f.dot(x, y, "b" if d == 1 else "a", {1: 8, 2: 7, 4: 5.6, 8: 4.2, 16: 2.8}[d])
            if d in (1, 2, 4):
                u, v = clock(k, 16, 128, 94, 50)
                f.text(u, v + 5, {0: "0", 4: "¼", 8: "½", 12: "¾"}[k])
    # Doubling: what the images keep of the whole numbers, and what the kernels take of the group D.
    with Fig("doubling", 178) as f:
        for i in range(4):
            y = 30 + 36 * i
            for k in range(9):
                f.dot(14 + 11.5 * k, y, "a" if k % 2 ** i == 0 else "c", 3.6 if k % 2 ** i == 0 else 1.6)
            for k in range(8):
                x, z = clock(k, 8, 196, y, 13)
                dead = k * 2 ** i % 8 == 0
                f.dot(x, z, "a" if dead else "c", 3.6 if dead else 1.6)
        f.text(60, 166, "still reached"); f.text(196, 166, "sent to 0")

if reading("dev.geo.affine.average.ask-everybody"):
    # The plane x + y + z = 1, seen from the direction (1, 1, 1).
    with Fig("loaf", 200) as f:
        def at(x, y, z):
            assert abs(x + y + z - 1) < 1e-9
            return 128 + 88 * (y - x) / 2 * 1.7320508, 118 + 88 * ((x + y) / 2 - z)
        P = [at(1, 0, 0), at(0, 1, 0), at(0, 0, 1)]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in P) + "Z", "wash")
        for i in range(3):
            m = [sum(P[j][k] for j in range(3) if j != i) / 2 for k in (0, 1)]
            f.line(*P[i], *m, "h")
        for x, y in P:
            f.dot(x, y, "a", 5)
        f.dot(*at(1 / 3, 1 / 3, 1 / 3), "b", 6.4)
        f.text(P[0][0] + 6, P[0][1] + 20, "(1, 0, 0)", size=12); f.text(P[1][0] - 6, P[1][1] + 20, "(0, 1, 0)", size=12)
        f.text(P[2][0], P[2][1] - 9, "(0, 0, 1)", size=12)
    # W, a first complement, its mirror image in W, and the complement of the averaged projection.
    with Fig("lines", 200) as f:
        def through(a, k, r=80):
            c, s = math.cos(math.radians(a)), math.sin(math.radians(a))
            f.line(128 - r * c, 100 + r * s, 128 + r * c, 100 - r * s, k)
            return 128 + (r + 13) * c, 100 - (r + 13) * s + 4
        w, u0 = 20, 65
        x, y = through(w, "l"); f.text(x, y, "_W_", size=13)
        x, y = through(u0, "h"); f.text(x, y, "_U_₀", size=13)
        x, y = through(2 * w - u0, "h"); f.text(x, y, "_gU_₀", size=13)
        x, y = through(w + 90, "x"); f.text(x, y, "_U_", size=13)
        f.dot(128, 100, "a", 3.6)

if reading("dev.geo.motions.invariants.rubber-sheet"):
    def tri(f, p, q, r, k="l"):
        f.path(f"M{n1(p[0])} {n1(p[1])}L{n1(q[0])} {n1(q[1])}L{n1(r[0])} {n1(r[1])}Z", k)

    # A triangle with a right angle, stretched in the direction of a slanted line by the factor 1.7.
    with Fig("sheet", 150) as f:
        T = [(0, 0), (56, 0), (0, 74)]
        a, k = math.radians(25), 1.7
        c, s = math.cos(a), math.sin(a)

        def stretch(p):
            u = (p[0] * c + p[1] * s) * (k - 1)
            return p[0] + u * c, p[1] + u * s
        S = [stretch(p) for p in T]
        for pts, x0, y0 in ((T, 18, 124), (S, 114, 126)):
            at = [(x0 + x, y0 - y) for x, y in pts]
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in at) + "Z", "wash"); tri(f, *at)
            f.dot((at[0][0] + at[2][0]) / 2, (at[0][1] + at[2][1]) / 2, "b", 5)
        f.path("M18 115H27V124", "h")
    # Two scales in opposite directions: groups of maps and what they keep for points on a line.
    with Fig("scales", 226) as f:
        L = ["keep distances", "keep shapes", "affine", "photographs"]
        R = ["distances", "angles", "ratios on a line", "cross ratios"]
        for i, (l, r) in enumerate(zip(L, R)):
            y = 30 + 52 * i
            f.box(6, y - 16, 110, 30, "wash", 10); f.text(61, y + 3, l, size=12)
            f.box(142, y - 16, 108, 30, "h\" fill=\"none", 10); f.text(196, y + 3, r, size=12)
            if i < 3:
                f.arrow(61, y + 12, 61, y + 38, 0, cut=(3, 3)); f.arrow(196, y + 38, 196, y + 12, 0, cut=(3, 3))
    # The triangle of one seventh, with its corners computed.
    with Fig("seventh", 190) as f:
        A, B, C = (20, 164), (236, 164), (92, 18)
        div = lambda p, q: (p[0] + (q[0] - p[0]) / 3, p[1] + (q[1] - p[1]) / 3)
        bar = lambda a, b, c: tuple((a * A[i] + b * B[i] + c * C[i]) / 7 for i in (0, 1))
        inner = [bar(1, 4, 2), bar(4, 2, 1), bar(2, 1, 4)]
        area = lambda p, q, r: abs((q[0] - p[0]) * (r[1] - p[1]) - (r[0] - p[0]) * (q[1] - p[1]))
        assert abs(area(*inner) * 7 - area(A, B, C)) < 1e-6
        E, H, K = div(B, C), div(C, A), div(A, B)
        for p, q, x, y in ((A, E, inner[0], inner[1]), (B, H, inner[0], inner[2]), (C, K, inner[1], inner[2])):
            for z in (x, y):
                assert area(p, q, z) < 1e-6
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in inner) + "Z", "wash")
        tri(f, A, B, C)
        for p, q in ((A, E), (B, H), (C, K)):
            f.line(*p, *q, "h")
        for (x, y), t, dx, dy in ((A, "_A_", -8, 14), (B, "_B_", 9, 14), (C, "_C_", 0, -7), (E, "_D_", 13, 0), (H, "_E_", -11, 0), (K, "_F_", 0, 17)):
            f.text(x + dx, y + dy, t, size=13)
