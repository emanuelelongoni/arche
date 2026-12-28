"""Draw the figures of the readings on linear algebra. Positions are computed from the mathematics.

    python3 tools/reading_figures_linear.py [name of a reading, or a part of it]
"""
import itertools as it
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


def good(x, y, n, mod=None):
    """The first n terms of the list in which each term is the sum of the two before."""
    a = [x, y]
    while len(a) < n:
        a.append(a[-1] + a[-2] if mod is None else (a[-1] + a[-2]) % mod)
    return a


if reading("dev.lin.spaces.laws.adding-and-scaling"):
    # The list 1, 2, 3, 5, ... as 1E + 2F, each term a bar of two parts.
    with Fig("stack", 176) as f:
        E, F, S = good(1, 0, 8), good(0, 2, 8), good(1, 2, 8)
        h, y0 = 3.9, 150
        for i, (a, b, c) in enumerate(zip(E, F, S)):
            assert a + b == c
            x = 22 + 27 * i
            if a:
                f.raw(f'<rect class="a" x="{x}" y="{n1(y0 - a * h)}" width="17" height="{n1(a * h)}"/>')
            if b:
                f.raw(f'<rect class="b" x="{x}" y="{n1(y0 - c * h)}" width="17" height="{n1(b * h)}"/>')
            f.text(x + 8.5, y0 + 17, str(c))
        f.line(14, y0, 240, y0, "h")

    # Four parts of the plane: a line through 0, a line beside 0, a quarter, two lines.
    with Fig("four", 218) as f:
        for k, (cx, cy) in enumerate(((66, 50), (190, 50), (66, 158), (190, 158))):
            f.line(cx - 46, cy, cx + 46, cy, "h"); f.line(cx, cy - 42, cx, cy + 42, "h")
            if k == 0:
                f.line(cx - 44, cy + 22, cx + 44, cy - 22, "l")
            if k == 1:
                f.line(cx - 44, cy + 6, cx + 44, cy - 38, "l")
            if k == 2:
                f.box(cx, cy - 42, 46, 42, "wash", r=0); f.line(cx, cy, cx + 46, cy); f.line(cx, cy - 42, cx, cy)
            if k == 3:
                f.line(cx - 46, cy, cx + 46, cy); f.line(cx, cy - 42, cx, cy + 42)
            f.dot(cx, cy, "a" if k != 1 else "c", 3.6)
            f.text(cx - 44, cy - 32, str(k + 1), size=12)

    # v -> v + v among the four hours, and among the four pairs.
    with Fig("doubles", 150) as f:
        at = {0: (62, 42), 1: (102, 82), 2: (62, 122), 3: (22, 82)}
        for v, (x, y) in at.items():
            w = 2 * v % 4
            f.loop(x, y - 7) if w == v else f.arrow(x, y, *at[w], cut=(12, 12))
            f.text(x, y + 5, str(v))
        at = {(0, 0): (192, 50), (1, 0): (148, 118), (0, 1): (192, 128), (1, 1): (236, 118)}
        for v, (x, y) in at.items():
            w = tuple(2 * i % 2 for i in v)
            f.loop(x, y - 7) if w == v else f.arrow(x, y, *at[w], cut=(12, 13))
            f.text(x, y + 5, f"{v[0]}, {v[1]}")

    # Real multiples of 1 + i/2, and the plane of all complex multiples.
    with Fig("halo", 150) as f:
        ox, oy, u = 118, 84, 44
        f.box(12, 8, 232, 134, "wash", r=14)
        f.line(16, oy, 240, oy, "h"); f.line(ox, 12, ox, 138, "h")
        P = lambda z: (ox + u * z.real, oy - u * z.imag)
        z = 1 + .5j
        f.line(*P(-2.2 * z), *P(2.6 * z), "l")
        for r in (-2, -1, 0, 1, 2):
            f.dot(*P(r * z), "a", 3.6)
        x, y = P(z); f.text(x + 4, y + 17, "1 + ½_i_", "start", 12)
        x, y = P(1j * z); f.dot(x, y, "b", 4); f.text(x - 8, y - 3, "_i_ times it", "end", 12)

    # The powers of 8 among the remainders by 11, on a circle.
    with Fig("round", 208) as f:
        p = [pow(8, k, 11) for k in range(10)]
        assert pow(8, 10, 11) == 1 and len(set(p)) == 10 and all((p[k] + p[(k + 1) % 10]) % 11 == p[(k + 2) % 10] for k in range(10))
        P = lambda k: (128 + 78 * math.sin(math.pi * k / 5), 106 - 78 * math.cos(math.pi * k / 5))
        for k in range(10):
            f.arrow(*P(k), *P(k + 1), bend=-6, k="h", cut=(13, 13))
            f.text(P(k)[0], P(k)[1] + 5, str(p[k]))
        f.text(128, 111, "times 8", size=12)


if reading("dev.lin.spaces.span.what-is-reached"):
    # Three lamps, and the switches between them.
    with Fig("lamps", 176) as f:
        P = [(128, 30), (212, 140), (44, 140)]
        for (i, j), s, (dx, dy) in (((0, 1), "_a_", (18, -4)), ((1, 2), "_b_", (0, 21)), ((0, 2), "_c_", (-18, -4))):
            (x, y), (u, v) = P[i], P[j]
            f.line(x, y, u, v)
            mx, my = (x + u) / 2, (y + v) / 2
            f.box(mx - 9, my - 6, 18, 12, "wash", r=4)
            f.text(mx + dx, my + dy, s)
        for x, y in P:
            f.dot(x, y, "c", 11)
        f.text(128, 35, "1", size=12); f.text(212, 145, "2", size=12); f.text(44, 145, "3", size=12)

    # The eight states; dark the ones with an even number of lit lamps.
    with Fig("cube", 204) as f:
        ex, ey, ez = (92, 14), (44, -36), (0, -92)
        P = lambda v: (44 + sum(c * e[0] for c, e in zip(v, (ex, ey, ez))), 152 + sum(c * e[1] for c, e in zip(v, (ex, ey, ez))))
        V = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
        for v in V:
            for i in range(3):
                if not v[i]:
                    w = tuple(c + (k == i) for k, c in enumerate(v))
                    f.line(*P(v), *P(w), "h")
        reached = {tuple((p * a + q * b) % 2 for a, b in zip((1, 1, 0), (0, 1, 1))) for p in (0, 1) for q in (0, 1)}
        assert reached == {v for v in V if sum(v) % 2 == 0} and (1, 0, 1) in reached
        name = {(0, 0, 0): "0", (1, 1, 0): "_a_", (0, 1, 1): "_b_", (1, 0, 1): "_c_"}
        for v in V:
            x, y = P(v)
            f.dot(x, y, "a" if v in reached else "c", 5.4)
            if v in name:
                f.text(x + (-13 if v == (0, 0, 0) else 14), y + (6 if v != (0, 1, 1) else -4), name[v])
        x, y = P((1, 0, 0)); f.text(x + 6, y + 21, "(1, 0, 0)", size=12)

    def lines(f, o, dirs, reach=1.0):
        for d in dirs:
            f.line(o[0] - reach * d[0], o[1] + reach * d[1], o[0] + reach * d[0], o[1] - reach * d[1], "h")

    with Fig("cross", 172) as f:
        o, u, w = (112, 100), (84, 14), (22, 62)
        lines(f, o, ((118, 118 / 6), (22 * 1.35, 62 * 1.35)), 1)
        q = (u[0] + w[0], u[1] + w[1]); at = lambda v: (o[0] + v[0], o[1] - v[1])
        f.line(*at(u), *at(q), "h"); f.line(*at(w), *at(q), "h")
        for v, s, (dx, dy) in ((u, "_u_", (4, 19)), (w, "_w_", (-15, 3)), (q, "_u_ + _w_", (-2, -11))):
            f.arrow(*o, *at(v), cut=(0, 5)); f.dot(*at(v), "a" if v != q else "b"); f.text(at(v)[0] + dx, at(v)[1] + dy, s)
        f.dot(*o, "a", 3.4)
        f.text(18, 134, "_U_"); f.text(76, 150, "_W_")

    with Fig("trap", 176) as f:
        o, s = (90, 128), 92
        for d in ((s * 1.35, 0), (0, s * 1.2), (s * 1.15, s * 1.15)):
            f.line(o[0] - .3 * d[0], o[1] + .3 * d[1], o[0] + d[0], o[1] - d[1], "h")
        f.line(o[0] + s, o[1], o[0] + s, o[1] - s, "h"); f.line(o[0], o[1] - s, o[0] + s, o[1] - s, "h")
        for v, k in (((s, 0), "c"), ((0, s), "c"), ((s, s), "a")):
            f.dot(o[0] + v[0], o[1] - v[1], k)
        f.dot(*o, "a", 3.4)
        f.text(o[0] + s, o[1] + 20, "_w_"); f.text(o[0] - 14, o[1] - s + 5, "_x_"); f.text(o[0] + s + 14, o[1] - s + 12, "_w_ + _x_", "start")
        f.text(226, 145, "_W_"); f.text(74, 20, "_X_"); f.text(50, 154, "_U_")


if reading("dev.lin.spaces.solutions.one-and-all"):
    # The pond that doubles and loses 100, begun with 101, 100 and 99.
    with Fig("fish", 190) as f:
        X, Y = (lambda n: 34 + 25 * n), (lambda a: 158 - .54 * a)
        f.line(28, Y(0), 246, Y(0), "h")
        for c, k in ((1, "b"), (0, "a"), (-1, "c")):
            a, pts = 100 + c, []
            for n in range(8):
                assert a == 100 + c * 2 ** n
                pts.append((X(n), Y(max(a, 0))))
                a = 2 * a - 100
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "h")
            for x, y in pts:
                f.dot(x, y, k, 3.6)
        for n in (0, 7):
            f.text(X(n), Y(0) + 18, str(n))
        f.text(X(3.5), Y(0) + 18, "years", size=12)
        f.text(X(5) + 6, Y(166), "from 101", "end", 12); f.text(X(7) + 8, Y(100) + 5, "100", "start", 12); f.text(X(4.6), Y(30), "from 99", "end", 12)

    # A map from the plane to a line: the solutions for each value lie on parallels.
    with Fig("parallel", 200) as f:
        d, s = (96, 28), 30
        for k in range(-1, 3):
            y0 = 96 - k * s
            f.line(118 - d[0], y0 + d[1], 118 + d[0], y0 - d[1], "l" if k == 0 else "h")
            if k:
                x = -40 + 26 * k
                f.dot(118 + x, y0 - x * d[1] / d[0], "b", 4)
        f.dot(118, 96, "a", 4.4); f.text(118, 117, "0")
        f.text(220, 72, "ker _T_", "start", 12)
        f.text(128, 168, "every parallel is the set of", size=12); f.text(128, 184, "solutions for one right side", size=12)

    # ln|x| and the same with another constant to the right of 0.
    with Fig("pieces", 176) as f:
        P = lambda x, y: (128 + 36 * x, 92 - 26 * y)
        f.line(12, 92, 244, 92, "h"); f.line(128, 10, 128, 166, "h")
        def curve(sign, c, k):
            xs = [math.exp(-2.6 + c * 0 + i * (math.log(3.1) + 2.6) / 60) for i in range(61)]
            f.path("M" + "L".join("{} {}".format(*map(n1, P(sign * x, math.log(x) + c))) for x in xs if -2.8 < math.log(x) + c < 3), k)
        curve(-1, 0, "l"); curve(1, 0, "l"); curve(1, 1.4, "h")
        f.text(20, 58, "ln |_x_|", "start", 12); f.text(196, 82, "ln |_x_|", "start", 12); f.text(150, 28, "ln |_x_| + _C_", "start", 12)

    # The hours with 4x = 8 on a clock with twelve hours.
    with Fig("clock", 178) as f:
        P = lambda k, r: (128 + r * math.sin(math.pi * k / 6), 88 - r * math.cos(math.pi * k / 6))
        f.raw('<circle class="h" fill="none" cx="128" cy="88" r="62"/>')
        for k in range(12):
            f.dot(*P(k, 62), "a" if 4 * k % 12 == 8 else "b" if 4 * k % 12 == 0 else "c", 5.2 if 4 * k % 12 in (0, 8) else 3)
            f.text(P(k, 78)[0], P(k, 78)[1] + 5, str(k), size=12.5)


if reading("dev.lin.spaces.quotient.make-it-zero"):
    # The cube seen along (1, 1, 1): the images of the unit vectors add up to zero.
    with Fig("cube", 212) as f:
        E3 = [(math.cos(math.radians(a)), -math.sin(math.radians(a))) for a in (90, 210, 330)]
        P = lambda v: (128 + 74 * sum(c * e[0] for c, e in zip(v, E3)), 106 + 74 * sum(c * e[1] for c, e in zip(v, E3)))
        V = list(it.product((0, 1), repeat=3))
        assert len({tuple(round(c, 6) for c in P(v)) for v in V}) == 7
        for v in V:
            for i in range(3):
                if not v[i]:
                    f.line(*P(v), *P(tuple(c + (k == i) for k, c in enumerate(v))), "h")
        for v in V:
            x, y = P(v)
            mid = len(set(v)) == 1
            if v != (1, 1, 1):
                f.dot(x, y, "a" if mid else "b", 5.6 if mid else 4.6)
            if not mid:
                up = y < 60
                f.text(x + (0 if abs(x - 128) < 1 else 11 if x > 128 else -11), y + (5 if abs(x - 128) > 1 else -11 if up else 21), "".join(map(str, v)), "middle" if abs(x - 128) < 1 else "start" if x > 128 else "end", 12.5)
        f.text(144, 110, "000, 111", "start", 11)

    with Fig("factor", 158) as f:
        A, B, C = (128, 24), (44, 128), (212, 128)
        for (x, y), s in ((A, "_V_"), (B, "_V_ / _W_"), (C, "_Y_")):
            f.text(x, y + 5, s)
        f.arrow(*A, *B, cut=(16, 18)); f.arrow(*A, *C, cut=(16, 16)); f.arrow(*B, *C, cut=(30, 14))
        f.text(74, 72, "_π_"); f.text(184, 72, "_T_"); f.text(130, 150, "_T_"); f.line(127, 136.5, 136, 136.5)

    # The sets of solutions of a map from the plane to a line, and the right sides under them.
    with Fig("fibres", 196) as f:
        f.box(30, 14, 196, 108, "wash", r=14); f.line(30, 170, 226, 170, "h")
        for k in range(-3, 4):
            x = 128 + 27 * k
            f.line(x, 22, x, 114, "l" if k == 0 else "h"); f.dot(x, 170, "a" if k == 0 else "b", 4)
        f.dot(128, 68, "a", 3.6)
        f.arrow(128, 122, 128, 166, cut=(4, 8)); f.text(142, 149, "_T_"); f.text(117, 73, "0"); f.text(128, 190, "0")
        f.text(14, 72, "_V_"); f.text(14, 175, "_Y_")

    # The push (x, y) -> (x + y, y): a line C and its image, levels 0, 1, 2.
    with Fig("shear", 176) as f:
        O, u = (62, 140), 52
        P = lambda x, y: (O[0] + u * x, O[1] - u * y)
        for y in range(3):
            f.line(16, P(0, y)[1], 244, P(0, y)[1], "l" if y == 0 else "h")
        C = .3
        f.line(*P(-.25 * C, -.25), *P(2.35 * C, 2.35), "h"); f.line(*P(-.25 * (C + 1), -.25), *P(2.35 * (C + 1), 2.35), "h")
        for y in (1, 2):
            f.arrow(*P(C * y, y), *P(C * y + y, y), cut=(6, 7)); f.dot(*P(C * y, y), "b", 4); f.dot(*P(C * y + y, y), "a", 4)
        f.dot(*O, "a", 3.6)
        f.text(236, 158, "_W_"); f.text(P(2.35 * C, 2.35)[0] - 15, 26, "_C_"); f.text(P(2.35 * 1.3, 2.35)[0] + 4, 24, "_f_(_C_)", "start")


if reading("dev.lin.bases.basis.one-name"):
    # Pascal's triangle with straight columns: a column added from the top gives the number down and right.
    with Fig("pascal", 212) as f:
        P = lambda n, k: (34 + 34 * k, 24 + 28 * n)
        col = [math.comb(n, 2) for n in range(2, 6)]
        assert sum(col) == math.comb(6, 3) == 20
        x, y = P(2, 2); u, v = P(5, 2); f.box(x - 12, y - 14, 24, v - y + 28, "wash", r=12)
        a, b = P(6, 3); f.raw(f'<circle class="h" fill="none" cx="{a}" cy="{b}" r="13"/>')
        for n in range(7):
            for k in range(n + 1):
                f.text(P(n, k)[0], P(n, k)[1] + 5, str(math.comb(n, k)), size=13.5)

    # The point (3, 1) = 2 (1, 1) + 1 (1, -1), in both nets.
    with Fig("lattices", 196) as f:
        u = 40; P = lambda x, y: (64 + u * x, 112 - u * y)
        for i in range(-1, 5):
            f.line(*P(i, -1.7), *P(i, 2.4), "h")
        for j in range(-1, 3):
            f.line(*P(-1.3, j), *P(4.5, j), "h")
        assert (2 * 1 + 1 * 1, 2 * 1 + 1 * -1) == (3, 1)
        for i in range(4):
            f.dot(*P(i, i) if i < 3 else P(3, 1), "a", 3.4)
        f.arrow(*P(0, 0), *P(1, 1), cut=(0, 4)); f.arrow(*P(1, 1), *P(2, 2), cut=(4, 4)); f.arrow(*P(2, 2), *P(3, 1), cut=(4, 6))
        f.arrow(*P(0, 0), *P(1, 0), cut=(0, 3)); f.arrow(*P(1, 0), *P(2, 0), cut=(3, 3)); f.arrow(*P(2, 0), *P(3, 0), cut=(3, 3)); f.arrow(*P(3, 0), *P(3, 1), cut=(3, 7))
        f.dot(*P(3, 1), "b", 5.4)
        f.text(P(3, 1)[0] + 10, P(3, 1)[1] - 8, "(3, 1)", "start", 13); f.text(P(0, 0)[0] - 11, P(0, 0)[1] + 17, "0")

    # The squares, their differences, and the differences of these.
    with Fig("table", 172) as f:
        rows = [[n * n for n in range(6)]]
        while any(rows[-1]):
            rows.append([b - a for a, b in zip(rows[-1], rows[-1][1:])])
        assert [r[0] for r in rows] == [0, 1, 2, 0]
        X = lambda i, j: 34 + 38 * j + 19 * i
        f.path(f"M{X(0, 0)} 26L{X(3, 0)} 146", "wash", ' stroke-width="24" stroke-linecap="round" style="stroke:var(--wash,#dfe8d5)"')
        for i, r in enumerate(rows):
            for j, c in enumerate(r):
                f.text(X(i, j), 31 + 40 * i, str(c))


if reading("dev.lin.bases.existence.always-a-basis"):
    # The list of the example, read from the left: a vector is kept if it is new over Q.
    with Fig("kept", 150) as f:
        from fractions import Fraction
        def rank(rows):
            rows, r = [[Fraction(c) for c in v] for v in rows], 0
            for c in range(3):
                p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
                if p is None:
                    continue
                rows[r], rows[p] = rows[p], rows[r]
                for i in range(len(rows)):
                    if i != r:
                        q = rows[i][c] / rows[r][c]
                        rows[i] = [a - q * b for a, b in zip(rows[i], rows[r])]
                r += 1
            return r
        L = [(1, 0, 1), (2, 0, 2), (0, 1, 1), (1, 1, 2), (0, 0, 1)]
        kept = [rank(L[:k + 1]) > rank(L[:k]) for k in range(5)]
        assert kept == [True, False, True, False, True]
        for k, v in enumerate(L):
            x = 32 + 48 * k
            f.dot(x, 30, "a" if kept[k] else "c", 6.5)
            f.path(f"M{x - 11} 52L{x - 16} 52L{x - 16} 128L{x - 11} 128M{x + 11} 52L{x + 16} 52L{x + 16} 128L{x + 11} 128", "l" if kept[k] else "h")
            for i, c in enumerate(v):
                f.text(x, 71 + 24 * i, str(c), size=14)


if reading("dev.lin.bases.maps.any-values"):
    # Points (m + n sqrt 2, m) of an additive function with f(1) = 1 and f(sqrt 2) = 0.
    with Fig("wild", 210) as f:
        X, Y = (lambda x: 128 + 52 * x), (lambda y: 105 - 7.4 * y)
        f.line(16, 105, 240, 105, "h"); f.line(128, 8, 128, 202, "h")
        for m in range(-12, 13):
            for n in range(-12, 13):
                x = m + n * math.sqrt(2)
                if abs(x) <= 2:
                    f.dot(X(x), Y(m), "a" if (m, n) in ((0, 0), (1, 0), (0, 1)) else "b", 3)
        for x in (-2, 2):
            f.line(X(x), 8, X(x), 196, "h"); f.text(X(x), 208, str(x).replace("-", "\u2212"), size=12)

    # A map of the plane given by the images of two basis vectors.
    with Fig("grid", 150) as f:
        def net(o, u, w, r=range(-1, 3)):
            P = lambda x, y: (o[0] + x * u[0] + y * w[0], o[1] - x * u[1] - y * w[1])
            for i in r:
                f.line(*P(i, -1.2), *P(i, 2.2), "h"); f.line(*P(-1.2, i), *P(2.2, i), "h")
            f.arrow(*P(0, 0), *P(1, 0), cut=(0, 1)); f.arrow(*P(0, 0), *P(0, 1), cut=(0, 1))
            f.dot(*P(0, 0), "a", 3)
            return P
        P = net((42, 94), (26, 0), (0, 26)); Q = net((178, 92), (22, 4), (9, 21))
        f.arrow(106, 128, 142, 128, cut=(0, 0)); f.text(124, 119, "_T_")
        f.text(P(1, 0)[0] + 6, P(1, 0)[1] + 16, "_b_", size=13); f.text(P(0, 1)[0] - 9, P(0, 1)[1] - 2, "_c_", size=13)
        f.text(Q(1, 0)[0] + 9, Q(1, 0)[1] + 16, "_T_(_b_)", size=13); f.text(Q(0, 1)[0] - 20, Q(0, 1)[1] - 2, "_T_(_c_)", size=13)

    with Fig("cut", 144) as f:
        u, (x0, y0) = 58, (41, 14)
        f.box(x0, y0, 3 * u, 2 * u, "wash", r=0)
        for x, y, w, h in ((0, 0, 3, 0), (0, 2, 3, 0), (0, 0, 0, 2), (3, 0, 0, 2), (2, 0, 0, 2), (2, 1, 1, 0)):
            f.line(x0 + u * x, y0 + u * y, x0 + u * (x + w), y0 + u * (y + h))
        f.path(f"M{x0} {y0 + u}L{x0 + 2 * u} {y0 + u}", "l", ' stroke-dasharray="2 5"')


if reading("dev.lin.bases.matrix.two-tables"):
    # The reflection in the line through (1, 2), over the rational numbers.
    with Fig("mirror", 224) as f:
        u = 44; P = lambda x, y: (104 + u * x, 128 - u * y)
        T = lambda x, y: ((-3 * x + 4 * y) / 5, (4 * x + 3 * y) / 5)
        assert all(abs(a - b) < 1e-9 for v, w in (((1, 2), (1, 2)), ((2, -1), (-2, 1))) for a, b in zip(T(*v), w))
        f.line(*P(-1, -2), *P(1.3, 2.6), "l")
        for v, name, d in (((1, 0), "(1, 0)", (22, 13)), ((2, -1), "_w_", (12, 8))):
            t = T(*v)
            f.line(*P(*v), *P(*t), "h")
            f.arrow(*P(0, 0), *P(*v), cut=(0, 3)); f.arrow(*P(0, 0), *P(*t), cut=(0, 3))
            f.dot(*P(*v), "b", 4); f.dot(*P(*t), "a", 4)
            f.text(P(*v)[0] + d[0], P(*v)[1] + d[1], name, size=13)
        f.text(P(-2, 1)[0] + 2, P(-2, 1)[1] - 10, "\u2212_w_", size=13); f.text(P(-.6, .8)[0] + 2, P(-.6, .8)[1] - 9, "_T_(1, 0)", size=13)
        f.arrow(*P(0, 0), *P(1, 2), cut=(0, 3)); f.dot(*P(1, 2), "a", 4); f.text(P(1, 2)[0] + 13, P(1, 2)[1] + 8, "_u_", size=13)
        f.dot(*P(0, 0), "a", 3)

    with Fig("square", 170) as f:
        A, B, C, D = (62, 30), (194, 30), (62, 138), (194, 138)
        for (x, y), s in ((A, "old names"), (B, "old names"), (C, "new names"), (D, "new names")):
            f.text(x, y + 5, s, size=13)
        f.arrow(*A, *B, cut=(38, 38)); f.arrow(*C, *D, cut=(38, 38)); f.arrow(*C, *A, cut=(16, 14)); f.arrow(*B, *D, cut=(16, 14))
        f.text(128, 21, "_A_"); f.text(128, 158, "_P_\u207b\u00b9_AP_"); f.text(48, 89, "_P_"); f.text(214, 89, "_P_\u207b\u00b9")


if reading("dev.lin.dimension.size.changing-places"):
    # The new vector v = 1 + x in the plane of 1 and x, and x^2 outside of it.
    with Fig("swap", 196) as f:
        O = (104, 112); e = {"_x_": (-62, 40), "1": (84, 16), "_x_\u00b2": (0, -92)}
        P = lambda a, b, c=0: (O[0] + a * e["1"][0] + b * e["_x_"][0] + c * e["_x_\u00b2"][0], O[1] + a * e["1"][1] + b * e["_x_"][1] + c * e["_x_\u00b2"][1])
        f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in (P(-.25, -.25), P(1.35, -.25), P(1.35, 1.25), P(-.25, 1.25))) + "Z", "wash")
        f.line(*P(1, 0), *P(1, 1), "h"); f.line(*P(0, 1), *P(1, 1), "h")
        for q, n, d in ((P(1, 0), "1", (10, -4)), (P(0, 1), "_x_", (-9, -5)), (P(0, 0, 1), "_x_\u00b2", (14, 4)), (P(1, 1), "_v_", (12, 4))):
            f.arrow(*O, *q, cut=(0, 1)); f.text(q[0] + d[0], q[1] + d[1], n)
        f.dot(*O, "a", 3)

    # Four chairs. In each row one more of the independent vectors sits down where an old vector was.
    with Fig("places", 206) as f:
        rows = [["w1", "w2", "w3", "w4"], ["w1", "u1", "w3", "w4"], ["u2", "u1", "w3", "w4"], ["u2", "u1", "w3", "u3"]]
        sub_ = {"1": "\u2081", "2": "\u2082", "3": "\u2083", "4": "\u2084"}
        X, Y = (lambda i: 44 + 56 * i), (lambda j: 26 + 50 * j)
        for j, row in enumerate(rows):
            assert len(set(row)) == 4 and (j == 0 or sum(a != b for a, b in zip(row, rows[j - 1])) == 1)
            for i, n in enumerate(row):
                f.box(X(i) - 19, Y(j) - 15, 38, 30, "wash" if n[0] == "u" else "l", r=6)
                f.text(X(i), Y(j) + 5, f"_{n[0]}_{sub_[n[1]]}")
                if j and rows[j - 1][i] != n:
                    f.arrow(X(i), Y(j - 1) + 16, X(i), Y(j) - 16, cut=(1, 1))

    # A network without round trips, a new road, and the way between its ends.
    with Fig("roads", 158) as f:
        T = {"a": (34, 118), "p": (70, 60), "q": (128, 36), "b": (196, 74), "r": (26, 36), "s": (170, 16), "t": (110, 92), "m": (226, 124)}
        way = [("a", "p"), ("p", "q"), ("q", "b")]; rest = [("r", "p"), ("s", "q"), ("t", "p"), ("m", "b")]
        assert len(way) + len(rest) == len(T) - 1
        for x, y in rest:
            f.line(*T[x], *T[y], "l")
        for x, y in way:
            f.line(*T[x], *T[y], "l")
        f.path(f"M{T['a'][0]} {T['a'][1]}Q120 160 {T['b'][0]} {T['b'][1]}", "l", ' stroke-dasharray="5 4"')
        for n, (x, y) in T.items():
            f.dot(x, y, "a", 4)
        f.text(22, 134, "_a_"); f.text(210, 72, "_b_")


if reading("dev.lin.dimension.equal.two-for-one"):
    # The polynomial of degree 4 through (0, 3), (1, 1), (2, 4), (3, 1), (4, 5).
    with Fig("curve", 176) as f:
        p = lambda x: x ** 4 - 47 / 6 * x ** 3 + 19 * x ** 2 - 85 / 6 * x + 3
        pts = ((0, 3), (1, 1), (2, 4), (3, 1), (4, 5))
        assert all(abs(p(x) - y) < 1e-9 for x, y in pts)
        X, Y = (lambda x: 34 + 48 * x), (lambda y: 142 - 20 * y)
        f.line(18, Y(0), 242, Y(0), "h"); f.line(X(0), 8, X(0), 154, "h")
        f.path("M" + "L".join(f"{X(i / 40):.1f} {Y(p(i / 40)):.1f}" for i in range(-3, 164)), "l")
        for x, y in pts:
            f.dot(X(x), Y(y), "b", 4); f.line(X(x), 139, X(x), 145, "h"); f.text(X(x) - (0 if x else 8), 160, str(x), size=12)

    # A basis of V in two parts: two vectors of the kernel, three added ones.
    with Fig("parts", 164) as f:
        for i in range(5):
            x, ker = 26 + 38 * i + (6 * (i - 2) if i > 2 else 0), i < 2
            f.box(x, 22, 32, 28, "wash" if ker else "l", r=6)
            f.text(x + 16, 41, f"_b_{chr(0x2081 + i)}" if ker else f"_a_{chr(0x2081 + i - 2)}")
            if ker:
                f.arrow(x + 16, 52, 62, 116, cut=(0, 4))
            else:
                f.arrow(x + 16, 52, x + 16, 112, cut=(0, 2)); f.box(x - 2.5, 112, 37, 28, "l", r=6)
                f.text(x + 16, 131, f"_T_(_a_{chr(0x2081 + i - 2)})", size=13)
        f.text(62, 131, "0"); f.text(12, 41, "_V_"); f.text(12, 131, "_Y_")

    with Fig("shift", 118) as f:
        for j, row in enumerate((["_a_\u2080", "_a_\u2081", "_a_\u2082", "0", "\u2026"], ["0", "_a_\u2080", "_a_\u2081", "_a_\u2082", "\u2026"])):
            for i, t in enumerate(row):
                f.box(18 + 46 * i, 12 + 62 * j, 38, 30, "wash" if (i, j) == (0, 1) else "l", r=6); f.text(37 + 46 * i, 32 + 62 * j, t)
        for i in range(4):
            f.arrow(37 + 46 * i, 43, 83 + 46 * i, 73, cut=(2, 2))

    # A plate: five inner cells, and the border cells beside them. Corners that no inner cell touches are left out.
    with Fig("plate", 176) as f:
        inner = {(1, 1), (2, 1), (3, 1), (2, 2), (3, 2)}
        border = {(1, 0): 20, (2, 0): 30, (3, 0): 40, (0, 1): 10, (4, 1): 60, (1, 2): 0, (4, 2): 80, (2, 3): 10, (3, 3): 50}
        near = {(x + a, y + b) for x, y in inner for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1))} - inner
        assert near == set(border)
        u = 40; O = (28, 8)
        for (x, y) in inner | set(border):
            f.box(O[0] + u * x, O[1] + u * y, u, u, "l" if (x, y) in border else "wash", r=0)
            if (x, y) in inner:
                f.box(O[0] + u * x, O[1] + u * y, u, u, "l", r=0)
            f.text(O[0] + u * x + u / 2, O[1] + u * y + u / 2 + 5, str(border.get((x, y), "?")), size=13)


if reading("dev.lin.dimension.meeting.forced-to-share"):
    poly = lambda ps: "M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in ps) + "Z"
    # Two planes through 0: a level one and an upright one, with the common line.
    with Fig("planes", 184) as f:
        O = (128, 98); a, b, c = (74, 14), (-46, 30), (0, -66)          # a: the common line, b: level, c: upright
        P = lambda r, s, t: (O[0] + r * a[0] + s * b[0] + t * c[0], O[1] + r * a[1] + s * b[1] + t * c[1])
        f.path(poly([P(-1, -1, 0), P(1, -1, 0), P(1, 1, 0), P(-1, 1, 0)]), "wash")
        f.path(poly([P(-1, 0, -1), P(1, 0, -1), P(1, 0, 1), P(-1, 0, 1)]), "wash")
        f.path(poly([P(-1, -1, 0), P(1, -1, 0), P(1, 1, 0), P(-1, 1, 0)]), "h")
        f.path(poly([P(-1, 0, -1), P(1, 0, -1), P(1, 0, 1), P(-1, 0, 1)]), "h")
        f.line(*P(-1.25, 0, 0), *P(1.25, 0, 0), "l"); f.dot(*O, "a", 4)

    # dim U = 3, dim W = 4, dim of the intersection 2, dim of the sum 5: heights in steps of 34.
    with Fig("diamond", 190) as f:
        d = {"_U_ \u2229 _W_": (150, 2), "_U_": (84, 3), "_W_": (206, 4), "_U_ + _W_": (140, 5)}
        Y = lambda k: 172 - 34 * (k - 1.4)
        (i, u, w, s) = d
        assert d[s][1] + d[i][1] == d[u][1] + d[w][1] and d[s][0] - d[w][0] == d[u][0] - d[i][0]
        for k in range(2, 6):
            f.line(34, Y(k), 240, Y(k), "h"); f.text(22, Y(k) + 5, str(k), size=13)
        f.line(d[i][0], Y(2), d[w][0], Y(4)); f.line(d[u][0], Y(3), d[s][0], Y(5))
        for p, q in ((i, u), (w, s)):
            f.path(f"M{d[p][0]} {Y(d[p][1])}L{d[q][0]} {Y(d[q][1])}", "l", ' stroke-dasharray="5 4"')
        for n, (x, k) in d.items():
            f.dot(x, Y(k), "b", 5)
            f.text(x + {i: 0, u: -16, w: 18, s: 0}[n], Y(k) + {i: 21, u: -6, w: 5, s: -10}[n], n)

    with Fig("three", 150) as f:
        u = 46; Q = lambda x, y: (128 + u * x, 78 - u * y)
        for x, y, n, dx, dy in ((1, 0, "_U_", 12, 5), (0, 1, "_V_", 12, 2), (1, 1, "_W_", 12, 2)):
            r = 1.9 if (x, y) == (1, 0) else 1.45
            f.line(*Q(-r * x, -r * y), *Q(r * x, r * y)); f.text(Q(r * x, r * y)[0] + dx, Q(r * x, r * y)[1] + dy, n)
        f.dot(*Q(0, 0), "a", 4)

    with Fig("chain", 150) as f:
        O = (124, 92); a, b, c = (70, 12), (-46, 28), (0, -62)
        P = lambda r, s, t: (O[0] + r * a[0] + s * b[0] + t * c[0], O[1] + r * a[1] + s * b[1] + t * c[1])
        f.path(poly([P(-1, -1, 0), P(1, -1, 0), P(1, 1, 0), P(-1, 1, 0)]), "wash")
        f.line(*P(-1, 0, 0), *P(1, 0, 0)); f.arrow(*O, *P(0, 0, 1.2), k="h", cut=(0, 0)); f.dot(*O, "a", 4)
        f.text(O[0] - 10, O[1] - 7, "0"); f.text(P(1, 0, 0)[0] + 17, P(1, 0, 0)[1] + 5, "1"); f.text(P(.55, .75, 0)[0], P(.55, .75, 0)[1], "2"); f.text(P(.8, 0, .9)[0], P(.8, 0, .9)[1], "3")

    # Two patterns, with 4 and with 6 beats. They differ early, so that the picture does not answer the problem.
    with Fig("beats", 190) as f:
        p, q = (3, 1, 2, 1), (3, 1, 1, 2, 1, 1)
        for j, r in enumerate((p, q)):
            y = 82 + 84 * j
            f.line(16, y, 244, y, "h")
            for i in range(12):
                h = 18 * r[i % len(r)]
                f.box(20 + 18.6 * i, y - h, 12, h, "wash", r=0); f.box(20 + 18.6 * i, y - h, 12, h, "l" if i < len(r) else "h", r=0)

if reading("dev.lin.dual.basis.three-heights"):
    def area(f, p, X, Y, n=48):
        """The curve of p over 0..1, and the part between it and the axis."""
        c = [(X(i / n), Y(p(i / n))) for i in range(n + 1)]
        f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in [(X(0), Y(0))] + c + [(X(1), Y(0))]) + "Z", "wash")
        f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in c), "l")

    with Fig("heights", 164) as f:
        p = lambda x: .5 + 1.5 * x - 1.55 * x * x
        X, Y = (lambda x: 34 + 188 * x), (lambda y: 136 - 118 * y)
        area(f, p, X, Y); f.line(18, Y(0), 240, Y(0), "h")
        for x, n in ((0, "0"), (.5, "\u00bd"), (1, "1")):
            f.line(X(x), Y(0), X(x), Y(p(x))); f.dot(X(x), Y(p(x)), "a", 4); f.text(X(x), Y(0) + 19, n)

    with Fig("negative", 176) as f:
        p = lambda x: 4 * (x - .25) * (x - 1)
        assert p(0) == 1 and p(.25) == p(1) == 0
        X, Y = (lambda x: 34 + 188 * x), (lambda y: 108 - 84 * y)
        area(f, p, X, Y); f.line(18, Y(0), 240, Y(0), "h")
        for x, n, dx, dy in ((0, "0", 0, 19), (.25, "\u00bc", 9, -9), (1, "1", 0, 19)):
            f.dot(X(x), Y(p(x)), "a", 4); f.text(X(x) + dx, Y(0) + dy, n)

    # b_1 = (1, 0) and b_2 = (t, 1) for t = 0 and t = 1: the lines x - t y = 0, 1, 2.
    with Fig("tilted", 236) as f:
        u = 40
        for t, ox, oy in ((0, 84, 88), (1, 84, 204)):
            Q = lambda x, y: (ox + u * x, oy - u * y)
            for c in (0, 1, 2):
                f.line(*Q(c - .4 * t, -.4), *Q(c + 1.6 * t, 1.6), "h"); f.text(*Q(c + 1.6 * t, 1.75), str(c), size=13)
            f.arrow(*Q(0, 0), *Q(1, 0), cut=(0, 0)); f.arrow(*Q(0, 0), *Q(t, 1), cut=(0, 0)); f.dot(*Q(0, 0), "a", 3.6)
            f.text(Q(.5, 0)[0] - 14 * t, Q(0, 0)[1] + 17, "_b_\u2081"); f.text(Q(t, 1)[0] - 13 - 12 * t, Q(t, 1)[1] + 10, "_b_\u2082")

    with Fig("differences", 168) as f:
        row = [x ** 2 for x in range(5)]
        for k in range(4):
            for i, v in enumerate(row):
                f.text(40 + 44 * i + 22 * k, 28 + 38 * k, str(v), size=17 if i else 19)
                if i and k < 3:
                    x, y = 40 + 44 * i + 22 * k, 28 + 38 * k
                    f.line(x - 7, y + 6, x - 16, y + 20, "h"); f.line(x - 37, y + 6, x - 28, y + 20, "h")
            row = [b - a for a, b in zip(row, row[1:])]
        assert row == [0]                                      # after the row of zeros

if reading("dev.lin.rank.factor.from-what-you-know"):
    # Three spaces and three maps. The map that is looked for is dashed.
    def triangle(f, ox, oy, s, flip):
        A, B, C = (ox, oy), (ox + s, oy), (ox + s, oy + .82 * s)
        r = 13 if s > 110 else 11

        def go(p, q, k="l"):
            f.arrow(*(q + p if flip else p + q), k=k, cut=(r + 3, r + 3))
        go(A, B); go(A, C)
        # The third arrow, dashed: a line and its head.
        (x, y), (u, v) = (C, B) if flip else (B, C)
        d = 1 if v > y else -1
        f.path(f"M{x} {y + d * (r + 3)}L{u} {v - d * (r + 3)}", "l", ' stroke-dasharray="5 4"')
        f.path(f"M{u - 4} {v - d * (r + 8)}L{u} {v - d * (r + 3)}L{u + 4} {v - d * (r + 8)}", "l")
        for (x, y), n in zip((A, B, C), "YVZ" if flip else "VYZ"):
            f.text(x, y + 5, f"_{n}_")
        return A, B, C

    with Fig("triangle", 168) as f:
        triangle(f, 58, 26, 140, False)
        f.text(128, 17, "_T_", size=14); f.text(116, 98, "_S_", size=14); f.text(212, 88, "_R_", size=14)

    with Fig("partners", 122) as f:
        for ox, flip in ((20, False), (150, True)):
            triangle(f, ox, 22, 84, flip)
            f.text(ox + 42, 14, "_T_", size=13); f.text(ox + 33, 68, "_S_", size=13); f.text(ox + 96, 61, "_R_", size=13)

if reading("dev.lin.dual.annihilator.equations-of-a-subspace"):
    # W is the line through (3, 1); f(x, y) = c (x - 3 y), scaled so that f(v) = 1.
    with Fig("outside", 176) as f:
        d, v, u = (3, 1), (-.6, 1.15), 32
        g = lambda p: (p[0] * d[1] - p[1] * d[0]) / (v[0] * d[1] - v[1] * d[0])
        assert g(d) == 0 and g(v) == 1
        Q = lambda x, y: (112 + u * x, 146 - u * y)
        for c in (0, 1, 2):
            p = (c * v[0], c * v[1])
            assert abs(g(p) - c) < 1e-9
            a, b = (-2.7 - p[0]) / d[0], (3.3 - p[0]) / d[0]
            f.line(*Q(p[0] + a * d[0], p[1] + a * d[1]), *Q(p[0] + b * d[0], p[1] + b * d[1]), "l" if c == 0 else "h")
            x, y = Q(p[0] + b * d[0], p[1] + b * d[1]); f.text(x + 11, y + 4, str(c), size=13)
        f.arrow(*Q(0, 0), *Q(*v), cut=(0, 0)); f.dot(*Q(0, 0), "a", 4)
        f.text(Q(*v)[0] - 10, Q(*v)[1] - 6, "_v_"); f.text(Q(1.7, .3)[0], Q(1.7, .3)[1] + 10, "_W_")

    # A chain in a space of dimension 3 and the annihilators; dim U + dim U^0 = 3.
    with Fig("ladders", 212) as f:
        Y = lambda k: 180 - 50 * k
        L, R = 62, 194
        for k, (n, m) in enumerate((("0", "_V_*"), ("_P_", "_P_\u2070"), ("_L_", "_L_\u2070"), ("_V_", "0"))):
            f.line(L, Y(k), R, Y(3 - k), "h")
            f.dot(L, Y(k), "b", 4.4); f.dot(R, Y(3 - k), "b", 4.4)
            f.text(L - 20, Y(k) + 5, n); f.text(R + 22, Y(3 - k) + 5, m)
            if k:
                f.line(L, Y(k - 1) - 6, L, Y(k) + 6); f.line(R, Y(k - 1) - 6, R, Y(k) + 6)

    # The seven points are the vectors of F_2^3 other than 0; three lie on a line if their sum is 0.
    with Fig("seven", 214) as f:
        c, r = (128, 124), 98
        A = [(c[0] + r * math.cos(t), c[1] - r * math.sin(t)) for t in (math.pi / 2, math.pi * 7 / 6, math.pi * 11 / 6)]
        mid = lambda p, q: ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
        pos = {1: A[0], 2: A[1], 4: A[2], 3: mid(A[0], A[1]), 6: mid(A[1], A[2]), 5: mid(A[0], A[2]), 7: c}
        lines = [t for t in it.combinations(pos, 3) if t[0] ^ t[1] ^ t[2] == 0]
        assert len(lines) == 7
        f.raw(f'<circle class="l" cx="{c[0]}" cy="{c[1]}" r="{r / 2}"/>')
        for t in lines:
            if set(t) != {3, 5, 6}:
                p, q = max(it.combinations([pos[i] for i in t], 2), key=lambda e: math.dist(*e))
                f.line(*p, *q)
        for p in pos.values():
            f.dot(*p, "a", 5)

if reading("dev.lin.dual.transpose.all-lamps-on"):
    cells = [(i, j) for i in range(3) for j in range(3)]

    def switched(p):
        return {q for q in cells if abs(p[0] - q[0]) + abs(p[1] - q[1]) <= 1}

    def lamps(f, lit, plan, u=58):
        P = lambda i, j: (128 + u * (j - 1), 88 + u * (i - 1))
        for p in cells:
            for q in switched(p):
                if p < q:
                    f.line(*P(*p), *P(*q), "h")
        for p in cells:
            f.dot(*P(*p), "b" if p in lit else "c", 11)
            if p in plan:
                x, y = P(*p); f.raw(f'<circle class="l" cx="{x}" cy="{y}" r="17"/>')

    with Fig("square", 176) as f:
        assert len(switched((1, 1))) == 5
        lamps(f, switched((1, 1)), [(1, 1)])

    with Fig("five", 176) as f:
        plan = [(0, 0), (0, 2), (2, 0), (2, 2), (1, 1)]
        count = {q: sum(q in switched(p) for p in plan) for q in cells}
        assert set(count.values()) == {1, 3}
        lamps(f, {q for q in cells if count[q] % 2}, plan)

    # V and Y as bars; what T loses and reaches, and the same for the dual map.
    with Fig("arrows", 214) as f:
        def bar(x, y, h, cut, part):
            """A bar for a space; the part from the bottom to the cut, or above it, is shaded."""
            a, b = (y + h - cut, cut) if part == "low" else (y, h - cut)
            f.box(x, a, 46, b, "wash", r=0); f.box(x, y, 46, h, "l", r=0); f.line(x, y + h - cut, x + 46, y + h - cut)
        h = 78
        bar(42, 16, h, 30, "low"); bar(168, 16, h, 48, "low")
        f.arrow(88, 40, 168, 74, cut=(5, 5)); f.text(128, 44, "_T_", size=14)
        f.text(26, 60, "_V_"); f.text(230, 60, "_Y_")
        f.text(65, 84, "ker _T_", size=13); f.text(191, 75, "im _T_", size=13)
        bar(42, 122, h, 30, "up"); bar(168, 122, h, 48, "up")
        f.arrow(168, 188, 88, 148, cut=(5, 5)); f.text(128, 156, "_T_*", size=14)
        f.text(24, 166, "_V_*"); f.text(232, 166, "_Y_*")
        f.text(65, 151, "im _T_*", size=13); f.text(191, 141, "ker _T_*", size=13)

if reading("dev.lin.dual.second.baskets-and-prices"):
    def corners(f, names):
        for (x, y), n in zip(((56, 26), (200, 26), (56, 128), (200, 128)), names):
            f.text(x, y + 5, n)

    with Fig("square", 158) as f:
        corners(f, ("_V_", "_W_", "_V_**", "_W_**"))
        f.arrow(56, 26, 200, 26, cut=(18, 18)); f.arrow(56, 128, 200, 128, cut=(22, 22))
        f.arrow(56, 26, 56, 128, cut=(16, 16)); f.arrow(200, 26, 200, 128, cut=(16, 16))
        f.text(128, 17, "_f_", size=14); f.text(128, 119, "_f_**", size=14)
        f.text(34, 81, '_E_<tspan class="i" dy="3" style="font-size:10px">V</tspan>', size=14); f.text(222, 81, '_E_<tspan class="i" dy="3" style="font-size:10px">W</tspan>', size=14)

    with Fig("round", 158) as f:
        corners(f, ("_V_", "_W_", "_V_*", "_W_*"))
        f.arrow(56, 26, 200, 26, cut=(18, 18)); f.arrow(200, 128, 56, 128, cut=(20, 20))
        f.arrow(56, 26, 56, 128, cut=(16, 16)); f.arrow(200, 26, 200, 128, cut=(16, 16))
        f.text(128, 17, "_f_", size=14); f.text(128, 119, "_f_*", size=14)
        f.text(34, 81, '_\u03c6_<tspan class="i" dy="3" style="font-size:10px">V</tspan>', size=14); f.text(222, 81, '_\u03c6_<tspan class="i" dy="3" style="font-size:10px">W</tspan>', size=14)

if reading("dev.lin.rank.normal.sixteen-matrices"):
    def rank2(M):
        """The rank of a two by two matrix over the field with two elements."""
        (a, b), (c, d) = M
        return 2 if (a * d + b * c) % 2 else int(any((a, b, c, d)))

    # A map of rank 2 from dimension 4 to dimension 3, in two pairs of bases.
    with Fig("twice", 176) as f:
        A = ((1, 2, 0, 5), (0, 0, 1, 3), (1, 2, 1, 8))
        assert all(x + y == z for x, y, z in zip(*A))          # so the rank is 2
        J = [[int(i == j < 2) for j in range(4)] for i in range(3)]
        for ox, M in ((22, A), (152, J)):
            s = [(ox, 28 + 38 * j) for j in range(4)]
            t = [(ox + 82, 28 + 38 * i) for i in range(3)]
            for j in range(4):
                col = [i for i in range(3) if M[i][j]]
                for i in col:
                    f.arrow(*s[j], *t[i], cut=(8, 9))
                if not col:
                    f.arrow(*s[j], ox + 40, s[j][1], cut=(8, 0)); f.text(ox + 50, s[j][1] + 5, "0", size=13)
            for p in s:
                f.dot(*p, "a", 4.6)
            for p in t:
                f.dot(*p, "b", 4.6)

    # All sixteen matrices, sorted by rank.
    with Fig("sixteen", 206) as f:
        allm = [((a, b), (c, d)) for a, b, c, d in it.product((0, 1), repeat=4)]
        rows = [[M for M in allm if rank2(M) == r] for r in range(3)]
        assert [len(r) for r in rows] == [1, 9, 6]
        y = 14
        for r, ms in enumerate(rows):
            for k, M in enumerate(ms):
                x0, y0 = 66 + 34 * (k % 5), y + 34 * (k // 5)
                for i in range(2):
                    for j in range(2):
                        f.raw(f'<rect class="{"b" if M[i][j] else "h"}" {"" if M[i][j] else 'fill="none" '}x="{x0 + 12 * j}" y="{y0 + 12 * i}" width="12" height="12"/>')
            h = 34 * ((len(ms) + 4) // 5)
            f.text(30, y + h / 2, f"rank {r}", size=13)
            y += h + 10

if reading("dev.lin.rank.rows.thousand-rows"):
    # A = B C with small width; in the second picture one row of each side is shaded.
    def product(f, shade):
        s, w, x, y, i = 90, 16, 10, 18, 34
        if shade:
            f.box(x, y + i, s, 9, "b", r=0)
        f.box(x, y, s, s, "l", r=0); f.text(x + s / 2, y + 20, "_A_")
        f.text(x + s + 13, y + s / 2 + 5, "=")
        u = x + s + 26
        if shade:
            f.box(u, y + i, w, 9, "b", r=0)
        f.box(u, y, w, s, "l", r=0); f.text(u + w / 2, y + s + 17, "_B_")
        v = u + w + 8
        if shade:
            f.box(v, y, s, w, "b", r=0)
        f.box(v, y, s, w, "l", r=0); f.text(v + 45, y + w + 18, "_C_")

    for name in ("thin", "rows"):
        with Fig(name, 132) as f:
            product(f, name == "rows")

    # Two rows and two columns of a table, and where they cross.
    with Fig("cross", 168) as f:
        rows, cols, n, c = (1, 4), (2, 5), 7, 20
        x0, y0 = 58, 14
        for a, b in it.product(range(n), repeat=2):
            k = "b" if a in rows and b in cols else "wash" if a in rows or b in cols else None
            if k:
                f.box(x0 + c * b, y0 + c * a, c, c, k, r=0)
        for a in range(n + 1):
            f.line(x0, y0 + c * a, x0 + c * n, y0 + c * a, "h"); f.line(x0 + c * a, y0, x0 + c * a, y0 + c * n, "h")

if reading("dev.lin.rank.products.falling-ranks"):
    # The images of the powers as bars, and in each of them the part that is killed.
    with Fig("drops", 158) as f:
        ranks = (5, 3, 2, 1)
        lost = [a - b for a, b in zip(ranks, ranks[1:])] + [1]
        assert all(a >= b for a, b in zip(lost, lost[1:]))
        base, u = 126, 21
        for k, (r, d) in enumerate(zip(ranks, lost)):
            x = 26 + 56 * k
            f.box(x, base - u * r, 34, u * d, "wash", r=0); f.box(x, base - u * (r - d), 34, u * (r - d), "b", r=0)
            f.box(x, base - u * r, 34, u * r, "l", r=0)
            if k:
                f.line(x - 22, base - u * r, x, base - u * r, "h"); f.line(x - 22, base, x, base, "h")
            f.text(x + 17, base + 19, ("_I_", "_A_", "_A_\u00b2", "_A_\u00b3")[k])

if reading("dev.lin.det.sign.two-squares"):
    det = lambda p, q: p[0] * q[1] - p[1] * q[0]
    plus = lambda *ps: tuple(map(sum, zip(*ps)))

    def para(f, o, u, p, v, w, k="wash", names=("_v_", "_w_")):
        """The parallelogram with the sides v and w at the point p; o is the origin on paper."""
        Q = lambda q: (o[0] + u * q[0], o[1] - u * q[1])
        c = [Q(p), Q(plus(p, v)), Q(plus(p, v, w)), Q(plus(p, w))]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in c) + "Z", k)
        f.arrow(*c[0], *c[3], cut=(0, 0)); f.arrow(*c[0], *c[1], cut=(0, 0))
        n = max(math.dist(c[0], c[3]), 1); h = math.dist(c[0], c[1])
        s = 1 if det(v, w) > 0 else -1
        f.text((c[0][0] + c[1][0]) / 2, (c[0][1] + c[1][1]) / 2 + 4 + 12 * s, names[0], size=13)
        f.text((c[0][0] + c[3][0]) / 2 - 11, (c[0][1] + c[3][1]) / 2 + 3, names[1], size=13)

    # Two parallelograms over v on top of each other, and the one over v and w + w'.
    with Fig("add", 168) as f:
        v, w, w2 = (3, 0), (.9, 1.4), (-.5, 2.2)
        assert abs(det(v, plus(w, w2)) - det(v, w) - det(v, w2)) < 1e-9
        para(f, (22, 142), 30, (0, 0), v, w); para(f, (22, 142), 30, w, v, w2, names=("", "_w_\u2032"))
        para(f, (152, 142), 30, (0, 0), v, plus(w, w2), names=("_v_", ""))
        f.text(188, 88, "_w_ + _w_\u2032", size=13)

    # (3,1), (1,2), and the two slides to a rectangle.
    with Fig("slides", 236) as f:
        v, w = (3, 1), (1, 2)
        w1 = (w[0] - v[0] / 3, w[1] - v[1] / 3); v1 = (v[0] - .6 * w1[0], v[1] - .6 * w1[1])
        assert abs(w1[0]) < 1e-9 and abs(v1[1]) < 1e-9 and all(abs(d - 5) < 1e-9 for d in (det(v, w), det(v, w1), det(v1, w1)))
        para(f, (22, 100), 27, (0, 0), v, w); para(f, (150, 100), 27, (0, 0), v, w1, names=("_v_", "_w_\u2032")); para(f, (86, 212), 27, (0, 0), v1, w1, names=("_v_\u2032", "_w_\u2032"))

    # The level lines of w -> D(v, w).
    with Fig("sides", 186) as f:
        v, u, o = (2, .6), 30, (104, 118)
        Q = lambda q: (o[0] + u * q[0], o[1] - u * q[1])
        step = (-.6 / det(v, (-.6, 2)) * 2.4, 2 / det(v, (-.6, 2)) * 2.4)
        d = det(v, step)
        for c in (-1, 0, 1, 2):
            m = (c * step[0], c * step[1])
            assert abs(det(v, m) - c * d) < 1e-9
            a, b = -1.45, 1.75
            p, q = Q((m[0] + a * v[0], m[1] + a * v[1])), Q((m[0] + b * v[0], m[1] + b * v[1]))
            f.line(*p, *q, "l" if c == 0 else "h"); f.text(q[0] + 13, q[1] + 3, ("\u22121", "0", "1", "2")[c + 1], size=13)
        f.arrow(*Q((0, 0)), *Q(v), cut=(0, 0)); f.dot(*Q((0, 0)), "a", 4); f.text(Q(v)[0] - 6, Q(v)[1] + 17, "_v_")

if reading("dev.lin.det.unique.twenty-seven-terms"):
    # The 27 triples (i, j, k) as three squares; the six with different entries carry the sign of the permutation.
    with Fig("cube", 128) as f:
        s, left = 19, 0
        for i in (1, 2, 3):
            x0 = 25 + (i - 1) * 78
            f.text(x0 + 1.5 * s, 22, f"_i_ = {i}", size=13)
            for j, k in it.product((1, 2, 3), repeat=2):
                on = len({i, j, k}) == 3
                x, y = x0 + (k - 1) * s, 38 + (j - 1) * s
                f.box(x, y, s, s, "wash" if on else "h", r=0)
                if on:
                    p = (i, j, k)
                    sign = (-1) ** sum(p[a] > p[b] for a, b in ((0, 1), (0, 2), (1, 2)))
                    f.text(x + s / 2, y + s / 2 + 5, "+" if sign > 0 else "\u2212", size=15)
                    left += 1
            for a in (1, 2, 3):
                f.text(x0 + (a - .5) * s, 38 + 3 * s + 15, str(a), size=11)
                if i == 1:
                    f.text(x0 - 9, 38 + (a - .5) * s + 4, str(a), size=11)
        assert left == 6

if reading("dev.lin.tensors.universal.place-for-pairs"):
    # A rectangle a by b, the same with a doubled, and with both doubled, cut into copies of the first.
    with Fig("double", 132) as f:
        a, b, y0 = 34, 40, 104
        for x0, m, n in ((14, 1, 1), (70, 2, 1), (164, 2, 2)):
            for i, j in it.product(range(m), range(n)):
                f.box(x0 + i * a, y0 - (j + 1) * b, a, b, "wash", r=0)
            f.path(f"M{x0} {y0}h{m * a}v{-n * b}h{-m * a}Z", "l", ' fill="none"')
            f.text(x0 + m * a / 2, y0 + 18, ("2" if m == 2 else "") + "_a_", size=14)
            f.text(x0 + m * a + (13 if n == 2 else 9), y0 - n * b / 2 + 4, ("2" if n == 2 else "") + "_b_", size=14)

    # The universal property: from the pairs to X and to W, and one straight arrow between.
    with Fig("triangle", 168) as f:
        A, B, C = (128, 24), (44, 136), (212, 136)
        for (x, y), s in ((A, "_U_ \u00d7 _V_"), (B, "_X_"), (C, "_W_")):
            f.text(x, y + 5, s)
        for (x, y), side in ((B, -1), (C, 1)):
            x0, y0, x1, y1 = 128 + 26 * side, 34, x + 2 * side, y - 16
            cx, cy = (x0 + x1) / 2 + 26 * side, (y0 + y1) / 2 - 22
            d = math.hypot(x1 - cx, y1 - cy); ux, uy = (x1 - cx) / d, (y1 - cy) / d
            f.path(f"M{n1(x0)} {n1(y0)}Q{n1(cx)} {n1(cy)} {n1(x1)} {n1(y1)}", "l", ' fill="none"')
            for s in (-1, 1):
                f.line(x1, y1, x1 - 8 * ux + 4 * s * uy, y1 - 8 * uy - 4 * s * ux)
        f.arrow(*B, *C, cut=(14, 14)); f.text(46, 66, "_s_"); f.text(210, 66, "_f_"); f.text(128, 156, "_\u03c3_")

if reading("dev.lin.det.maps.same-factor"):
    det = lambda p, q: p[0] * q[1] - p[1] * q[0]
    T = lambda p: (3 * p[0] + 2 * p[1], p[0] + 3 * p[1])

    def slab(f, cx, cy, u, v, w, k="wash"):
        """The parallelogram with the sides v and w, its middle at (cx, cy)."""
        o = (cx - u * (v[0] + w[0]) / 2, cy + u * (v[1] + w[1]) / 2)
        Q = lambda q: (o[0] + u * q[0], o[1] - u * q[1])
        c = [Q((0, 0)), Q(v), Q((v[0] + w[0], v[1] + w[1])), Q(w)]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in c) + "Z", k)
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in c) + "Z", "h", ' fill="none"')
        f.arrow(*c[0], *c[1], cut=(0, 0))

    # The three pairs of sides of the table, before and after T.
    with Fig("three", 176) as f:
        for x, v, w, a in ((36, (1, 0), (0, 1), 1), (116, (1, 1), (0, 2), 2), (206, (2, 1), (1, -1), -3)):
            assert det(v, w) == a and det(T(v), T(w)) == 7 * a
            slab(f, x, 24, 9, v, w); slab(f, x, 112, 9, T(v), T(w))
            m = lambda n: str(n).replace("-", "\u2212")
            f.text(x, 57, m(a), size=13); f.text(x, 172, m(7 * a), size=13)

    # Two sides v, w of a square, each moved by t times its image: the two strips and the corner.
    with Fig("growth", 158) as f:
        s, a, b, x0, y0 = 92, 26, 22, 52, 136
        f.box(x0, y0 - s, s, s, "wash", r=0)
        f.path(f"M{x0} {y0}h{s}v{-s}h{-s}Z", "l", ' fill="none"')
        f.box(x0 + s, y0 - s, a, s, "h", r=0); f.box(x0, y0 - s - b, s, b, "h", r=0); f.box(x0 + s, y0 - s - b, a, b, "h", r=0)
        f.text(x0 + s / 2, y0 + 17, "_v_"); f.text(x0 - 12, y0 - s / 2 + 4, "_w_")
        f.text(x0 + s + a / 2, y0 + 17, "_tTv_", size=13); f.text(x0 - 19, y0 - s - b / 2 + 4, "_tTw_", size=13)

if reading("dev.lin.det.division.one-in-five"):
    # The integer points of the plane; dark are those that are x(3,1) + y(1,2) with integers x, y.
    with Fig("grid", 196) as f:
        u, ox, oy = 23, 64, 142
        Q = lambda x, y: (ox + u * x, oy - u * y)
        reached = {(3 * x + y, x + 2 * y) for x in range(-9, 10) for y in range(-9, 10)}
        c = [Q(0, 0), Q(3, 1), Q(4, 3), Q(1, 2)]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in c) + "Z", "wash")
        for x in range(-2, 7):
            for y in range(-2, 7):
                assert ((x, y) in reached) == ((2 * x - y) % 5 == 0)
                if y < 7 and (oy - u * y) > 4 and (oy - u * y) < 192:
                    f.dot(*Q(x, y), "d" if (x, y) in reached else "o", r=3.6 if (x, y) in reached else 1.8)
        f.arrow(*Q(0, 0), *Q(3, 1), cut=(4, 5)); f.arrow(*Q(0, 0), *Q(1, 2), cut=(4, 5))

if reading("dev.lin.det.clever.seventy-seven-years"):
    # The parabola through three points, computed from the three values.
    with Fig("curve", 150) as f:
        X, Y = (0.5, 2, 4.5), (1, 3, 1.5)
        def p(x):
            s = 0
            for i in range(3):
                q = Y[i]
                for j in range(3):
                    if j != i: q *= (x - X[j]) / (X[i] - X[j])
                s += q
            return s
        Q = lambda x, y: (20 + 40 * x, 132 - 32 * y)
        f.path("M" + "L".join(f"{n1(Q(x / 20, p(x / 20))[0])} {n1(Q(x / 20, p(x / 20))[1])}" for x in range(2, 101)), "l", ' fill="none"')
        f.line(*Q(0, 0), *Q(5.2, 0), "h")
        for i, x in enumerate(X):
            f.line(*Q(x, 0), *Q(x, p(x)), "h"); f.dot(*Q(x, Y[i]))
            f.text(Q(x, 0)[0], Q(x, 0)[1] + 15, "_x_" + "\u2081\u2082\u2083"[i])

    # A has 2 rows and 5 columns, B 5 rows and 2 columns; the numbers 2 and 4 are chosen.
    with Fig("choice", 142) as f:
        u, x0, y0, x1, y1 = 21, 14, 50, 170, 18
        for k in range(5):
            on = k in (1, 3)
            for i in range(2):
                f.box(x0 + u * k, y0 + u * i, u - 3, u - 3, "wash" if on else "h", r=2)
                f.box(x1 + u * i, y1 + u * k, u - 3, u - 3, "wash" if on else "h", r=2)
            f.text(x0 + u * k + 9, y0 - 7, str(k + 1), size=12)
            f.text(x1 - 11, y1 + u * k + 13, str(k + 1), size=12)
        f.text(x0 + 2.5 * u - 2, y0 + 2 * u + 16, "_A_"); f.text(x1 + u - 2, y1 + 5 * u + 14, "_B_")

if reading("dev.lin.det.permanent.all-signs-plus"):
    # Three persons, three tasks, the seven allowed pairs; one matching drawn strongly.
    with Fig("graph", 150) as f:
        table = ((1, 1, 0), (1, 1, 1), (0, 1, 1)); way = {0: 1, 1: 0, 2: 2}
        P = lambda i: (78, 28 + 46 * i)
        Q = lambda j: (188, 28 + 46 * j)
        assert sum(map(sum, table)) == 7 and all(table[i][j] for i, j in way.items())
        for i in range(3):
            for j in range(3):
                if table[i][j]: f.line(*P(i), *Q(j), "l" if way[i] == j else "h")
        for i, name in enumerate(("Ada", "Ben", "Cleo")):
            f.dot(*P(i)); f.dot(*Q(i)); f.text(P(i)[0] - 34, P(i)[1] + 5, name, size=13); f.text(Q(i)[0] + 20, Q(i)[1] + 5, str(i + 1), size=13)

    # All tilings of a board with two rows and three columns, found by trying.
    with Fig("tilings", 78) as f:
        def tile(free):
            if not free: return [[]]
            s = min(free); out = []
            for t in ((s[0], s[1] + 1), (s[0] + 1, s[1])):
                if t in free: out += [[(s, t)] + rest for rest in tile(free - {s, t})]
            return out
        ways = tile(frozenset((a, b) for a in range(2) for b in range(3)))
        assert len(ways) == 3
        u = 24
        for k, w in enumerate(ways):
            x, y = 4 + 83 * k, 14
            for a in range(2):
                for b in range(3):
                    if (a + b) % 2 == 0: f.box(x + u * b, y + u * a, u, u, "wash", r=0)
            for (a, b), (c, d) in w:
                f.box(x + u * b + 2, y + u * a + 2, u * (d - b + 1) - 4, u * (c - a + 1) - 4, "l", r=5)

if reading("dev.lin.rank.minors.root-in-the-answer"):
    # Rows 1 and 3 and columns 2 and 5 of a matrix with four rows and six columns; the crossings form a part.
    with Fig("part", 126) as f:
        u, x0, y0 = 28, 38, 8
        for i in range(4):
            for j in range(6):
                on = (i in (0, 2)) + (j in (1, 4))
                if on: f.box(x0 + u * j, y0 + u * i, u, u, "wash", r=0)
        for i in range(4):
            for j in range(6):
                both = i in (0, 2) and j in (1, 4)
                f.dot(x0 + u * j + 14, y0 + u * i + 14, "d" if both else "o", r=5 if both else 1.8)

if reading("dev.lin.invariant.lines.ten-times"):
    # The vector (1, 0) and its image (4, 2), each as a sum along the lines of (1, 1) and (1, -2).
    with Fig("parts", 230) as f:
        u, ox, oy = 44, 34, 158
        Q = lambda p: (ox + u * p[0], oy - u * p[1])
        a, b = (2 / 3, 2 / 3), (1 / 3, -2 / 3)
        A, B = (10 / 3, 10 / 3), (2 / 3, -4 / 3)
        T = lambda p: (4 * p[0] + p[1], 2 * p[0] + 3 * p[1])
        near = lambda p, q: abs(p[0] - q[0]) + abs(p[1] - q[1]) < 1e-9
        assert near(T(a), A) and near(T(b), B) and near(T((1, 0)), (4, 2))
        f.line(*Q((-0.5, -0.5)), *Q((3.55, 3.55)), "h"); f.line(*Q((-0.3, 0.6)), *Q((0.8, -1.6)), "h")
        f.line(*Q(A), *Q((4, 2)), "h"); f.line(*Q(B), *Q((4, 2)), "h"); f.line(*Q(a), *Q((1, 0)), "h"); f.line(*Q(b), *Q((1, 0)), "h")
        f.arrow(*Q((0, 0)), *Q((4, 2)), cut=(0, 3)); f.arrow(*Q((0, 0)), *Q((1, 0)), cut=(0, 3))
        for p in (a, b, A, B): f.dot(*Q(p), r=3)
        f.text(Q((1, 0))[0] + 22, Q((1, 0))[1] - 6, "(1, 0)", size=12); f.text(Q((4, 2))[0] + 12, Q((4, 2))[1] + 16, "(4, 2)", size=12)

if reading("dev.lin.invariant.field.quarter-turn"):
    # The plane over the field with five elements, and the four points that the quarter turn leads around.
    with Fig("five", 214) as f:
        P = lambda p: (40 + 38 * p[0], 188 - 38 * p[1])
        turn = lambda p: (p[1] % 5, -p[0] % 5)
        line = [(x, 2 * x % 5) for x in range(5)]
        assert all(turn(p) in line for p in line)
        for x in range(5):
            for y in range(5):
                f.dot(*P((x, y)), r=5 if (x, y) in line else 1.6)
        p = (1, 2)
        for _ in range(4):
            q = turn(p)
            f.arrow(*P(p), *P(q), cut=(9, 9))
            p = q
        assert p == (1, 2)
    # The three axes, seen along (1, 1, 1), and P that sends each to the next.
    with Fig("third", 200) as f:
        import math
        c = (116, 112)
        S = lambda d, r: (c[0] + r * math.cos(math.radians(d)), c[1] - r * math.sin(math.radians(d)))
        for d, n in ((210, "x"), (330, "y"), (90, "z")):
            f.arrow(*c, *S(d, 76), cut=(3, 0)); f.text(*S(d, 90), n, size=13)
            f.arrow(*S(d + 14, 60), *S(d + 106, 60), cut=(0, 0))
        f.dot(*c, r=3)

if reading("dev.lin.invariant.blocks.deck-of-cards"):
    # A deck of cards from the side, before and after the shear (x, y) -> (x + y, y).
    with Fig("cards", 128) as f:
        w, n, step = 78, 9, 9
        for i in range(n):
            y = 112 - step * i
            f.line(14, y, 14 + w, y, "h")
            f.line(14 + step * i, y, 14 + step * i + w, y)
            if i == n - 1: f.arrow(14, y - 10, 14 + step * i, y - 10, cut=(0, 0))
    # The four blocks, and beside them the subspace U with its parallels.
    with Fig("blocks", 132) as f:
        x, y, s, k = 16, 18, 92, 40
        f.line(x, y, x + s, y); f.line(x + s, y, x + s, y + s); f.line(x + s, y + s, x, y + s); f.line(x, y + s, x, y)
        f.line(x + k, y, x + k, y + s, "h"); f.line(x, y + k, x + s, y + k, "h")
        for tx, ty, l in ((x + k / 2, y + k / 2 + 5, "A"), (x + (k + s) / 2, y + k / 2 + 5, "C"), (x + k / 2, y + (k + s) / 2 + 5, "0"), (x + (k + s) / 2, y + (k + s) / 2 + 5, "D")):
            f.text(tx, ty, l, size=14)
        for i in range(-2, 3):
            f.line(134, 64 - 18 * i, 212, 64 - 18 * i, None if i == 0 else "h") if i else f.line(134, 64, 212, 64)
        f.text(222, 69, "U", size=13)
        f.arrow(150, 64, 184, 64, cut=(0, 0)); f.text(167, 58, "A", size=12)
        f.arrow(200, 46, 200, 28, cut=(0, 0)); f.text(210, 41, "D", size=12)

if reading("dev.lin.invariant.diagonal.twice-is-nothing"):
    # A table of three by three and its mirror image: which entries are exchanged.
    with Fig("mirror", 168) as f:
        P = lambda i, j: (56 + 58 * j, 26 + 56 * i)
        f.line(P(0, 0)[0] - 18, P(0, 0)[1] - 17, P(2, 2)[0] + 18, P(2, 2)[1] + 17, "h")
        for i in range(3):
            for j in range(3):
                f.dot(*P(i, j), r=4 if i != j else 2.5)
                if i < j:
                    f.arrow(*P(i, j), *P(j, i), cut=(8, 8)); f.arrow(*P(j, i), *P(i, j), cut=(8, 8))
    # The three polynomials with the value 1 at one of 0, 1, 2 and 0 at the other two.
    with Fig("parts", 176) as f:
        L = [lambda t: (t - 1) * (t - 2) / 2, lambda t: -t * (t - 2), lambda t: t * (t - 1) / 2]
        Q = lambda t, y: (48 + 66 * t, 128 - 84 * y)
        ts = [-0.3 + 0.1 * k for k in range(27)]
        assert all(abs(sum(l(t) for l in L) - 1) < 1e-9 for t in ts)
        f.line(*Q(-0.45, 0), *Q(2.45, 0), "h"); f.line(*Q(-0.45, 1), *Q(2.45, 1), "h")
        for l in L:
            for s, t in zip(ts, ts[1:]):
                if max(l(s), l(t)) < 1.45 and min(l(s), l(t)) > -0.5:
                    f.line(*Q(s, l(s)), *Q(t, l(t)))
        for k in range(3):
            f.dot(*Q(k, 1), r=3.2); f.dot(*Q(k, 0), r=2.4); f.text(Q(k, 0)[0], Q(k, 0)[1] + 34, str(k), size=12)
        f.text(Q(-0.45, 1)[0] - 9, Q(0, 1)[1] + 4, "1", size=12)

if reading("dev.lin.invariant.flag.point-line-plane"):
    # A point on a line on a plane, and one step out of the plane.
    with Fig("flag", 150) as f:
        a, b, c, d = (20, 126), (150, 126), (206, 66), (76, 66)
        for p, q in ((a, b), (b, c), (c, d), (d, a)):
            f.line(*p, *q, "h")
        o = (113, 96)
        f.line(48, 96 + 65 * 0.3, 178, 96 - 65 * 0.3)
        f.dot(*o, r=4)
        f.arrow(*o, 113, 20, cut=(4, 0))
        f.text(104, 112, "0", size=12)

if reading("dev.lin.annihilate.equation.one-more-than-itself"):
    # A projection of the plane onto one line along another, with a vector and its two parts.
    with Fig("projection", 176) as f:
        o = (70, 126)
        im, ke = (1.0, -0.18), (0.35, -1.0)          # directions of the image and of the kernel, on the screen
        P = lambda a, b: (o[0] + a * im[0] + b * ke[0], o[1] + a * im[1] + b * ke[1])
        f.line(*P(-50, 0), *P(142, 0)); f.line(*P(0, -36), *P(0, 104))
        a, b = 88, 66
        f.line(*P(a, 0), *P(a, b), "h"); f.line(*P(0, b), *P(a, b), "h")
        f.arrow(*o, *P(a, b), cut=(0, 0)); f.arrow(*o, *P(a, 0), cut=(0, 0)); f.arrow(*o, *P(0, b), cut=(0, 0))
        f.dot(*o, r=3)
        x, y = P(a, b); f.text(x + 10, y - 2, "v", size=13)
        x, y = P(a, 0); f.text(x + 4, y + 18, "Pv", size=13)
        x, y = P(0, b); f.text(x - 26, y + 2, "v − Pv", size=13)
        x, y = P(142, 0); f.text(x - 6, y + 20, "image", size=12)
        x, y = P(0, 104); f.text(x + 28, y + 8, "kernel", size=12)

if reading("dev.lin.annihilate.own.four-zeros"):
    # The equations between coefficients for size three, after multiplying: equal terms with opposite signs are joined.
    with Fig("cancel", 164) as f:
        rows = [("A³B₂", "", "A³"), ("A²B₁", "− A³B₂", "c₂A²"), ("AB₀", "− A²B₁", "c₁A"), ("", "− AB₀", "c₀I")]
        X, Y = (40, 100, 180), lambda i: 24 + 34 * i
        for i in range(3):
            f.line(X[0] + 22, Y(i) + 2, X[1] - 4, Y(i + 1) - 16)
        for i, (a, b, c) in enumerate(rows):
            for x, s in zip((X[0], X[1], 142, X[2]), (a, b, "=", c)):
                if s:
                    f.text(x, Y(i), s, size=15)

if reading("dev.lin.annihilate.nilpotent.hundredth-power"):
    # The places that can hold a nonzero number in the powers of a strictly upper triangular matrix of size four.
    with Fig("diagonals", 196) as f:
        n, A = 4, [[int(j > i) for j in range(4)] for i in range(4)]
        M = A
        for k in range(1, 5):
            x, y = 22 + 104 * ((k - 1) % 2), 18 + 92 * ((k - 1) // 2)
            assert all((M[i][j] > 0) == (j >= i + k) for i in range(n) for j in range(n))
            for i in range(n):
                for j in range(n):
                    f.dot(x + 18 * j, y + 16 * i, r=3.6 if M[i][j] else 1.2)
            f.text(x + 27, y + 72, "A" + "⁰¹²³⁴"[k] if k > 1 else "A", size=13)
            M = [[sum(M[i][l] * A[l][j] for l in range(n)) for j in range(n)] for i in range(n)]

if reading("dev.lin.annihilate.cyclic.move-the-list"):
    # A cyclic vector in dimension three: two steps to new vectors, and the third back to a combination of all.
    with Fig("chain", 150) as f:
        X, y = (38, 100, 162), 52
        f.line(14, 22, 190, 22, "h"); f.line(14, 84, 190, 84, "h"); f.line(14, 22, 14, 84, "h"); f.line(190, 22, 190, 84, "h")
        for x, s in zip(X, ("v", "Tv", "T²v")):
            f.dot(x, y, r=4); f.text(x, y - 14, s, size=14)
        f.arrow(X[0], y, X[1], y, cut=(8, 8)); f.arrow(X[1], y, X[2], y, cut=(8, 8))
        f.line(X[2] + 8, y, 222, y); f.line(222, y, 222, 74)
        f.arrow(222, 74, 190, 74, cut=(0, 3))
        f.text(222, y - 10, "T³v", size=14)

if reading("dev.lin.annihilate.module.times-t"):
    # The multiples of an element of order six, in a circle.
    from math import cos, pi, sin
    with Fig("six", 200) as f:
        C = lambda k, r=62: (128 + r * sin(k * pi / 3), 100 - r * cos(k * pi / 3))
        for k, s in enumerate(("0", "x", "2x", "3x", "4x", "5x")):
            f.dot(*C(k), "a" if k == 0 else "d", 4); f.text(C(k, 82)[0], C(k, 82)[1] + 5, s, size=14)
            f.arrow(*C(k), *C(k + 1), cut=(8, 8))

if reading("dev.lin.nearest.form.perpendicular-to-itself"):
    # The form x1 y2 + x2 y1: the curve xy = 1, both axes, and two lines that are mirror images in the first axis.
    with Fig("mirror", 236) as f:
        O, u = (128, 116), 34; Q = lambda x, y: (O[0] + u * x, O[1] - u * y)
        f.line(*Q(-3.1, 0), *Q(3.1, 0)); f.line(*Q(0, -3.1), *Q(0, 3.1))
        for s in (1, -1):
            f.path("M" + "L".join("{:.1f} {:.1f}".format(*Q(s * x / 20, s * 20 / x)) for x in range(7, 61)), "h")
            f.path("M{:.1f} {:.1f}L{:.1f} {:.1f}".format(*Q(-3, -s), *Q(3, s)), "l", ' stroke-dasharray="5 4"')
        f.dot(*Q(0, 0), "a", 4); f.text(*Q(3.0, 1.25), "(3, 1)", size=13); f.text(*Q(3.0, -1.5), "(3, \u22121)", size=13)

if reading("dev.lin.nearest.length.at-most-three"):
    # v = aw + r with r perpendicular to w.
    with Fig("rest", 160) as f:
        O, W, A, V = (30, 128), (232, 128), (150, 128), (150, 34)
        f.arrow(*O, *W, k="h", cut=(0, 0)); f.arrow(*O, *A, cut=(0, 0)); f.arrow(*O, *V, cut=(0, 0)); f.arrow(*A, *V, cut=(0, 0))
        f.path(f"M{A[0] - 11} {A[1]}v-11h11", "h")
        f.text(78, 72, "_v_"); f.text(164, 86, "_r_"); f.text(92, 148, "_aw_"); f.text(228, 148, "_w_")

    # A slanted parallelogram with its diagonals.
    with Fig("diagonals", 170) as f:
        a, b, c, d = (34, 138), (166, 138), (222, 30), (90, 30)
        for p, q in ((a, b), (b, c), (c, d), (d, a)):
            f.line(*p, *q)
        f.line(*a, *c, "h"); f.line(*b, *d, "h")
        f.text(100, 158, "_v_"); f.text(48, 80, "_w_"); f.text(172, 48, "_v_ + _w_", size=14); f.text(118, 124, "_v_ \u2212 _w_", size=14)

    # The unit square, measured by the larger coordinate.
    with Fig("square", 150) as f:
        x, y, u = 74, 124, 100
        for p, q in (((x, y), (x + u, y)), ((x + u, y), (x + u, y - u)), ((x + u, y - u), (x, y - u)), ((x, y - u), (x, y))):
            f.line(*p, *q)
        f.line(x, y, x + u, y - u, "h"); f.line(x + u, y, x, y - u, "h")
        f.text(x + u / 2, y + 18, "1", size=13); f.text(x + u + 11, y - u / 2 + 4, "1", size=13)
        f.text(x + 36, y - 20, "1", size=13); f.text(x + 64, y - 20, "1", size=13)

if reading("dev.lin.nearest.shadow.stick-and-table"):
    # A line U, a vector v, its nearest point p and another point u of the line.
    with Fig("triangle", 170) as f:
        V, P, U, y = (92, 24), (92, 136), (216, 136), 136
        f.line(14, y, 246, y, "h"); f.line(*V, *P); f.line(*V, *U); f.line(*P, *U)
        f.path(f"M{P[0] + 11} {y}v-11h-11", "h")
        for q in (V, P, U):
            f.dot(*q, r=3.6)
        f.text(78, 24, "_v_"); f.text(92, 158, "_p_"); f.text(216, 158, "_u_"); f.text(28, 158, "_U_")

if reading("dev.lin.nearest.steps.parabola-and-lines"):
    # y = x^2 between -1 and 1, its best line y = 1/3, and some of the differences.
    with Fig("parabola", 176) as f:
        Q = lambda x, y: (128 + 92 * x, 140 - 112 * y)
        f.line(*Q(-1.2, 0), *Q(1.2, 0), "h"); f.line(*Q(0, -0.1), *Q(0, 1.1), "h")
        for k in range(-4, 5):
            f.line(*Q(k / 4, k * k / 16), *Q(k / 4, 1 / 3), "h")
        f.path("M" + "L".join("{:.1f} {:.1f}".format(*Q(k / 20, k * k / 400)) for k in range(-20, 21)), "l")
        f.line(*Q(-1, 1 / 3), *Q(1, 1 / 3))
        f.text(*(a + b for a, b in zip(Q(-1, 0), (0, 18))), "\u22121", size=13); f.text(*(a + b for a, b in zip(Q(1, 0), (0, 18))), "1", size=13)
        f.text(Q(1, 1 / 3)[0] + 14, Q(0, 1 / 3)[1] + 5, "\u2153", size=15)

    # A slanted box and the straight one with the same base and the same height.
    with Fig("box", 168) as f:
        O, A, h, s = (30, 132), (150, 132), 88, 62
        f.raw(f'<path class="wash" d="M{O[0]} {O[1]}H{A[0]}V{O[1] - h}H{O[0]}z"/>')
        f.line(*O, O[0], O[1] - h); f.line(O[0], O[1] - h, A[0], O[1] - h, "h"); f.line(*A, A[0], O[1] - h, "h")
        f.line(*O, *A); f.line(*O, O[0] + s, O[1] - h); f.line(O[0] + s, O[1] - h, A[0] + s, O[1] - h, "h"); f.line(*A, A[0] + s, O[1] - h, "h")
        f.text(90, 154, "_a_\u2081"); f.text(82, 92, "_a_\u2082"); f.text(15, 92, "_b_\u2082")

if reading("dev.lin.nearest.best.three-points"):
    # The points (0, 0), (1, 1), (2, 1), the line y = 1/6 + x/2 and the three errors.
    with Fig("line", 176) as f:
        Q = lambda x, y: (52 + 76 * x, 138 - 76 * y); L = lambda x: 1 / 6 + x / 2
        f.line(*Q(-0.4, 0), *Q(2.5, 0), "h"); f.line(*Q(0, -0.3), *Q(0, 1.6), "h")
        f.line(*Q(-0.4, L(-0.4)), *Q(2.4, L(2.4)))
        for x, y in ((0, 0), (1, 1), (2, 1)):
            f.path("M{:.1f} {:.1f}L{:.1f} {:.1f}".format(*Q(x, y), *Q(x, L(x))), "l", ' stroke-dasharray="3 3"')
            f.dot(*Q(x, y), "a", 4)
        f.text(Q(1, 1)[0], Q(1, 1)[1] - 12, "(1, 1)", size=13); f.text(Q(2, 1)[0] + 10, Q(2, 1)[1] + 20, "(2, 1)", size=13); f.text(Q(0, 0)[0] + 24, 156, "(0, 0)", size=13)

    # The image of A as a plane, b above it and Ax below b.
    with Fig("errors", 172) as f:
        f.path("M14 144L84 84H246L176 144z", "wash"); f.path("M14 144L84 84H246L176 144z", "h")
        O, P, B = (70, 126), (156, 108), (156, 22)
        f.arrow(*O, *P, cut=(0, 0)); f.arrow(*O, *B, k="h", cut=(0, 0)); f.arrow(*P, *B, cut=(0, 0))
        f.path("M{} {}l-10 2v-10".format(P[0], P[1]), "h")
        f.text(60, 124, "0", size=14); f.text(170, 116, "_Ax_"); f.text(144, 24, "_b_"); f.text(192, 66, "_b_ \u2212 _Ax_", size=15)

if reading("dev.lin.spectral.adjoint.tests-for-an-equation"):
    # The image of T as a plane through 0, the line of the tests perpendicular to it, and one b in the plane.
    with Fig("tests", 206) as f:
        f.path("M14 158L84 88H246L176 158z", "wash"); f.path("M14 158L84 88H246L176 158z", "h")
        O, B = (130, 123), (190, 104)
        f.line(130, 14, *O); f.path("M130 123V158", "h", ' stroke-dasharray="3 4"'); f.line(130, 158, 130, 196)
        f.arrow(*O, *B, cut=(0, 0)); f.arrow(*O, 206, 46, k="h", cut=(0, 0)); f.dot(*O, r=3.4)
        f.path("M130 111L141 107.6V119.6", "h"); f.text(216, 44, "_b_\u2032")
        f.text(118, 136, "0", size=14); f.text(200, 112, "_b_"); f.text(98, 32, "tests", size=14); f.text(58, 148, "all _Tv_", size=14)

if reading("dev.lin.spectral.symmetric.tilted-ellipse"):
    # The curve 5x^2 + 8xy + 5y^2 = 9: half axes 1 along (1, 1) and 3 along (1, -1).
    with Fig("ellipse", 196) as f:
        O, u, r = (128, 98), 30, math.sqrt(0.5); Q = lambda x, y: (O[0] + u * x, O[1] - u * y)
        f.line(*Q(-3.6, 0), *Q(3.6, 0), "h"); f.line(*Q(0, -3), *Q(0, 3), "h")
        P = [(r * (math.cos(t) + 3 * math.sin(t)), r * (math.cos(t) - 3 * math.sin(t))) for t in (k * math.pi / 40 for k in range(80))]
        assert all(abs(5 * x * x + 8 * x * y + 5 * y * y - 9) < 1e-9 for x, y in P)
        f.path("M" + "L".join("{:.1f} {:.1f}".format(*Q(x, y)) for x, y in P) + "Z", "l")
        f.arrow(*O, *Q(r, r), cut=(0, 0)); f.arrow(*O, *Q(3 * r, -3 * r), cut=(0, 0))
        f.text(Q(r, r)[0] + 12, Q(r, r)[1] - 4, "1", size=14); f.text(Q(0.85, -1.6)[0], Q(0.85, -1.6)[1], "3", size=14)

if reading("dev.lin.spectral.normal.row-and-column"):
    # A triangular matrix of size four, with its first column and its first row marked.
    with Fig("corner", 172) as f:
        s, x0, y0 = 34, 60, 18
        def square(x, y, w, h): return f"M{x} {y}H{x + w}V{y + h}H{x}Z"
        f.path(square(x0 + 2, y0 + 2, s - 4, 4 * s - 4), "wash")
        for i in range(4):
            for j in range(4):
                if i == 0 < j: f.path(square(x0 + s * j + 4, y0 + 4, s - 8, s - 8), "h")
                f.text(x0 + s * (j + 0.5), y0 + s * (i + 0.5) + 5, "0" if i > j else "a" if i == j else "b", size=14)
        for x, d in ((x0 - 8, 5), (x0 + 4 * s + 8, -5)): f.path(f"M{x + d} {y0}H{x}V{y0 + 4 * s}H{x + d}", "l")

if reading("dev.lin.spectral.orthogonal.two-turns"):
    # A ball with the axes z and x, and the axis (1, -1, 1) of the two quarter turns together. x points towards the reader.
    with Fig("ball", 200) as f:
        cx, cy, R = 128, 100, 66
        def P(x, y, z): return cx + R * (y - 0.45 * x), cy - R * (z - 0.38 * x)
        r = math.sqrt(1 / 3)
        f.path(f"M{cx - R} {cy}A{R} {R} 0 1 0 {cx + R} {cy}A{R} {R} 0 1 0 {cx - R} {cy}Z", "l")
        f.path(f"M{cx - R} {cy}A{R} {R * 0.38:.1f} 0 0 0 {cx + R} {cy}", "h")
        for v, k in (((0, 0, 1), "h"), ((1.55, 0, 0), "h"), ((0, 1, 0), "h"), ((r, -r, r), "l")):
            s = 1.32
            f.line(*P(*(-s * c for c in v)), *P(*(s * c for c in v)), k)
        f.dot(*P(r, -r, r), r=3.2); f.dot(*P(-r, r, -r), r=3.2); f.dot(cx, cy, r=2.4)
        f.text(P(0, 0, 1.32)[0] + 12, P(0, 0, 1.32)[1] + 10, "_z_"); f.text(P(2.05, 0, 0)[0] - 10, P(2.05, 0, 0)[1] + 6, "_x_"); f.text(P(0, 1.32, 0)[0] + 10, cy + 4, "_y_")

if reading("dev.lin.spectral.root.the-preferred-root"):
    # The unit circle and its images under R = ((2, 1), (1, 2)) and R^2 = ((5, 4), (4, 5)).
    with Fig("ellipses", 200) as f:
        O, u = (128, 100), 11.5; C = [(math.cos(k * math.pi / 60), math.sin(k * math.pi / 60)) for k in range(120)]
        for (a, b), k in (((1, 0), "l"), ((2, 1), "h"), ((5, 4), "h")):
            f.path("M" + "L".join("{:.1f} {:.1f}".format(O[0] + u * (a * x + b * y), O[1] - u * (b * x + a * y)) for x, y in C) + "Z", k)
        f.dot(*O, r=1.6)
        for d, t in ((3, "_R_"), (9, "_T_")): f.text(O[0] + u * d * 0.71 + 9, O[1] - u * d * 0.71 + 2, t, size=14)

if reading("dev.lin.spectral.infinite.one-entry-for-each-number"):
    # Two almost nearest points y, z of a line M, their middle, and x above it.
    with Fig("almost-nearest", 150) as f:
        x, y, z, m = (128, 24), (84, 118), (148, 118), (116, 118)
        f.line(16, 118, 240, 118); f.line(*x, *y, "h"); f.line(*x, *z, "h"); f.line(*x, *m, "h")
        for p in (x, y, z): f.dot(*p, r=3)
        f.dot(*m, r=2.2)
        f.text(140, 24, "_x_"); f.text(84, 138, "_y_"); f.text(148, 138, "_z_"); f.text(228, 110, "_M_")

if reading("dev.lin.tensors.rank.tables-for-adding"):
    # The corner of the table for adding, as a sum of two tables that are products.
    with Fig("adding", 92) as f:
        for x0, sign, entry in ((8, "=", lambda i, j: i + j), (100, "+", lambda i, j: i), (192, "", lambda i, j: j)):
            for i in range(1, 4):
                for j in range(1, 4):
                    f.text(x0 + 20 * j - 10, 20 * i + 6, str(entry(i, j)))
            f.path(f"M{x0 + 3} 8Q{x0 - 6} 41 {x0 + 3} 74", "h")
            f.path(f"M{x0 + 57} 8Q{x0 + 66} 41 {x0 + 57} 74", "h")
            if sign:
                f.text(x0 + 77, 46, sign)

if reading("dev.lin.tensors.maps.in-and-out"):
    def measure_and_multiply(f, y, x0, x1):
        """A measuring triangle f and a producing triangle w on one line, joined by a thin line for the number."""
        f.path(f"M{x0} {y - 24}L{x0 + 36} {y}L{x0} {y + 24}Z", "l")
        f.path(f"M{x1} {y - 24}L{x1 - 36} {y}L{x1} {y + 24}Z", "l")
        f.line(x0 + 36, y, x1 - 36, y, "h")
        f.text(x0 + 12, y + 5, "_f_"); f.text(x1 - 12, y + 5, "_w_")

    with Fig("in-and-out", 90) as f:
        measure_and_multiply(f, 45, 66, 190)
        f.arrow(20, 45, 64, 45); f.arrow(192, 45, 236, 45)
        f.text(28, 34, "_v_"); f.text(128, 34, "_f_(_v_)"); f.text(222, 34, "_f_(_v_) _w_")

    with Fig("led-back", 128) as f:
        measure_and_multiply(f, 86, 66, 190)
        f.path("M192 86H214Q232 86 232 68V38Q232 20 214 20H42Q24 20 24 38V68Q24 86 42 86H56", "l")
        f.arrow(44, 86, 64, 86)
        f.text(128, 75, "_f_(_w_)")

if reading("dev.lin.tensors.rings.cube-and-tetrahedron"):
    # A regular tetrahedron in a slanted view: three corners below, one above; the hidden edge is light.
    with Fig("tetrahedron", 190) as f:
        a, b, c, d = (44, 146), (150, 172), (212, 118), (134, 22)
        f.line(*a, *c, "h")
        for p, q in ((a, b), (b, c), (a, d), (b, d), (c, d)):
            f.line(*p, *q)
        # From the midpoint of the edge b d one line in each face, perpendicular to the edge.
        f.line(142, 97, *a, "h")
        f.line(142, 97, *c, "h")
        f.path("M121 107.5Q142 124 164 103.6", "l")
        f.text(158, 128, "_α_")

    with Fig("crossing", 78) as f:
        f.text(74, 34, "_m_ _r_ ⊗ _n_")
        f.text(128, 34, "=")
        f.text(182, 34, "_m_ ⊗ _r_ _n_")
        f.path("M64 44Q122 76 190 46", "h")

if reading("dev.lin.canonical.primary.four-derivatives"):
    # Left: two kept lines and one vector with a part on each. Right: the shear, both lines are one.
    with Fig("shear", 158) as f:
        O, s = (62, 100), 13
        a, b = (1.0, 0.25), (0.45, 1.0)
        at = lambda c, d: (O[0] + s * (c * a[0] + d * b[0]), O[1] - s * (c * a[1] + d * b[1]))
        f.line(*at(-3.6, 0), *at(4, 0)); f.line(*at(0, -3.2), *at(0, 5.6))
        x, y, v = at(3, 0), at(0, 4), at(3, 4)
        f.line(*x, *v, "h"); f.line(*y, *v, "h")
        for q in (x, y): f.dot(*q, "b")
        f.dot(*v); f.dot(*O, "a", 3)
        f.text(v[0] + 11, v[1] + 4, "_v_"); f.text(x[0] + 6, x[1] + 18, "_x_"); f.text(y[0] - 12, y[1] + 2, "_y_")
        P = (190, 100)
        f.line(132, 100, 248, 100)
        f.dot(*P, "a", 3)
        w = (P[0] + 6, P[1] - 48)
        f.dot(*w); f.arrow(*w, w[0] + 48, w[1]); f.dot(w[0] + 48, w[1], "b")
        f.text(w[0] - 11, w[1] + 4, "_v_"); f.text(w[0] + 48, w[1] - 10, "_Tv_")

if reading("dev.lin.canonical.chains.impossible-ranks"):
    ROWS = (("_x_²", "2_x_", "2"), ("_xy_", "_y_"), ("_y_²",))
    with Fig("rows", 142) as f:
        for i, names in enumerate(ROWS):
            for j, name in enumerate(names):
                x, y = 48 + 72 * j, 30 + 46 * i
                f.dot(x, y, "b" if j == 0 else "a")
                f.text(x, y + 20, name)
                f.arrow(x, y, x + 60, y)
    with Fig("end", 74) as f:
        for j, name in enumerate(("_v_", "_Nv_", "_N_²_v_")):
            x = 46 + 64 * j
            f.dot(x, 26, "b" if j == 2 else "a")
            f.text(x, 50, name)
            if j < 2: f.arrow(x, 26, x + 64, 26)
        f.text(214, 31, "_φ_ = 1")

if reading("dev.lin.canonical.jordan.one-tiny-entry"):
    # Section of the surfaces x² + yz = c: with y = s + t and z = s - t it is x² + s² - t² = c, drawn for s = 0.
    with Fig("cone", 172) as f:
        O, u = (128, 86), 26
        at = lambda x, t: (O[0] + u * x, O[1] - u * t)
        for sx, st in ((1, 1), (1, -1)):
            f.line(*at(-2.7 * sx, -2.7 * st), *at(2.7 * sx, 2.7 * st), "l")
        span = [-2.4 + 0.2 * k for k in range(25)]
        curve = lambda pts: f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), "h")
        for sign in (1, -1):
            curve([at(sign * math.sqrt(1 + t * t), t) for t in span])
            curve([at(x, sign * math.sqrt(1 + x * x)) for x in span])
        f.dot(*O, "b", 5)
        f.text(224, 91, "_c_ > 0"); f.text(128, 22, "_c_ &lt; 0"); f.text(216, 26, "_c_ = 0")

if reading("dev.lin.canonical.cyclic.six-of-168"):
    with Fig("path", 78) as f:
        for j, name in enumerate(("_v_", "_Tv_", "_T_²_v_", "_T_³_v_")):
            x = 30 + 62 * j
            f.dot(x, 30, ("a", "a", "b", "c")[j])
            f.text(x, 54, name)
            if j < 3: f.arrow(x, 30, x + 62, 30)
        f.text(154, 16, "_φ_ = 1")

if reading("dev.lin.canonical.fields.a-real-one"):
    # The lattices with the squared lengths x² + 5y² and 2x² + 2xy + 3y².
    with Fig("lattices", 132) as f:
        u = 21
        for cx, a, b in ((62, (1, 0), (0, math.sqrt(5))), (194, (math.sqrt(2), 0), (1 / math.sqrt(2), math.sqrt(2.5)))):
            f.raw(f'<circle class="h" fill="none" cx="{cx}" cy="66" r="{u}"/>')
            for x in range(-5, 6):
                for y in range(-2, 3):
                    X, Y = u * (x * a[0] + y * b[0]), u * (x * a[1] + y * b[1])
                    if abs(X) < 56 and abs(Y) < 58:
                        f.dot(cx + X, 66 - Y, "b" if x == y == 0 else "a", 4)

if reading("dev.lin.canonical.squares.a-few-zeros"):
    with Fig("steps", 84) as f:
        xs = [32 + 48 * j for j in range(5)]
        for j in range(3):
            a, b = xs[j], xs[j + 2]
            s = -1 if j % 2 == 0 else 1
            f.path(f"M{a + 5} {42 + 7 * s}Q{(a + b) / 2} {42 + 36 * s} {b - 5} {42 + 7 * s}", "l")
        for j, x in enumerate(xs): f.dot(x, 42, "a" if j % 2 == 0 else "b")

if reading("dev.lin.svd.axes.cross-on-rubber"):
    # The matrix (3 0; 4 5) / 5: its cross (1, 1), (1, -1) goes to (3, 9), (3, -1).
    with Fig("cross", 150) as f:
        A, r = ((0.6, 0.0), (0.8, 1.0)), 38
        for cx, m in ((58, ((1, 0), (0, 1))), (190, A)):
            at = lambda x, y: (cx + r * (m[0][0] * x + m[0][1] * y), 74 - r * (m[1][0] * x + m[1][1] * y))
            pts = [at(math.cos(math.pi * k / 40), math.sin(math.pi * k / 40)) for k in range(81)]
            f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), "h")
            h = math.sqrt(0.5)
            f.line(*at(h, h), *at(-h, -h)); f.line(*at(h, -h), *at(-h, h))
            f.dot(*at(h, h)); f.dot(*at(h, -h), "b")
        f.arrow(106, 74, 146, 74)

if reading("dev.lin.svd.polar.hidden-turn"):
    with Fig("steps", 96) as f:
        def frame(cx, a, b, turn):
            c, s = math.cos(turn), math.sin(turn)
            at = lambda x, y: (cx + c * x + s * y, 48 - (c * y - s * x))
            q = [at(a, b), at(-a, b), at(-a, -b), at(a, -b)]
            f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in q) + "Z", "h")
            f.line(*at(0, 0), *at(a, 0)); f.line(*at(0, 0), *at(0, b))
            f.dot(*at(a, 0)); f.dot(*at(0, b), "b")
        frame(36, 20, 20, 0); frame(124, 34, 12, 0); frame(218, 34, 12, 0.6)
        f.arrow(60, 48, 88, 48); f.arrow(160, 48, 186, 48)
        f.text(74, 36, "_P_"); f.text(173, 36, "_U_")

if reading("dev.lin.svd.compress.fifty-terms"):
    with Fig("bars", 122) as f:
        for i, v in enumerate((82, 55, 40, 19, 11, 7, 4)):
            x = 30 + 30 * i
            f.raw(f'<rect class="{"a" if i < 3 else "b"}" x="{x}" y="{96 - v}" width="16" height="{v}"/>')
            if i in (0, 3): f.text(x + 8, 115, "_σ_₁" if i == 0 else "_σ_₄")
        f.line(20, 96, 236, 96, "h")

if reading("dev.lin.forms.diagonal.table-of-squares"):
    # The rectangle 47 by 53 in the square of side 50. The strip of width 3 is drawn too wide.
    with Fig("rectangle", 150) as f:
        s, k, y0 = 84, 18, 34
        f.box(16, y0 + k, s, s - k, "wash", r=0); f.box(16 + s, y0 + k, k, s - k, "a", r=0)
        f.arrow(124, 76, 152, 76)
        x = 156
        f.box(x, y0 + k, s, s - k, "wash", r=0); f.box(x, y0, s - k, k, "a", r=0)
        f.raw(f'<rect class="b" x="{x + s - k}" y="{y0}" width="{k}" height="{k}"/>')
        f.text(66, 138, "53"); f.text(198, 138, "50"); f.text(231, 26, "3")

if reading("dev.lin.forms.inertia.no-more-plus"):
    # The double cone u² = v² + w² around the u-axis, seen from a little above, with the axis inside and the plane u = 0.
    with Fig("cone", 176) as f:
        cx, cy, h, r, e = 128, 88, 62, 46, 11
        f.path(f"M{cx - 104} {cy + 20}L{cx + 72} {cy + 20}L{cx + 104} {cy - 20}L{cx - 72} {cy - 20}Z", "wash")
        for s in (-1, 1):
            y = cy + s * h
            f.raw(f'<ellipse class="h" fill="none" cx="{cx}" cy="{y}" rx="{r}" ry="{e}"/>')
            f.line(cx, cy, cx - r, y); f.line(cx, cy, cx + r, y)
        f.line(cx, 10, cx, 166, "l")
        f.dot(cx, cy, "b", 4)
        f.text(cx + 12, 16, "_u_"); f.text(cx + 96, cy + 32, "_u_ = 0")

if reading("dev.lin.forms.finite.circle-on-a-clock"):
    with Fig("circle", 170) as f:
        u, cx, cy = 23, 128, 84
        for x in range(-3, 4):
            for y in range(-3, 4):
                on = (x * x + y * y - 1) % 7 == 0
                f.dot(cx + u * x, cy - u * y, "b" if on else "a", 6 if on else 2.4)

if reading("dev.ana.ode.exponential.ball-on-the-ice"):
    # The fields of the laws u' = u, u' = Ju and (x, v)' = (v, 0).
    with Fig("laws", 96) as f:
        k, u = 0.42, 13
        for cx, (a, b, c, d) in ((44, (1, 0, 0, 1)), (128, (0, -1, 1, 0)), (212, (0, 1, 0, 0))):
            for x in (-2, -1, 0, 1, 2):
                for y in (-2, -1, 0, 1, 2):
                    X, Y = cx + u * x, 48 - u * y
                    dx, dy = u * k * (a * x + b * y), -u * k * (c * x + d * y)
                    if dx or dy: f.arrow(X, Y, X + dx, Y + dy, cut=(0, 0))
                    else: f.dot(X, Y, "a", 2)

if reading("dev.ana.ode.constant-coefficients.the-lost-solution"):
    def door(c, t):
        if c == 1: return (1 + t) * math.exp(-t)
        if c < 1:
            w = math.sqrt(1 - c * c)
            return math.exp(-c * t) * (math.cos(w * t) + c / w * math.sin(w * t))
        w = math.sqrt(c * c - 1); a, b = -c + w, -c - w
        return (a * math.exp(b * t) - b * math.exp(a * t)) / (a - b)
    with Fig("doors", 132) as f:
        at = lambda t, y: (22 + 15 * t, 74 - 56 * y)
        f.line(14, 74, 250, 74, "h")
        for c, cls in ((0.2, "h"), (3, "h"), (1, "l")):
            f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in (at(0.1 * i, door(c, 0.1 * i)) for i in range(149))), cls)
        f.text(94, 112, "_c_ = ⅕"); f.text(150, 32, "_c_ = 3")

if reading("dev.ana.ode.stability.worse-before-better"):
    # The solution from (0, 1), the unit circle, and the ellipse x² + 10xy + 51y² = 51.
    with Fig("ellipse", 84) as f:
        u, cx, cy = 11.9, 128, 42
        at = lambda x, y: (cx + u * x, cy - u * y)
        curve = lambda pts, cls: f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), cls)
        ang = [math.pi * i / 60 for i in range(121)]
        f.line(6, cy, 250, cy, "h")
        curve([at(math.cos(a), math.sin(a)) for a in ang], "h")
        R = math.sqrt(51)
        ell = [(R * math.cos(a) - 5 * R / math.sqrt(26) * math.sin(a), R / math.sqrt(26) * math.sin(a)) for a in ang]
        assert all(abs(x * x + 10 * x * y + 51 * y * y - 51) < 1e-9 for x, y in ell)
        curve([at(x, y) for x, y in ell], "h")
        curve([at(10 * t * math.exp(-t), math.exp(-t)) for t in (0.05 * i for i in range(161))], "l")
        f.dot(*at(0, 1), "a", 4); f.dot(*at(0, 0), "b", 4)

if reading("dev.ana.ode.logarithm.wheels-that-turn-back"):
    # Twelve spokes, turned by 24 degrees from the first picture to the second.
    with Fig("spokes", 128) as f:
        r, d = 44, math.pi / 180
        for cx, turn in ((62, 0), (194, 24)):
            cy = 62
            f.raw(f'<circle class="h" fill="none" cx="{cx}" cy="{cy}" r="{r}"/>')
            for i in range(12):
                a = (90 - 30 * i - turn) * d
                f.line(cx, cy, cx + r * math.cos(a), cy - r * math.sin(a), "l" if i == 0 else "h")
            if turn:
                a = (90 - turn) * d
                f.dot(cx + r * math.cos(a), cy - r * math.sin(a), "a", 4)
                a = (90 + 30 - turn) * d
                f.dot(cx + r * math.cos(a), cy - r * math.sin(a), "b", 4)
            else:
                f.dot(cx, cy - r, "a", 4)
        f.arrow(112, 62, 144, 62)

if reading("dev.lin.perturb.extremal.one-cut-two-numbers"):
    # The ellipse with the half-axes 3 and 2, the circle with the radius 2, and a line through the centre.
    with Fig("share", 168) as f:
        cx, cy, u, a = 128, 84, 36, math.radians(35)
        f.raw(f'<ellipse class="wash" cx="{cx}" cy="{cy}" rx="{3 * u}" ry="{2 * u}"/>')
        f.raw(f'<ellipse class="l" fill="none" cx="{cx}" cy="{cy}" rx="{3 * u}" ry="{2 * u}"/>')
        f.raw(f'<circle class="h" fill="none" cx="{cx}" cy="{cy}" r="{2 * u}"/>')
        r = 1 / math.sqrt(math.cos(a) ** 2 / 9 + math.sin(a) ** 2 / 4)
        assert 2 < r < 3
        x, y = math.cos(a) * u, math.sin(a) * u
        f.line(cx - 3.2 * x, cy + 3.2 * y, cx + 3.2 * x, cy - 3.2 * y)
        f.dot(cx, cy, "c", 3)
        for s in (1, -1): f.dot(cx + s * r * x, cy - s * r * y, "a", 4.4)

    # The number line with one eigenvalue; bounds from both sides.
    with Fig("bounds", 112) as f:
        y, x0 = 56, 128
        f.line(14, y, 242, y, "h")
        for x in (40, 74, 106): f.arrow(x, y - 24, x, y, k="a", cut=(0, 5)); f.dot(x, y, "a", 3.6)
        for x in (150, 190, 224): f.arrow(x, y + 24, x, y, k="b", cut=(0, 5)); f.dot(x, y, "b", 3.6)
        f.dot(x0, y, "c", 5.5); f.text(x0, y - 16, "_λ_ₖ")
        f.text(70, 22, "least on _U_", size=12); f.text(188, 98, "largest on _W_", size=12)

if reading("dev.lin.perturb.sum.no-further-than-the-push"):
    # The arrows of two symmetric matrices of size two and of their sum.
    with Fig("arrows", 132) as f:
        u, a = 78, math.radians(50)
        P, Q = (34, 104), (34 + 1.25 * u, 104)
        R = (Q[0] + u * math.cos(a), Q[1] - u * math.sin(a))
        f.arrow(*P, *Q, cut=(0, 0)); f.arrow(*Q, *R, cut=(0, 0)); f.arrow(*P, *R, k="h", cut=(0, 0))
        f.text(82, 122, "_A_"); f.text(172, 82, "_B_", "start"); f.text(92, 62, "_A_ + _B_", "end")

if reading("dev.lin.perturb.diagonal.six-corners"):
    # Three lists with the sum 9 as bars, and what one entry gives to another.
    with Fig("bars", 124) as f:
        h, y0 = 14, 104
        for k, (x0, l) in enumerate(((22, (6, 2, 1)), (102, (5, 3, 1)), (182, (3, 3, 3)))):
            assert sum(l) == 9
            for i, v in enumerate(l):
                f.raw(f'<rect class="a" x="{x0 + 18 * i}" y="{y0 - h * v}" width="13" height="{h * v}"/>')
            f.text(x0 + 24.5, y0 + 16, ", ".join(map(str, l)), size=12)
            if k: f.arrow(x0 - 22, 66, x0 - 6, 66, cut=(0, 0))
        f.line(14, y0, 242, y0, "h")

if reading("dev.lin.perturb.discs.where-to-look"):
    # The two discs of the rows (0, 1) and (4, 0), the eigenvalues 2 and -2, and the common disc after stretching.
    with Fig("empty", 196) as f:
        cx, cy, u = 128, 98, 22
        f.raw(f'<circle class="wash" cx="{cx}" cy="{cy}" r="{4 * u}"/><circle class="h" fill="none" cx="{cx}" cy="{cy}" r="{4 * u}"/>')
        f.raw(f'<circle class="a" fill-opacity="0.35" cx="{cx}" cy="{cy}" r="{u}"/>')
        f.raw(f'<circle class="l" fill="none" stroke-dasharray="3 5" cx="{cx}" cy="{cy}" r="{2 * u}"/>')
        f.line(20, cy, 236, cy, "h")
        for s in (1, -1): f.dot(cx + 2 * u * s, cy, "b", 4.4)
        f.text(cx + 2 * u + 12, cy + 18, "2"); f.text(cx - 2 * u - 14, cy + 18, "−2")

if reading("dev.lin.several.shared.four-numbers-of-yours"):
    # The space, cut by P into two planes and by Q into four lines.
    with Fig("descend", 172) as f:
        f.box(34, 12, 188, 34, "wash", r=10); f.text(128, 34, "dimension 4", size=12)
        for x, s in ((34, "_P_ = 1"), (134, "_P_ = −1")):
            f.arrow(128, 46, x + 44, 70, cut=(3, 3), k="h"); f.box(x, 70, 88, 30, "wash", r=10); f.text(x + 44, 90, s, size=12)
            for i, t in enumerate(("_Q_ = 1", "−1")):
                u = x + 22 + 44 * i
                f.arrow(x + 44, 100, u, 126, cut=(3, 3), k="h"); f.line(u - 15, 130, u + 15, 130); f.text(u, 150, t, size=12)

if reading("dev.lin.several.size.five-of-size-four"):
    def cells(f, x0, y0, n, c, on, cls="a"):
        for i in range(n):
            for j in range(n):
                k = cls if on(i, j) else "wash"
                f.raw(f'<rect class="{k}" x="{n1(x0 + j * c)}" y="{n1(y0 + i * c)}" width="{n1(c - 3)}" height="{n1(c - 3)}" rx="3"/>')
    with Fig("corner", 130) as f:
        cells(f, 18, 14, 4, 24, lambda i, j: i < 2 <= j); cells(f, 138, 14, 5, 19.2, lambda i, j: i < 2 <= j)
        f.text(66, 126, "2 · 2 + 1 = 5", size=12); f.text(186, 126, "2 · 3 + 1 = 7", size=12)
    with Fig("delete", 130) as f:
        cells(f, 18, 14, 4, 24, lambda i, j: i == 0); cells(f, 140, 14, 4, 24, lambda i, j: j == 3, "b")
        f.text(66, 126, "in _R_", size=12); f.text(188, 126, "in _C_", size=12)

if reading("dev.lin.inequalities.none.zero-below-minus-two"):
    # A cone with three generators, a vector outside and a line through 0 between them.
    with Fig("cone", 168) as f:
        o, u = (92, 128), 30
        at = lambda x, y: (o[0] + u * x, o[1] - u * y)
        gens, b, w = ((4.2, 1.0), (3.2, 2.0), (1.8, 3.4)), (-0.9, 2.9), (0.5, 3.7)
        side = lambda v: w[1] * v[0] - w[0] * v[1]
        assert all(side(g) > 0 for g in gens) and side(b) < 0
        P = [at(0, 0), at(4.7, 4.7 / 4.2), at(4.2, 3.6), at(1.95, 1.95 * 3.4 / 1.8)]
        f.raw('<path class="wash" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in P) + 'Z"/>')
        for g in gens: f.arrow(*o, *at(*g), cut=(0, 0))
        f.line(*at(-0.18 * w[0], -0.18 * w[1]), *at(*w), "h")
        f.arrow(*o, *at(*b), cut=(0, 0), k="l"); f.dot(*at(*b), "b", 4)
        x, y = at(*b); f.text(x - 12, y + 2, "_b_")

if reading("dev.lin.inequalities.best.two-offers"):
    # Values of plans from below, bounds of prices from above, and 14 where they meet.
    with Fig("gap", 112) as f:
        X = lambda v: 128 + (v - 14) * 9
        y = 56
        f.line(14, y, 242, y, "h")
        for a, b in ((2, 1), (1, 1.5), (4, 0)):
            assert a + b <= 4 and a + 3 * b <= 6; f.arrow(X(3 * a + 5 * b), y - 24, X(3 * a + 5 * b), y, k="a", cut=(0, 5)); f.dot(X(3 * a + 5 * b), y, "a", 3.6)
        for p, q in ((1, 2), (3, 1), (5, 0)):
            assert p + q >= 3 and p + 3 * q >= 5; f.arrow(X(4 * p + 6 * q), y + 24, X(4 * p + 6 * q), y, k="b", cut=(0, 5)); f.dot(X(4 * p + 6 * q), y, "b", 3.6)
        f.dot(X(14), y, "c", 5.5); f.text(X(14), y - 14, "14")
        f.text(62, 22, "plans", size=12); f.text(196, 98, "prices", size=12)

if reading("dev.lin.inequalities.game.left-or-right"):
    # The two lists (2, 0) and (0, 1), the segment between them, and the corner that comes along the diagonal.
    with Fig("wall", 172) as f:
        o, u = (62, 142), 84
        at = lambda x, y: (o[0] + u * x, o[1] - u * y)
        v = 2 / 3
        assert abs(v / 3 + 2 * v / 3 - 2 / 3) < 1e-12
        x, y = at(v, v)
        f.box(o[0] - 34, y, x - o[0] + 34, o[1] + 24 - y, "wash", r=0)
        f.line(*at(-0.42, 0), *at(2.2, 0), "h"); f.line(*at(0, -0.3), *at(0, 1.4), "h")
        f.line(*at(-0.4, 1.2), *at(2.2, -0.1), "h")
        f.line(*at(2, 0), *at(0, 1)); f.line(*at(-0.35, -0.35), *at(v, v), "l")
        f.dot(*at(2, 0), "a", 4.4); f.dot(*at(0, 1), "a", 4.4); f.dot(x, y, "b", 5)
        f.text(at(2, 0)[0], o[1] + 20, "left"); f.text(at(0, 1)[0] + 10, at(0, 1)[1] - 12, "right", "start")
