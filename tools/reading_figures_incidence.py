"""Draw the figures of the readings on points and lines. Positions are computed from the mathematics.

    python3 tools/reading_figures_incidence.py [name of a reading, or a part of it]
"""
import itertools as it
import math

from reading_figures_linear import Fig, n1, reading

DASH, THIN = ' stroke-dasharray="4 4"', ' stroke-width="1"'


def frame(ox, oy, s, t=None):
    return lambda p: (ox + s * p[0], oy - (t or s) * p[1])


def seg(f, at, p, q, k="l", more=""):
    (x, y), (u, v) = at(p), at(q)
    f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", k, more)


def poly(f, at, ps, k="l", more=""):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, ps)) + "Z", k, more)


def arc(f, at, s, c, r, a, b, k="l", more=""):
    """The arc around c from the angle a to b, in degrees, to the left."""
    P = [at((c[0] + r * math.cos(math.radians(w)), c[1] + r * math.sin(math.radians(w)))) for w in (a, b)]
    f.path(f"M{n1(P[0][0])} {n1(P[0][1])}A{n1(r * s)} {n1(r * s)} 0 {int((b - a) % 360 > 180)} 0 {n1(P[1][0])} {n1(P[1][1])}", k, more)


if reading("dev.geo.incidence.two.cut-out-piece"):
    with Fig("nine", 190) as f:
        at = frame(80, 174, 52)
        # x + y = 1 modulo 3: (1, 0), (0, 1), (2, 2)
        bent = [(1, 0), (0, 1), (2, 2)]
        assert all(sum(p) % 3 == 1 for p in bent)
        a, b, c = map(at, bent)
        f.path(f"M{n1(a[0])} {n1(a[1])}L{n1(b[0])} {n1(b[1])}C{n1(b[0] - 78)} {n1(b[1] - 78)} {n1(b[0] - 6)} {n1(b[1] - 150)} {n1(c[0])} {n1(c[1])}")
        for p in it.product(range(3), repeat=2):
            f.dot(*at(p), "a" if p in bent else "c")
    with Fig("step", 170) as f:
        at = frame(40, 138, 38)
        P, Q, X, Y = (1, 2.9), (1, 0), (2.3, 0), (4.6, 0)
        d = (Y[0] - P[0], Y[1] - P[1]); n = d[0] ** 2 + d[1] ** 2
        t = ((X[0] - P[0]) * d[0] + (X[1] - P[1]) * d[1]) / n
        F = (P[0] + t * d[0], P[1] + t * d[1])
        assert math.dist(X, F) < math.dist(P, Q)
        seg(f, at, (-.6, 0), (5.4, 0)); seg(f, at, (P[0] - .25 * d[0], P[1] - .25 * d[1] + 0), (P[0] + 1.15 * d[0], P[1] + 1.15 * d[1]))
        seg(f, at, P, Q, "h"); seg(f, at, X, F, "l", DASH)
        for p, name, dx, dy in ((P, "P", 12, -4), (X, "X", 0, 20), (Y, "Y", -4, 20)):
            f.dot(*at(p)); f.text(at(p)[0] + dx, at(p)[1] + dy, f"_{name}_")
        f.dot(*at(Q), "c", 3.4); f.text(at(Q)[0] - 2, at(Q)[1] + 20, "_Q_"); f.text(at((5.2, 0))[0], at((5.2, 0))[1] - 8, "_ℓ_")
    with Fig("pencil", 150) as f:
        at = frame(26, 124, 29)
        for i in range(8):
            seg(f, at, (3.5, 3.6), (i, 0), "l", THIN)
            f.dot(*at((i, 0)))
        seg(f, at, (-.5, 0), (7.5, 0)); f.dot(*at((3.5, 3.6)), "b")

if reading("dev.geo.incidence.meet.thousand-and-nine"):
    with Fig("graph", 176) as f:
        at = frame(70, 146, 58)
        P = list(it.product(range(3), repeat=2))
        full = [[p for p in P if a * p[0] + b * p[1] == c] for a, b in ((1, 0), (0, 1), (1, 1), (1, -1)) for c in range(-2, 5)]
        full = [l for l in full if len(l) == 3]
        assert len(full) == 8
        for l in full:
            d = (l[1][0] - l[0][0], l[1][1] - l[0][1])
            seg(f, at, (l[0][0] - .35 * d[0], l[0][1] - .35 * d[1]), (l[2][0] + .35 * d[0], l[2][1] + .35 * d[1]), "h", DASH)
            seg(f, at, l[0], l[2])
        for p in P:
            f.dot(*at(p))
    with Fig("rich", 208) as f:
        k = 3
        at = frame(16, 200, 56, 10.4)
        P = set(it.product(range(1, k + 1), range(1, 2 * k * k + 1)))
        for s, t in ((1, 1), (1, 9), (2, 4), (3, 2), (3, 9), (2, 9)):
            assert sum(y == s * x + t for x, y in P) == k
            seg(f, at, (.6, s * .6 + t), (3.4, s * 3.4 + t), "l", ' stroke-width="1.3"')
        for p in P:
            f.dot(*at(p), "a", 2.6)

if reading("dev.geo.incidence.sums.nineteen-and-forty-two"):
    with Fig("tables", 150) as f:
        for ox, A, op in ((8, [1, 2, 3, 4, 5], lambda a, b: a + b), (138, [1, 2, 4, 8, 16], lambda a, b: a * b)):
            vals = sorted({op(a, b) for a in A for b in A})
            assert len(vals) == 9
            for i, a in enumerate(A):
                for j, b in enumerate(A):
                    v = vals.index(op(a, b))
                    f.raw(f'<rect class="a" opacity="{n1(.12 + .5 * (v % 3) / 2 + .1 * (v // 3))}" x="{ox + 22 * j}" y="{22 + 22 * i}" width="21" height="21"/>')
                    if v % 3 == 2 or v >= 7:
                        f.raw(f'<text x="{n1(ox + 22 * j + 10.5)}" y="{22 + 22 * i + 14}" text-anchor="middle" style="font-size:10px;fill:#fff">{op(a, b)}</text>')
                    else:
                        f.text(ox + 22 * j + 10.5, 22 + 22 * i + 14, str(op(a, b)), size=10)
    with Fig("grid", 230) as f:
        A = range(1, 11)
        S, T = sorted({a + b for a in A for b in A}), sorted({a * b for a in A for b in A})
        assert (len(S), len(T)) == (19, 42)
        at = lambda p: (12 + 12.2 * (p[0] - 1), 218 - 2.1 * p[1])
        for p in it.product(S, T):
            f.dot(*at(p), "c", 1)
        for a, b in ((3, 2), (7, 5), (9, 9)):
            pts = [(b + c, a * c) for c in A]
            assert all(x in S and y in T for x, y in pts)
            seg(f, at, (b, 0), (b + 10.4, a * 10.4), "l", ' stroke-width="1.2"')
            for p in pts:
                f.dot(*at(p), "a", 2.6)

if reading("dev.geo.incidence.distance.root-sixty-five"):
    with Fig("arrows", 236) as f:
        at = frame(128, 118, 12.6)
        V = [(a, b) for a in range(-8, 9) for b in range(-8, 9) if a * a + b * b == 65]
        assert len(V) == 16
        for a in range(-9, 10):
            for b in range(-9, 10):
                f.dot(*at((a, b)), "c", 1)
        for v in V:
            f.arrow(*at((0, 0)), *at(v), 0, "l", (3, 1), 3.4)
        f.dot(*at((0, 0)), "a", 3.6)
    with Fig("comb", 170) as f:
        s, h = 40, math.sqrt(3) / 2
        P = [(i + j / 2, j * h) for j in range(-2, 3) for i in range(-3, 4) if math.hypot(i + j / 2, j * h) < 2.1]
        at = frame(128, 85, 38)
        for p, q in it.combinations(P, 2):
            if abs(math.dist(p, q) - 1) < 1e-9:
                seg(f, at, p, q, "l" if (0, 0) in (p, q) else "h")
        for p in P:
            f.dot(*at(p), "a" if p == (0, 0) else "c", 4)
    with Fig("arcs", 168) as f:
        s = 62
        at = frame(128, 84, s)
        c = (.62, 0)
        w = math.degrees(math.acos(c[0]))
        for g in (c, (-c[0], 0)):
            x, y = at(g); f.raw(f'<circle class="h" cx="{n1(x)}" cy="{n1(y)}" r="{s}"/>')
            f.dot(x, y, "c", 3.4)
        arc(f, at, s, c, 1, 180 - w, 180 + w); arc(f, at, s, (-c[0], 0), 1, -w, w)
        t = math.sin(math.radians(w))
        for q, name, dy in (((0, t), "q", -10), ((0, -t), "r", 19)):
            f.dot(*at(q)); f.text(at(q)[0], at(q)[1] + dy, f"_{name}_")

if reading("dev.geo.incidence.joints.five-planes"):
    with Fig("shadow", 184) as f:
        m = 4
        at = frame(28, 176, 34)
        for i in range(1, m + 1):
            seg(f, at, (i, .3), (i, m + .7), "h"); seg(f, at, (.3, i), (m + .7, i), "h")
        for s in range(2, 2 * m + 1):
            lo, hi = max(.4, s - m - .6), min(m + .6, s - .4)
            seg(f, at, (lo, s - lo), (hi, s - hi), "l", ' stroke-width="1.2"')
        for p in it.product(range(1, m + 1), repeat=2):
            f.dot(*at(p))

if reading("dev.geo.incidence.area.nine-and-four"):
    from itertools import combinations
    cross = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    apart = lambda e, g: len(set(e) | set(g)) < 4 or not (cross(*e, g[0]) * cross(*e, g[1]) < 0 and cross(*g, e[0]) * cross(*g, e[1]) < 0)

    def cut(P, key):
        """A division: take the segments in the order of `key` as long as they cross none before."""
        E = []
        for e in sorted(combinations(P, 2), key=key):
            if all(apart(e, g) for g in E):
                E.append(e)
        return E
    S = [(0, 0), (4, 0), (4, 4), (0, 4)] + [(1.1, 1), (2.6, .8), (3, 2.5), (1.3, 2.9), (2, 1.9)]
    with Fig("two", 136) as f:
        short = cut(S, lambda e: math.dist(*e))
        thin = cut(S, lambda e: abs(math.dist(*e) - 3.1))
        assert set(short) != set(thin)
        for ox, E in ((16, short), (140, thin)):
            assert len(E) == 3 * 9 - 4 - 3
            at = frame(ox, 118, 25)
            for e in E:
                seg(f, at, *e, "l", ' stroke-width="1.3"')
            for p in S:
                f.dot(*at(p), "a", 3.4)
    with Fig("fan", 160) as f:
        at = frame(128, 82, 62)
        R = [(math.cos(math.radians(w)) * r, math.sin(math.radians(w)) * r) for w, r in ((10, 1.3), (75, 1), (130, 1.2), (190, 1.35), (255, 1.05), (315, 1.2))]
        for i, p in enumerate(R):
            q = R[(i + 1) % 6]
            poly(f, at, [(0, 0), p, q], "l", ' stroke-width="1.3"')
            a, b = (math.degrees(math.atan2(y, x)) for x, y in (p, q))
            r = .3 + .07 * (i % 2)
            arc(f, at, 62, (0, 0), r, a, b, "h")
        f.dot(*at((0, 0)))
    with Fig("reeve", 176) as f:
        for ox, h in ((66, 1), (184, 4)):
            P = lambda p: (ox + 46 * (p[0] - .5) - 20 * (p[1] - .5), 150 - 30 * p[2] - 15 * p[1])
            C = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, h)]
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(P, ((0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)))) + "Z", "h")
            (x, y), (u, v) = P((1, 1, 0)), P((1, 1, h))
            f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", "h", DASH)
            for a, b in combinations(C, 2):
                (x, y), (u, v) = P(a), P(b)
                f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", "l", DASH if (a, b) == (C[0], C[2]) or (a, b) == (C[1], C[2]) else "")
            for c in C:
                f.dot(*P(c), "a", 3.6)
