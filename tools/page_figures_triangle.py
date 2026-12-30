"""Draw the figures of the pages on triangles (library/pages) into library/drills/figures.

    python3 tools/page_figures_triangle.py
"""
import cmath
import math

from drill_figures import Fig, n1

MOSS = ' style="stroke:var(--moss);stroke-width:2.2"'
BOLD = ' stroke-width="2.2"'


def curve(f, ps, k="l", more="", closed=False):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in ps) + ("Z" if closed else ""), k, more)


def ring(f, c, r, k="l", more=""):
    f.path(f"M{n1(c[0] + r)} {n1(c[1])}A{n1(r)} {n1(r)} 0 1 0 {n1(c[0] - r)} {n1(c[1])}A{n1(r)} {n1(r)} 0 1 0 {n1(c[0] + r)} {n1(c[1])}Z", k, more)


def mid(p, q):
    return ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)


def foot(p, q, r):
    """The foot of the perpendicular from p to the line q r."""
    d = (r[0] - q[0], r[1] - q[1])
    t = ((p[0] - q[0]) * d[0] + (p[1] - q[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2)
    return (q[0] + t * d[0], q[1] + t * d[1])


def circumcentre(p, q, r):
    (a, b), (c, d), (e, g) = p, q, r
    w = 2 * (a * (d - g) + c * (g - b) + e * (b - d))
    return (((a * a + b * b) * (d - g) + (c * c + d * d) * (g - b) + (e * e + g * g) * (b - d)) / w,
            ((a * a + b * b) * (e - c) + (c * c + d * d) * (a - e) + (e * e + g * g) * (c - a)) / w)


# The field with the sides 25, 39, 56 and a barn where the altitude would have to be walked.
with Fig("barn", 132) as f:
    at = lambda p: (16 + 4 * p[0], 104 - 4 * p[1])
    A, B, C = (0, 0), (56, 0), (20, 15)
    assert (math.dist(A, C), math.dist(B, C), math.dist(A, B)) == (25, 39, 56)
    curve(f, map(at, (A, B, C)), "l", BOLD, True)
    curve(f, map(at, (C, (20, 0))), "h", ' stroke-dasharray="4 4"')
    f.path("M82 90V72L96 62L110 72V90Z", "wash"); f.path("M82 90V72L96 62L110 72V90Z", "l")
    f.text(46, 64, "25"); f.text(186, 64, "39"); f.text(128, 123, "56")

# The incircle, an excircle and the four lengths on one side line.
with Fig("four-lengths", 236) as f:
    a, b, c = 13, 14, 15
    s = 21
    F = 84
    # A at the origin, the line AB to the right
    x = (b * b + c * c - a * a) / (2 * c); y = 2 * F / c
    k = 6.7
    at = lambda p: (16 + k * p[0], 34 + k * p[1])
    r, ra = F / s, F / (s - a)
    I, J = (s - a, r), (s, ra)
    A, B, C = (0, 0), (c, 0), (x, y)
    for q in (I, J):
        rad = r if q == I else ra
        for u, v in ((A, B), (B, C), (C, A)):
            assert abs(math.dist(q, foot(q, u, v)) - rad) < 1e-9
    f2 = lambda t: (t * x / b, t * y / b)
    curve(f, map(at, (A, (22.4, 0))), "h"); curve(f, map(at, (A, f2(22.4))), "h")
    curve(f, map(at, (A, B, C)), "l", BOLD, True)
    ring(f, at(I), k * r, "l"); ring(f, at(J), k * ra, "l")
    for t in (0, s - a, c, s):
        f.dot(*at((t, 0)))
    f.dot(*at(C)); f.dot(*at(I), "b", 3.6); f.dot(*at(J), "b", 3.6)
    for u, v, name in ((0, 8, "_s_ − _a_"), (8, 15, "_s_ − _b_"), (15, 21, "_s_ − _c_")):
        f.text(at(((u + v) / 2, 0))[0], 20, name, size=13)
    f.text(at(A)[0], at(A)[1] + 24, "_A_"); f.text(at(B)[0] + 2, at(B)[1] + 22, "_B_"); f.text(at(C)[0] - 14, at(C)[1] + 10, "_C_")

# Three ways to find a middle: the triangle (0,0), (6,0), (2,4).
with Fig("three-middles", 196) as f:
    at = lambda p: (32 + 32 * p[0], 160 - 32 * p[1])
    A, B, C = (0, 0), (6, 0), (2, 4)
    O, H, G = circumcentre(A, B, C), (2, 2), (8 / 3, 4 / 3)
    assert math.dist(O, (3, 1)) < 1e-9
    curve(f, map(at, (A, B, C)), "l", BOLD, True)
    curve(f, map(at, ((1.2, 2.8), (3.8, .2))), "l", MOSS)
    for q, k in ((O, "a"), (G, "b"), (H, "c")):
        f.dot(*at(q), k, 5.2)
    f.text(at(O)[0] + 15, at(O)[1] + 2, "_O_"); f.text(at(G)[0] + 14, at(G)[1] - 4, "_G_"); f.text(at(H)[0] + 14, at(H)[1] - 4, "_H_")

# The circle of the nine points.
with Fig("nine-points", 236) as f:
    A, B, C = (20, 206), (236, 206), (92, 24)
    O = circumcentre(A, B, C)
    H = tuple(A[i] + B[i] + C[i] - 2 * O[i] for i in (0, 1))
    N, R = mid(O, H), math.dist(O, A) / 2
    curve(f, (A, B, C), "l", BOLD, True)
    T = [(A, B, C), (B, C, A), (C, A, B)]
    for p, q, r in T:
        curve(f, (p, foot(p, q, r)), "h")
    ring(f, N, R, "l", MOSS)
    for p, q, r in T:
        for z, k in ((foot(p, q, r), "a"), (mid(q, r), "b"), (mid(p, H), "c")):
            assert abs(math.dist(z, N) - R) < 1e-9
            f.dot(*z, k)
    f.dot(*H, "a", 3); f.text(H[0] + 15, H[1] + 1, "_H_")

# A floor of one crooked triangle and three equilateral ones; the marked centres form a net.
with Fig("crooked-floor", 230) as f:
    w = cmath.exp(2j * math.pi / 3)
    P = [0j, 46 + 0j, 14 + 25j]            # against the clock, upwards positive
    tip = lambda u, v: u + (v - u) * cmath.exp(-1j * math.pi / 3)
    tiles = [(P, "t")] + [([P[i], P[(i + 1) % 3], tip(P[i], P[(i + 1) % 3])], "abc"[i]) for i in range(3)]
    cen = [sum(t) / 3 for t, k in tiles[1:]]
    assert abs(abs(cen[0] - cen[1]) - abs(cen[1] - cen[2])) < 1e-9
    seen = {}
    todo = [(1, 0j)]
    while todo:
        m, t = todo.pop()
        key = (round(m.real, 3) if isinstance(m, complex) else 1.0, round(complex(m).imag, 3), round(t.real, 1) + 0.0, round(t.imag, 1) + 0.0)
        if key in seen or abs(t) > 420:
            continue
        seen[key] = (m, t)
        for z in cen:
            todo.append((complex(m * w), m * (z - w * z) + t))
    at = lambda z: (110 + z.real, 128 - z.imag)
    inside = lambda q: all(-1 < x < 257 and -1 < y < 231 for x, y in q)
    done, marks = set(), set()
    for m, t in seen.values():
        for tile, k in tiles:
            q = [at(m * z + t) for z in tile]
            c = (round(sum(x for x, _ in q) / 3), round(sum(y for _, y in q) / 3))
            if (c, k) in done or not inside(q):
                continue
            done.add((c, k))
            curve(f, q, "wash" if k == "t" else "h", "", True)
            if k == "t":
                curve(f, q, "h", "", True)
            else:
                marks.add((sum(x for x, _ in q) / 3, sum(y for _, y in q) / 3))
    side = abs(cen[0] - cen[1])
    ms = sorted(marks)
    pairs = {(p, q) for p in ms for q in ms if p < q and abs(math.dist(p, q) - side) < .01}
    for p, q in sorted(pairs):
        curve(f, (p, q), "l", ' style="stroke:var(--moss);stroke-width:1.3"')
    for p in ms:
        f.dot(*p, "b", 3.2)
