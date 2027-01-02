"""Draw the figures of the readings on repeated steps. Positions that state something are computed.

    python3 tools/reading_figures_orbits.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def ring(f, x, y, r, k="h"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def curve(f, g, X, Y, a, b, k="l", n=80):
    f.path("M" + "L".join(f"{n1(X(a + (b - a) * i / n))} {n1(Y(g(a + (b - a) * i / n)))}" for i in range(n + 1)), k)


def orbit(step, x):
    """The tail and the cycle of a point in a finite set."""
    seen = []
    while x not in seen:
        seen.append(x)
        x = step(x)
    t = seen.index(x)
    return seen[:t], seen[t:]


# ---------------------------------------------------------------- When does a repeated step come back to where it began?
reading("dev.top.orbits.tail-and-cycle.one-by-fifty-six")

with Fig("rho", 236) as f:
    tail, cycle = orbit(lambda r: 10 * r % 56, 1)
    C, R, n = (128, 88), 62, len(cycle)
    P = [(C[0] + R * math.sin(math.pi - 2 * math.pi * i / n), C[1] - R * math.cos(math.pi - 2 * math.pi * i / n)) for i in range(n)]
    Q = [(128 - 38 * (len(tail) - i), 150 + 0 + 26 * (len(tail) - i) ** .8 - 0) for i in range(len(tail))]
    way = Q + P
    for a, b in zip(way, way[1:] + [P[0]]):
        f.arrow(*a, *b, 0, "l", (15, 15))
    for (x, y), r in zip(way, tail + cycle):
        f.text(x, y + 5, str(r), size=15)

with Fig("joined", 116) as f:
    a, b, c, d = (28, 92), (84, 74), (148, 58), (132, 14)
    e = (212, 40)
    f.arrow(*a, *b), f.arrow(*b, *c), f.arrow(*d, *c), f.arrow(*c, *e, 14), f.arrow(*e, *d, 20)
    f.dot(*a, "b"), f.dot(*b, "b"), f.dot(*c, "c"), f.dot(*d), f.dot(*e)

with Fig("circle", 216) as f:
    C, R = (128, 108), 78
    P = lambda x, r=R: (C[0] + r * math.sin(2 * math.pi * x), C[1] - r * math.cos(2 * math.pi * x))
    ring(f, *C, R)
    pts = [1 / 12, 1 / 6, 1 / 3, 2 / 3]
    for a, b, h in zip(pts, pts[1:] + [1 / 3], (0, 8, 22, 22)):
        f.arrow(*P(a), *P(b), h)
    for x, s, k in zip(pts, ("¹⁄₁₂", "¹⁄₆", "¹⁄₃", "²⁄₃"), "bbaa"):
        f.dot(*P(x), k); f.text(P(x, R + 18)[0], P(x, R + 18)[1] + 5, s, size=15)
    f.line(*P(0, R - 4), *P(0, R + 4)); f.text(P(0, R + 14)[0], P(0, R + 14)[1] + 2, "0", size=14)

# ---------------------------------------------------------------- When do two motions differ only in the names of the points?
reading("dev.top.orbits.map-of-systems.shadow-of-a-circle")

with Fig("dictionary", 150) as f:
    xs = [36, 98, 160, 222]
    for i, x in enumerate(xs):
        f.text(x, 45, str(i)); f.text(x, 121, str(2 ** i % 5))
        f.arrow(x, 40, x, 116, 0, "h", (13, 13))
        if i < 3:
            f.arrow(x, 40, xs[i + 1], 40, 0, "l", (12, 12)); f.arrow(x, 116, xs[i + 1], 116, 0, "l", (12, 12))
    f.arrow(xs[3], 32, xs[0], 32, 26, "l", (8, 8)); f.arrow(xs[3], 128, xs[0], 128, -26, "l", (8, 8))

with Fig("shadow", 232) as f:
    C, R = (128, 104), 84
    P = lambda x: (C[0] + R * math.cos(2 * math.pi * x), C[1] - R * math.sin(2 * math.pi * x))
    ring(f, *C, R)
    f.line(C[0] - R, C[1], C[0] + R, C[1], "h")
    for k in range(1, 5):
        f.line(*P(k / 5), P(k / 5)[0], C[1], "h")
    order = [1, 2, 4, 3]
    for a, b in zip(order, order[1:] + [1]):
        f.arrow(*P(a / 5), *P(b / 5), 0, "l")
    for k, s in zip(range(1, 5), ("¹⁄₅", "²⁄₅", "³⁄₅", "⁴⁄₅")):
        f.dot(*P(k / 5)); x, y = P(k / 5)
        f.text(C[0] + (x - C[0]) * 1.2, C[1] + (y - C[1]) * 1.17 + 5, s, size=15)
    for k in (1, 2):
        f.dot(P(k / 5)[0], C[1], "b")
    a, b = P(1 / 5)[0], P(2 / 5)[0]
    f.arrow(a, C[1], b, C[1], -12, "l"); f.arrow(b, C[1], a, C[1], -12, "l")

# ---------------------------------------------------------------- Where does an orbit go if it never repeats?
reading("dev.top.orbits.limit-set.short-steps-for-ever")

with Fig("cylinder", 200) as f:
    P = lambda s, a: (128 + 86 * math.sin(2 * math.pi * a), 160 - 122 * s + 22 * math.cos(2 * math.pi * a))
    for s in (0, 1):
        f.path("M" + "L".join(f"{n1(P(s, a / 60)[0])} {n1(P(s, a / 60)[1])}" for a in range(61)), "h")
    f.line(*P(0, .25), *P(1, .25), "h"); f.line(*P(0, .75), *P(1, .75), "h")
    s, a, way = 1.0, 0.0, []
    for k in range(40):
        for j in range(12):
            u = j / 12
            way.append(P(s + (s / (1 + s) - s) * u, a + s * u))
        s, a = s / (1 + s), a + s
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in way), "h")
    s, a = 1.0, 0.0
    for k in range(40):
        f.dot(*P(s, a), "a", 3.6 if k < 8 else 2.4)
        s, a = s / (1 + s), a + s

# ---------------------------------------------------------------- How can one know the end without following the way?
reading("dev.top.orbits.watched-quantity.kept-and-falling")

with Fig("hyperbola", 214) as f:
    X, Y = (lambda u: 18 + 190 * (u - .9)), (lambda v: 196 - 170 * (v - .9))
    f.line(X(.9), Y(.9), X(1.98), Y(1.98), "h")
    curve(f, lambda u: 2 / u, X, Y, .99, 2.06)
    u, v = 1, 2
    pts = []
    for k in range(4):
        pts.append((X(u), Y(v))); u, v = (u + v) / 2, 2 * u * v / (u + v)
    f.arrow(*pts[0], *pts[1], -46, "l", (9, 9))
    f.dot(*pts[0]); f.dot(*pts[1]); f.dot(X(math.sqrt(2)), Y(math.sqrt(2)), "b")
    f.text(pts[0][0] + 12, pts[0][1] + 2, "(1, 2)", "start", 14)
    f.text(pts[1][0] + 8, pts[1][1] + 20, "(³⁄₂, ⁴⁄₃)", "middle", 14)

# ---------------------------------------------------------------- Can one orbit come near every place?
reading("dev.top.orbits.one-orbit-everywhere.every-word-in-one-number")

with Fig("words", 196) as f:
    X = lambda v: 16 + 224 * v
    for m in range(4):
        y = 40 + 44 * m
        f.line(X(0), y, X(1), y, "h")
        for i in range(2 ** m + 1):
            f.line(X(i / 2 ** m), y - 5, X(i / 2 ** m), y + 5, "h")
        k = 5 >> (3 - m)
        f.path(f"M{n1(X(k / 2 ** m))} {n1(y)}H{n1(X((k + 1) / 2 ** m))}", "l", ' style="stroke-width:4"')
        for i in range(2 ** m if m else 0):
            f.text(X((i + .5) / 2 ** m), y - 9, format(i, f"0{m}b"), size=14)

with Fig("cover", 236) as f:
    C = (128, 118)
    P = lambda x, r: (C[0] + r * math.sin(2 * math.pi * x), C[1] - r * math.cos(2 * math.pi * x))
    for n in range(5):
        r, a, l = 40 + 16 * n, 1.05 / 16 * 2 ** n % 1, 2 ** n / 16
        ring(f, *C, r)
        N = 90
        f.path("M" + "L".join("%s %s" % tuple(map(n1, P(a + l * i / N, r))) for i in range(N + 1)), "l", ' style="stroke-width:4"')

# ---------------------------------------------------------------- Can one predict a motion whose rule one knows exactly?
reading("dev.top.orbits.predict.fifty-five-steps")

with Fig("three", 210) as f:
    x = (58, 150)
    ring(f, *x, 40)
    Q = [(196 + 34 * math.cos(2 * math.pi * k / 3 - 1), 54 + 34 * math.sin(2 * math.pi * k / 3 - 1)) for k in range(3)]
    for a, b in zip(Q, Q[1:] + Q[:1]):
        f.arrow(*a, *b, 0, "h", (9, 9))
    p, y = (76, 172), (62, 126)
    f.arrow(*p, 150, 186, 10, "l", (6, 6)); f.arrow(150, 186, *p, 18, "l", (6, 6)); f.dot(150, 186, "a", 3)
    f.arrow(*y, Q[2][0] - 10, Q[2][1] + 8, -18, "l", (6, 6))
    f.dot(Q[2][0] - 10, Q[2][1] + 8, "a", 3)
    for q in Q:
        f.dot(*q, "b")
    f.dot(*x); f.dot(*p); f.dot(*y)
    f.text(x[0] - 14, x[1] + 6, "x", size=16); f.text(p[0] - 2, p[1] + 22, "p", size=16); f.text(y[0] - 14, y[1] + 2, "y", size=16)

# ---------------------------------------------------------------- What changes when time does not come in steps?
reading("dev.top.orbits.flow.three-photographs")

with Fig("kinds", 150) as f:
    f.dot(34, 76)
    ring(f, 104, 76, 34, "l"); f.dot(138, 76)
    f.arrow(80, 52, 84, 49, 0, "l", (0, 0))
    pts = [(160 + 82 * i / 60, 76 + 42 * math.sin(i / 60 * 7.2) * (1 - i / 90)) for i in range(61)]
    f.path("M" + "L".join(f"{n1(a)} {n1(b)}" for a, b in pts), "l")
    f.arrow(*pts[-2], *pts[-1], 0, "l", (0, 0)); f.dot(*pts[22])

with Fig("room", 176) as f:
    f.line(14, 34, 242, 34, "h")
    f.arrow(60, 34, 122, 34, 0, "l", (6, 6)); f.arrow(196, 34, 134, 34, 0, "l", (6, 6))
    f.dot(60, 34); f.dot(196, 34, "b"); f.dot(128, 34, "c")
    f.text(60, 20, "−1", size=14); f.text(196, 20, "1", size=14); f.text(128, 20, "0", size=14)
    f.arrow(68, 114, 188, 114, -48, "l", (8, 8)); f.arrow(188, 114, 68, 114, -48, "l", (8, 8))
    f.dot(68, 114); f.dot(188, 114, "b"); f.dot(128, 114, "c")
