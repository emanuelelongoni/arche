"""Draw the figures of the readings that the lane analysis-1 raises. Positions that state something are computed.

    python3 tools/reading_figures_raise_analysis-1.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def curve(f, g, X, Y, a, b, k="l", n=80):
    f.path("M" + "L".join(f"{n1(X(a + (b - a) * i / n))} {n1(Y(g(a + (b - a) * i / n)))}" for i in range(n + 1)), k)


# ---------------------------------------------------------------- What is left of an average in a single moment?
reading("dev.ana.deriv.mean-value.two-cameras")

# Ten kilometres in four minutes, with four kilometres in the first half.
with Fig("halves", 188) as f:
    way = lambda t: 2.5 * t - 0.25 * t * (4 - t) - 0.06 * t * (4 - t) * (t - 2)
    assert abs(way(0)) < 1e-9 and abs(way(2) - 4) < 1e-9 and abs(way(4) - 10) < 1e-9
    X, Y = (lambda t: 26 + 49 * t), (lambda w: 160 - 14.4 * w)
    f.line(X(0), Y(0), X(4), Y(0), "h")
    f.line(X(0), Y(0), X(4), Y(10), "h")
    curve(f, way, X, Y, 0, 4)
    f.line(X(0), Y(0), X(2), Y(4), "x"); f.line(X(2), Y(4), X(4), Y(10), "x")
    for t in (0, 2, 4):
        f.dot(X(t), Y(way(t)), "c" if t == 2 else "a")
        f.text(X(t), 180, f"12:0{t}", size=12)
    f.text(X(1) + 14, Y(2) + 14, "120", size=12); f.text(X(3) + 16, Y(7) + 12, "180", size=12)
    f.text(X(1.9), Y(5.9), "150", "end", 12)

# A span from u to v around x. The tangent at x, and the two errors at the ends.
with Fig("around", 172) as f:
    g = lambda x: 0.55 * x + 0.2 * x * x
    X, Y = (lambda x: 118 + 74 * x), (lambda y: 96 - 74 * y)
    u, v = -1.1, 1.35
    f.line(X(-1.45), Y(-1.45 * 0.55), X(1.65), Y(1.65 * 0.55), "h")
    curve(f, g, X, Y, -1.4, 1.6)
    for e, name in ((u, "_u_"), (v, "_v_")):
        f.line(X(e), Y(0.55 * e), X(e), Y(g(e)), "x")
        f.dot(X(e), Y(g(e)), "a")
        f.text(X(e), 166, name)
    f.dot(X(0), Y(0), "c"); f.text(X(0), 166, "_x_")

# The steady car, the other one, and below them the lead with its greatest value.
with Fig("ahead", 214) as f:
    L = lambda t: 1.1 * t * (1 - t) * (1.15 - 0.35 * t)
    X, Y, Z = (lambda t: 20 + 216 * t), (lambda w: 122 - 100 * w), (lambda w: 200 - 100 * w)
    top = max((i / 5000 for i in range(5001)), key=L)
    f.line(X(0), Y(0), X(1), Y(1), "h"); curve(f, lambda t: 0.72 * t + L(t) + 0.28 * t, X, Y, 0, 1)
    f.line(X(top), Y(top), X(top), Y(top + L(top)), "x")
    f.dot(X(0), Y(0)); f.dot(X(1), Y(1))
    f.line(X(0), Z(0), X(1), Z(0), "h"); curve(f, L, X, Z, 0, 1)
    f.line(X(top), Z(0), X(top), Z(L(top)), "x")
    f.line(X(top) - 34, Z(L(top)), X(top) + 34, Z(L(top)), "x")
    f.dot(X(top), Z(L(top)), "c"); f.dot(X(0), Z(0)); f.dot(X(1), Z(0))

# x^3 - x with two level chords whose ends are fractions, and the gap between them.
with Fig("level", 150) as f:
    g = lambda x: x ** 3 - x
    X, Y = (lambda x: 20 + 216 * (x - 0.3) / 0.56), (lambda y: 128 - 900 * (y + 0.386))
    curve(f, g, X, Y, 0.33, 0.83)
    for p, q, n in ((3, 5, 7), (7, 8, 13)):
        assert abs(g(p / n) - g(q / n)) < 1e-12
        f.line(X(p / n), Y(g(p / n)), X(q / n), Y(g(q / n)), "x")
        f.dot(X(p / n), Y(g(p / n))); f.dot(X(q / n), Y(g(q / n)))
    s = 1 / math.sqrt(3)
    f.raw(f'<circle class="x" cx="{n1(X(s))}" cy="{n1(Y(g(s)))}" r="4"/>')

# A walk from A to B, and the place farthest from the straight way, where the walker goes along it.
with Fig("walk", 150) as f:
    A, B = (26, 118), (230, 90)
    d = math.hypot(B[0] - A[0], B[1] - A[1]); e = ((B[0] - A[0]) / d, (B[1] - A[1]) / d); n = (e[1], -e[0])
    off = lambda t: 270 * t * (1 - t) * (0.95 - 0.25 * t)
    at = lambda t: tuple(A[i] + (B[i] - A[i]) * t + n[i] * off(t) for i in (0, 1))
    top = max((i / 5000 for i in range(5001)), key=off)
    f.line(*A, *B, "h")
    f.path("M" + "L".join(f"{n1(at(i / 120)[0])} {n1(at(i / 120)[1])}" for i in range(121)))
    p = at(top); foot = tuple(p[i] - n[i] * off(top) for i in (0, 1))
    f.line(*p, *foot, "h"); f.line(p[0] - 42 * e[0], p[1] - 42 * e[1], p[0] + 42 * e[0], p[1] + 42 * e[1], "x")
    f.dot(*A); f.dot(*B); f.dot(*p, "c")
    f.text(A[0], A[1] + 22, "_A_"); f.text(B[0], B[1] + 22, "_B_")

# The rectangle f times g over a span: two strips that fill what is new, exactly.
with Fig("growth", 168) as f:
    x, y, a, b, p, q = 52, 44, 120, 84, 38, 26
    f.box(x, y, a, b, "l", r=0)
    f.box(x + a, y, p, b, "wash", r=0); f.box(x, y - q, a + p, q, "wash", r=0)
    f.box(x, y - q, a + p, b + q, "l", r=0)
    f.line(x + a, y, x + a, y + b); f.line(x, y, x + a + p, y)
    f.text(x + a / 2, y + b + 18, "_f_(_x_)", size=12); f.text(x + a + p / 2, y + b + 18, "Δ_f_", size=12)
    f.text(x - 7, y + b / 2 + 5, "_g_(_x_)", "end", 12); f.text(x - 7, y - q / 2 + 4, "Δ_g_", "end", 12)

# A graph, and the same graph with the two directions exchanged. One step of each.
with Fig("mirror", 150) as f:
    g = lambda x: 0.35 * x + 0.65 * x ** 2.2
    u, v = 0.45, 0.85
    for x0, flip in ((16, False), (142, True)):
        P = lambda x, x0=x0, flip=flip: (x0 + 98 * (g(x) if flip else x), 122 - 98 * (x if flip else g(x)))
        f.line(x0, 122, x0 + 100, 122, "h"); f.line(x0, 122, x0, 22, "h")
        f.path("M" + "L".join(f"{n1(P(i / 60)[0])} {n1(P(i / 60)[1])}" for i in range(61)))
        (a, b), (c, d) = P(u), P(v)
        f.line(a, b, c, b, "x"); f.line(c, b, c, d, "x")
        f.dot(a, b); f.dot(c, d)
        f.text((a + c) / 2, b + 15, "_k_" if flip else "_h_"); f.text(c + 9, (b + d) / 2 + 5, "_h_" if flip else "_k_")
