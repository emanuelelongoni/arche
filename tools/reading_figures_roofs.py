"""Draw the figures of the reading on curves of roofs. Every position is computed from the function.

    python3 tools/reading_figures_roofs.py
"""
from math import comb

import drill_figures as df

n1 = df.n1
df.HERE = df.HERE.parents[2] / "library/developments/dev.ana.fractals.roof-length.shorter-steps/figures"
DASH = ' stroke-dasharray="3 4"'


def roofs(r, x, depth=14):
    """The sum of r^n s(2^n x), exact where x is a multiple of 2^-depth."""
    return sum(r**n * abs((u := 2**n * x) - round(u)) for n in range(depth))


def path(f, points, k="l", more=""):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in points), k, ' fill="none"' + more)


def graph(f, h, X, Y, a, b, k="l", n=512, more=""):
    path(f, [(X(t), Y(h(t))) for t in (a + (b - a) * i / n for i in range(n + 1))], k, more)


T = lambda x: roofs(0.5, x)

with df.Fig("steps", 316) as f:
    for foot, q in ((146, 1), (304, 2)):
        X, Y = (lambda x: 8 + 240 * x), (lambda y: foot - 200 * y)
        f.line(8, foot, 248, foot, "h")
        graph(f, T, X, Y, 0, 1, "h")
        path(f, [(X(i / 4**q), Y(T(i / 4**q))) for i in range(4**q + 1)], "x")
        if q == 1:
            for i in range(5):
                f.dot(X(i / 4), Y(T(i / 4)), "b", 3.4)

with df.Fig("halving", 196) as f:
    # The cell from 1/4 to 3/8 of the curve with r = 0.6, magnified. The copy has the level 3.
    r, a, b = 0.6, 0.25, 0.375
    g = lambda x: roofs(r, x)
    low = g(a)
    X, Y = (lambda x: 14 + 228 * (x - a) / (b - a)), (lambda y: 176 - 620 * (y - low))
    m = (a + b) / 2
    graph(f, g, X, Y, a, b, "h")
    path(f, [(X(a), Y(g(a))), (X(b), Y(g(b)))], "l")
    path(f, [(X(a), Y(g(a))), (X(m), Y(g(m))), (X(b), Y(g(b)))], "x")
    f.path(f"M{n1(X(m))} {n1(Y((g(a) + g(b)) / 2))}V{n1(Y(g(m)))}", "l", DASH)
    for t in (a, m, b):
        f.dot(X(t), Y(g(t)), "b", 4)
    f.text(X(m) + 7, (Y(g(m)) + Y((g(a) + g(b)) / 2)) / 2 + 14, "_r_ⁿ/2", "start")

with df.Fig("bars", 158) as f:
    top = comb(16, 8)
    for k in range(17):
        h = 122 * comb(16, k) / top
        if h > 0.4:
            f.raw(f'<rect class="a" x="{n1(11 + 14 * k)}" y="{n1(130 - h)}" width="10" height="{n1(h)}"/>')
    f.line(8, 130, 248, 130)
    for v in (-16, -8, 0, 8, 16):
        f.text(16 + 14 * (v + 16) / 2, 149, f"{v}".replace("-", "−"), size=12)

with df.Fig("updown", 220) as f:
    # The curve goes up by 0.9, down by 0.6 and up by 0.5; v and w are computed from the pieces.
    ease = lambda t: t * t * (3 - 2 * t)
    turns = [(0, 0.0), (0.4, 0.9), (0.7, 0.3), (1, 0.8)]

    def height(x, rise=lambda d: d):
        total = 0
        for (p, y), (q, z) in zip(turns, turns[1:]):
            total += rise(z - y) * ease(min(1, max(0, (x - p) / (q - p))))
        return total
    X, Y = (lambda x: 14 + 214 * x), (lambda y: 206 - 95 * y)
    f.line(14, 206, 228, 206, "h")
    graph(f, lambda x: height(x, lambda d: abs(d) - d), X, Y, 0, 1, "h", 120)
    graph(f, lambda x: height(x, abs), X, Y, 0, 1, "x", 120)
    graph(f, height, X, Y, 0, 1, "l", 120)
    for t, s in ((height(1), "h"), (height(1, abs), "v"), (height(1, lambda d: abs(d) - d), "w")):
        f.text(234, Y(t) + 5, f"_{s}_", "start")

with df.Fig("three", 330) as f:
    X = lambda x: 8 + 240 * x
    for foot, r in ((322, 0.3), (210, 0.5), (112 - 24, 0.7)):
        Y = lambda y, foot=foot: foot + 24 * (r == 0.7) - 92 * y
        graph(f, lambda x: roofs(r, x), X, Y, 0, 1, "l", 1024)

with df.Fig("column", 256) as f:
    # One column of the paper for r = 0.7: the cell of level 4 from 5/16 to 6/16, squares of side 1/16.
    r, n, j = 0.7, 4, 5
    g = lambda x: roofs(r, x, 16)
    side = 40
    X = lambda x: 88 + side * (x * 2**n - j)
    values = [g((j + i / 512) / 2**n) * 2**n for i in range(513)]
    low, high = int(min(values)), -int(-max(values) // 1)
    Y = lambda y: 246 - side * (y * 2**n - low)
    for k in range(high - low):
        f.box(88, 246 - side * (k + 1), side, side, "wash", 0)
    for k in range(high - low + 1):
        f.line(48, 246 - side * k, 168, 246 - side * k, "h")
    for k in range(4):
        f.line(48 + side * k, 246, 48 + side * k, 246 - side * (high - low), "h")
    graph(f, g, X, Y, j / 2**n, (j + 1) / 2**n, "l", 512)
