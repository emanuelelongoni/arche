"""Draw the figures of the reading on open sets. Positions are computed from the maps themselves.

    python3 tools/reading_figures_opens.py
"""
import math

import drill_figures as df

df.HERE = df.HERE.parents[2] / "library/developments/dev.top.limits.continuity.open-sets-only/figures"
Fig, n1 = df.Fig, df.n1


def disc(f, x, y, r, k="wash"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def shape(f, pts, k):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


def corners(x, y, r):
    return [(x + r, y), (x, y + r), (x - r, y), (x, y - r)]


def square(x, y, r):
    return [(x + r, y + r), (x - r, y + r), (x - r, y - r), (x + r, y - r)]


# The three ways from (0,0) to (3,4) on a grid.
with Fig("three", 196) as f:
    s = 38
    P = lambda a, b: (66 + a * s, 170 - b * s)
    for i in range(4):
        f.line(*P(i, 0), *P(i, 4), "h")
    for j in range(5):
        f.line(*P(0, j), *P(3, j), "h")
    f.line(*P(0, 0), *P(3, 4))
    f.path("M" + "L".join("%s %s" % tuple(map(n1, P(*p))) for p in [(0, 0), (3, 0), (3, 4)]), "l")
    king = [(0, 0), (0, 1), (1, 2), (2, 3), (3, 4)]
    f.path("M" + "L".join("%s %s" % tuple(map(n1, P(*p))) for p in king), "l")
    for p in king[1:-1]:
        f.dot(*P(*p), "b", 3.4)
    f.dot(*P(0, 0)); f.dot(*P(3, 4))
    f.text(P(3, 0)[0] + 8, P(3, 1.9)[1], "taxi 7", "start"); f.text(P(0, 0)[0] - 8, P(0, 1.4)[1], "king 4", "end")
    f.text(P(1.75, 0)[0], P(0, 1.45)[1], "crow 5", "start")

# The balls of radius 1, one beside the other.
with Fig("balls", 104) as f:
    r = 32
    shape(f, corners(42, 44, r), "wash"); disc(f, 128, 44, r); shape(f, square(214, 44, r), "wash")
    for x, s in ((42, "taxi"), (128, "crow"), (214, "king")):
        f.dot(x, 44, "a", 3.4); f.text(x, 96, s)

# A disc, in it a square, in it a disc, in it a square cornerwise.
with Fig("nested", 152) as f:
    c, r = (128, 76), 70
    disc(f, *c, r)
    q = r / math.sqrt(2) - 2
    shape(f, square(*c, q), "l")
    disc(f, *c, q - 4)
    shape(f, corners(*c, q - 6), "l")
    f.dot(*c, "a", 3.4)

# A ball around q inside the ball around p; s = r - d(q, p).
with Fig("inner", 160) as f:
    p, r, q = (128, 80), 74, (164, 56)
    d = math.dist(p, q)
    s = r - d
    disc(f, *p, r); disc(f, *q, s)
    disc(f, *q, s, "h")
    f.line(*p, *q)
    u = ((q[0] - p[0]) / d, (q[1] - p[1]) / d)
    f.line(*q, q[0] + s * u[0], q[1] + s * u[1], "h")
    f.dot(*p); f.dot(*q)
    f.text(p[0] - 11, p[1] + 14, "_p_"); f.text(q[0] - 4, q[1] - 10, "_q_")
    f.text(q[0] + s * u[0] / 2 + 3, q[1] + s * u[1] / 2 + 15, "_s_")

# The graph of x^2, the strip between 1 and 4, and what lands in it.
with Fig("strip", 190) as f:
    X = lambda x: 128 + x * 46
    Y = lambda y: 156 - y * 30
    f.box(X(-2.5), Y(4), X(2.5) - X(-2.5), Y(1) - Y(4), "wash", r=0)
    f.line(X(-2.6), Y(0), X(2.6), Y(0), "h")
    f.path("M" + "L".join(f"{n1(X(i / 20))} {n1(Y((i / 20) ** 2))}" for i in range(-44, 45)), "l")
    for a in (1, -1):
        for b in (1, 2):
            f.line(X(a * b), Y(0), X(a * b), Y(b * b), "h")
        f.line(X(a), Y(0), X(2 * a), Y(0))
        f.dot(X(a), Y(0), "c", 3.6); f.dot(X(2 * a), Y(0), "c", 3.6)
    for v in (-2, -1, 1, 2):
        f.text(X(v), Y(0) + 20, str(v).replace("-", "−"))
    f.text(X(0), Y(2.3), "_V_"); f.text(X(-2.5) - 6, Y(1) + 4, "1", "end"); f.text(X(-2.5) - 6, Y(4) + 4, "4", "end")

# The intervals from -1/n to 1/n.
with Fig("shrink", 128) as f:
    at = lambda v: 128 + v * 106
    f.line(at(0), 8, at(0), 108, "h")
    for n in range(1, 7):
        y = 14 + 17 * (n - 1)
        f.line(at(-1 / n) + 3, y, at(1 / n) - 3, y)
        f.dot(at(-1 / n), y, "c", 3); f.dot(at(1 / n), y, "c", 3)
    f.text(at(0), 124, "0")

# The line above, its image under x/(1+|x|) below.
with Fig("squeeze", 128) as f:
    top = lambda v: 128 + v * 18
    low = lambda v: 128 + v * 108
    h = lambda x: x / (1 + abs(x))
    f.line(6, 28, 250, 28, "h"); f.line(low(-1) + 5, 96, low(1) - 5, 96, "h")
    for v in range(-6, 7):
        f.line(top(v), 32, low(h(v)), 92, "h")
        f.dot(top(v), 28, "a", 3.2); f.dot(low(h(v)), 96, "b", 3.2)
    for v in (-1, 1):
        f.dot(low(v), 96, "c", 4); f.text(low(v), 118, str(v).replace("-", "−"))
    for v in (-6, 0, 6):
        f.text(top(v), 17, str(v).replace("-", "−"))

# The space S with its open sets.
with Fig("two", 110) as f:
    f.box(38, 12, 180, 84, "wash", r=40); f.box(134, 24, 70, 60, "wash", r=30)
    f.dot(84, 54); f.dot(169, 54)
    f.text(84, 76, "0"); f.text(169, 76, "1")
