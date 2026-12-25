"""Draw the figures of the readings on analysis. Positions that state something are computed.

    python3 tools/reading_figures_analysis.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def disc(f, x, y, r, k="wash"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def curve(f, g, X, Y, a, b, k="l", n=80):
    f.path("M" + "L".join(f"{n1(X(a + (b - a) * i / n))} {n1(Y(g(a + (b - a) * i / n)))}" for i in range(n + 1)), k)


def halvings(n):
    v = 0
    while n % 2 == 0:
        n, v = n // 2, v + 1
    return v


# ---------------------------------------------------------------- What can be said with distances alone?
reading("dev.ana.near.limits.distances-alone")

# The sums 1, 3, 7, ..., their difference from -1, and a bar of the length 1/2^v.
with Fig("sums", 158) as f:
    f.text(30, 16, "sum", size=12); f.text(92, 16, "from −1", size=12); f.text(128, 16, "halvings", "start", 12)
    for i in range(5):
        s = 2 ** (i + 1) - 1
        y = 42 + 26 * i
        f.text(30, y, str(s)); f.text(92, y, str(s + 1))
        f.box(128, y - 11, 224 * 2.0 ** -halvings(s + 1), 13, "wash", r=3)
        f.text(128 + 224 * 2.0 ** -halvings(s + 1) + 6, y, str(halvings(s + 1)), "start", 12)

with Fig("third", 104) as f:
    p, q = (84, 52), (172, 52)
    disc(f, *p, 49); disc(f, *q, 49)
    f.line(*p, 128, 40); f.line(128, 40, *q); f.line(*p, *q, "h")
    f.dot(*p); f.dot(*q); f.dot(128, 40, "c")
    f.text(p[0] - 14, 57, "_p_"); f.text(q[0] + 14, 57, "_q_"); f.text(128, 30, "_x_")

# 0 to 15, sorted by the last binary digit first. The path of 15 = 1111 is drawn strongly.
with Fig("tree", 150) as f:
    pos = lambda n, k: sum((n >> i & 1) * 2 ** (k - 1 - i) for i in range(k))
    P = lambda n, k: (128 + ((pos(n, k) + .5) / 2 ** k - .5) * 240, 10 + 28 * k)
    for k in range(4):
        for n in range(2 ** k):
            for m in (n, n + 2 ** k):
                f.line(*P(n, k), *P(m, k + 1), "l" if m == 2 ** (k + 1) - 1 else "h")
    for n in range(16):
        x, y = P(n, 4)
        f.dot(x, y, "a" if n in (1, 3, 7, 15) else "c", 3.4)
        f.text(x, y + 19, str(n), size=11.5)

with Fig("ball", 128) as f:
    at = lambda n: 128 + (n - 5) * 6.6
    for y, near in ((26, lambda n: n == 5 or halvings(n - 5) >= 3), (84, lambda n: abs(n - 5) < 4)):
        for n in range(-13, 24):
            f.dot(at(n), y, "a" if near(n) else "c", 3.4 if near(n) else 1.6)
            if near(n) and (y < 50 or n in (2, 5, 8)):
                f.text(at(n), y + 21, str(n).replace("-", "−"), size=12)

# Strips of equal height around 1/p for p = 0.8 and p = 0.25, and what 1/x sends into them.
with Fig("reciprocal", 190) as f:
    X, Y = (lambda x: 24 + 214 * x), (lambda y: 168 - 26 * y)
    e = .5
    for p in (.8, .25):
        lo, hi = 1 / p - e, 1 / p + e
        f.box(X(0), Y(hi), 214, Y(lo) - Y(hi), "wash", r=0)
        for x in (1 / hi, min(1, 1 / lo)):
            f.line(X(x), Y(1 / x), X(x), Y(0), "h")
        f.line(X(1 / hi), Y(0), X(min(1, 1 / lo)), Y(0), "x")
    f.line(X(0), Y(0), X(1), Y(0), "h"); f.line(X(0), Y(0), X(0), Y(6), "h")
    curve(f, lambda x: 1 / x, X, Y, 1 / 6, 1)
    f.text(X(0), 185, "0"); f.text(X(1), 185, "1"); f.text(X(.25), 185, "_p_", size=13); f.text(X(.8), 185, "_q_", size=13)

with Fig("root", 142) as f:
    X, Y = (lambda x: 22 + 212 * x), (lambda y: 118 - 100 * y)
    f.line(X(0), Y(0), X(1), Y(0), "h")
    for x in (1, 1 / 4, 1 / 16, 1 / 64):
        f.line(X(0), Y(0), X(x), Y(math.sqrt(x)), "h"); f.dot(X(x), Y(math.sqrt(x)), "a", 3.4)
    f.path("M" + "L".join(f"{n1(X((i / 60) ** 2))} {n1(Y(i / 60))}" for i in range(61)))
    f.text(X(0), 136, "0"); f.text(X(1), 136, "1"); f.text(X(1 / 4), 136, "¼")

# Witnesses at distances just below 1, 1/2, 1/3, ... from p, and images outside the ball around f(p).
with Fig("witnesses", 134) as f:
    R = 54
    for n in (1, 2, 3, 4):
        disc(f, 62, 60, R / n, "h")
    for n in range(1, 8):
        t = 2.4 * n
        f.dot(62 + .84 * R / n * math.cos(t), 60 + .84 * R / n * math.sin(t), "b", 3)
    f.dot(62, 60, "a", 3)
    disc(f, 196, 60, 32); f.dot(196, 60, "a", 3)
    for n in range(1, 8):
        t = 2.4 * n + 1
        r = 38 + 3 * (n * 5 % 4)
        f.dot(196 + r * math.cos(t), 60 + r * math.sin(t), "b", 3)
    f.arrow(114, 14, 160, 14, bend=-6, cut=(0, 0)); f.text(137, 30, "_f_")
    f.text(62, 126, "_p_"); f.text(196, 126, "_f_(_p_)")
