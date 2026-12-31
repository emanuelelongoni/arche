"""Draw the figures of the readings on the sizes of sets. Every position that states something is computed.

    python3 tools/reading_figures_sizes.py
"""
import math
from fractions import Fraction as Q

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1


def frac(f, x, y, v, size=15):
    """A fraction with a bar, its middle at (x, y)."""
    w = size * .32 * max(len(str(v.numerator)), len(str(v.denominator))) + 3
    f.text(x, y - 4, str(v.numerator), size=size); f.text(x, y + size * .82, str(v.denominator), size=size)
    f.line(x - w, y, x + w, y)


# ---------------------------------------------------------------- What fits into a list?
reading("dev.set.match.next-fraction.no-fraction-twice")

with Fig("table", 196) as f:
    X, Y = lambda p: 34 + 42 * (p - 1), lambda q: 24 + 42 * (q - 1)
    walk = [(p, s - p) for s in range(2, 8) for p in range(1, s)]
    walk = [(p, q) for p, q in walk if p <= 5 and q <= 4 and p + q <= 6]
    for (p, q), (r, s) in zip(walk, walk[1:]):
        if p + q == r + s:
            a = math.hypot(X(r) - X(p), Y(s) - Y(q)); u, v = (X(r) - X(p)) / a, (Y(s) - Y(q)) / a
            f.line(X(p) + 15 * u, Y(q) + 15 * v, X(r) - 15 * u, Y(s) - 15 * v)
    for p in range(1, 6):
        for q in range(1, 5):
            if p + q <= 6 or (p, q) in ((5, 2), (4, 3), (3, 4)):
                size = 13
                w = 5
                again = math.gcd(p, q) > 1
                if again: f.raw(f'<g opacity=".45">')
                f.text(X(p), Y(q) - 3, str(p), size=size); f.text(X(p), Y(q) + 12, str(q), size=size)
                f.path(f"M{n1(X(p) - w)} {n1(Y(q))}H{n1(X(p) + w)}", "l")
                if again: f.raw("</g>")
    f.text(X(5) + 34, Y(1) + 5, "…"); f.text(X(1), Y(4) + 38, "⋮")

rows = [[Q(1)]]
for _ in range(3):
    rows.append([c for v in rows[-1] for c in (Q(v.numerator, v.numerator + v.denominator), Q(v.numerator + v.denominator, v.denominator))])
x = Q(1)
for v in [v for r in rows for v in r]:
    assert v == x
    x = 1 / (2 * math.floor(x) + 1 - x)

with Fig("tree", 330, 640) as f:
    pos = [[(320 + 600 * ((j + .5) / len(r) - .5), 34 + 84 * i) for j in range(len(r))] for i, r in enumerate(rows)]
    for i in range(3):
        for j, (a, b) in enumerate(pos[i]):
            for k in (0, 1):
                c, d = pos[i + 1][2 * j + k]
                f.line(a + (c - a) * .22, b + 24, c - (c - a) * .16, d - 24, "h")
    # The thread: along each row, and from its end to the beginning of the next one.
    for i, r in enumerate(pos):
        for (a, b), (c, d) in zip(r, r[1:]):
            f.path(f"M{n1(a + 17)} {n1(b)}H{n1(c - 17)}", "l", ' style="stroke:var(--moss);stroke-width:2.4"')
        if i < 3:
            (a, b), (c, d) = r[-1], pos[i + 1][0]
            m = (b + d) / 2 - 2
            f.path(f"M{n1(a + 17)} {n1(b)}C{n1(a + 60)} {n1(b)} {n1(a + 60)} {n1(m)} {n1(a)} {n1(m)}H{n1(c)}C{n1(c - 44)} {n1(m)} {n1(c - 44)} {n1(d)} {n1(c - 17)} {n1(d)}", "l", ' style="stroke:var(--moss);stroke-width:1.3" stroke-dasharray="2 5"')
    n = 1
    for r, q in zip(rows, pos):
        for v, (a, b) in zip(r, q):
            frac(f, a, b, v, 18); f.text(a, b + 33, str(n), size=11.5); n += 1

# If s leads from x to y, it leads from a child of x to the next child, and on to the left child of y.
with Fig("next", 126) as f:
    x, y = (76, 26), (180, 26)
    kids = [(46, 100), (106, 100), (150, 100), (210, 100)]
    for p, (a, b) in ((x, kids[:2]), (y, kids[2:])):
        for c in (a, b):
            f.line(p[0] + (c[0] - p[0]) * .15, p[1] + 10, c[0] - (c[0] - p[0]) * .12, c[1] - 10, "h")
    f.arrow(*x, *y, -10, cut=(12, 12)); f.arrow(*kids[0], *kids[1], 14, cut=(9, 9)); f.arrow(*kids[1], *kids[2], 11, cut=(8, 8))
    f.text(x[0], x[1] + 5, "_x_"); f.text(y[0], y[1] + 5, "_y_")
    for i, (a, b) in enumerate(kids):
        f.dot(a, b, "a" if i < 3 else "c", 4.2)


# ---------------------------------------------------------------- What is always larger?
reading("dev.set.match.missing-set.never-on-the-list")

ROWS = ["011010", "110100", "010011", "101101", "001110", "110001"]


def table(name, places):
    """Six rows, one marked place in each, and the row that disagrees at these places. No column twice."""
    assert sorted(places) == list(range(6))
    new = [""] * 6
    for r, j in zip(ROWS, places):
        new[j] = "10"[int(r[j])]
    assert all(r[j] != new[j] for r, j in zip(ROWS, places))
    with Fig(name, 194) as f:
        X, Y = lambda j: 58 + 28 * j, lambda i: 18 + 23 * i
        for i, (r, p) in enumerate(zip(ROWS, places)):
            f.box(X(p) - 11, Y(i) - 11, 22, 22, "wash", 6)
            for j, c in enumerate(r):
                f.text(X(j), Y(i) + 5, c, size=14)
        f.line(44, 152, 212, 152, "h")
        for j, c in enumerate(new):
            f.box(X(j) - 11, 162, 22, 22, "wash", 6); f.text(X(j), 178, c, size=14)


table("diagonal", range(6))
table("others", [2, 0, 3, 1, 5, 4])


# ---------------------------------------------------------------- How are two injections turned into a bijection?
reading("dev.set.match.two-parts.disc-and-square")

STRONG = ' style="stroke-width:2.6;stroke:var(--a)"'

with Fig("ladder", 136) as f:
    X = lambda n: 24 + 40 * n
    top, low = 34, 100
    for n in range(6):
        if n < 5:
            for (a, b, c, d), use in (((X(n), top, X(n + 1), low), n % 2 == 0), ((X(n), low, X(n + 1), top), n % 2 == 0)):
                l = math.hypot(c - a, d - b); u, v = (c - a) / l, (d - b) / l
                f.path(f"M{n1(a + 9 * u)} {n1(b + 9 * v)}L{n1(c - 9 * u)} {n1(d - 9 * v)}", "l" if use else "h", STRONG if use else "")
        f.dot(X(n), top, "a"); f.dot(X(n), low, "b")
        f.text(X(n), top - 14, str(n)); f.text(X(n), low + 24, str(n))

c = 1 / math.sqrt(2)


def square(f, x, y, h, k="l", more=""):
    f.path(f"M{n1(x - h)} {n1(y - h)}H{n1(x + h)}V{n1(y + h)}H{n1(x - h)}Z", k, more)


with Fig("inside", 200) as f:
    for i in range(9):
        r = 92 * c ** i
        square(f, 128, 100, r); f.raw(f'<circle class="l" cx="128" cy="100" r="{n1(r)}"/>')

with Fig("cut", 300, 640) as f:
    dark, light = ' style="fill:var(--canopy)"', ' style="fill:var(--moss-soft)"'
    R = 136
    circ = lambda x, r, k: f.raw(f'<circle cx="{x}" cy="150" r="{n1(r)}"{k}/>')
    for i in range(12):
        r = R * c ** i
        circ(160, r, dark); square(f, 160, 150, r * c, "", light)
    for i in range(12):
        r = R * c ** i
        square(f, 480, 150, r, "", light); circ(480, r, dark)

with Fig("frames", 180) as f:
    r = 82
    square(f, 128, 90, r, "wash"); f.raw(f'<circle cx="128" cy="90" r="{r}" style="fill:var(--air)"/>')
    square(f, 128, 90, r); f.raw(f'<circle class="l" cx="128" cy="90" r="{r}"/>')

with Fig("lines", 176) as f:
    X = [44, 128, 212]
    names = [("begins", "in _X_"), ("begins", "in _Y_"), ("has no", "beginning")]
    for k, x in enumerate(X):
        n = 5
        for i in range(n):
            y = 20 + 26 * i
            up = (i + k) % 2 == 0
            f.dot(x - 13 if up else x + 13, y, "a" if up else "b")
            if i < n - 1:
                a, b = (x - 13, x + 13) if up else (x + 13, x - 13)
                f.arrow(a, y, b, y + 26, 0, "l", cut=(7, 7))
        f.path(f"M{n1(x)} {20 + 26 * n - 16}V{20 + 26 * n - 6}", "h", ' stroke-dasharray="2 3"')
        if k == 2:
            f.path(f"M{n1(x)} 0V12", "h", ' stroke-dasharray="2 3"')
        f.text(x, 154, names[k][0], size=12); f.text(x, 169, names[k][1], size=12)

with Fig("third", 100) as f:
    X = lambda t: 24 + 208 * t
    for t in (0, 1):
        f.arrow(X(t), 26, X((1 + t) / 3), 74, 0, "h", cut=(7, 7))
    f.line(X(0), 26, X(1), 26); f.dot(X(0), 26, "a"); f.dot(X(1), 26, "a")
    f.line(X(0) + 5, 74, X(1) - 5, 74); ring(f, X(0), 74, 4.6, "l"); ring(f, X(1), 74, 4.6, "l")
    f.path(f"M{n1(X(1/3))} 74H{n1(X(2/3))}", "l", ' style="stroke-width:5;stroke:var(--b)"')
    f.text(X(0), 12, "0"); f.text(X(1), 12, "1"); f.text(X(1/3), 97, "⅓"); f.text(X(2/3), 97, "⅔")
