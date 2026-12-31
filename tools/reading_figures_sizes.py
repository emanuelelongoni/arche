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
