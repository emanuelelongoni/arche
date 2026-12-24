"""Draw the figures of the reading on products. Positions are computed from the maps themselves.

    python3 tools/reading_figures_products.py
"""
import math

import drill_figures as df

df.HERE = df.HERE.parents[2] / "library/developments/dev.cat.products.comparison.known-by-arrows/figures"
Fig, n1 = df.Fig, df.n1


def table(f, count, rows, cols, x0, y0, w, h):
    for r in range(rows + 1):
        f.line(x0, y0 + r * h, x0 + cols * w, y0 + r * h, "h")
    for c in range(cols + 1):
        f.line(x0 + c * w, y0, x0 + c * w, y0 + rows * h, "h")
    for c in range(cols):
        f.text(x0 + (c + .5) * w, y0 - 8, str(c), size=11.5)
    for r in range(rows):
        f.text(x0 - 10, y0 + (r + .5) * h + 4, str(r), size=11.5)
    cells = {}
    for n in range(count):
        cells.setdefault((n % rows, n % cols), []).append(n)
    for (r, c), ns in cells.items():
        f.box(x0 + c * w + 3, y0 + r * h + 3, w - 6, h - 6, "wash", r=6)
        for i, n in enumerate(ns):
            f.text(x0 + (c + .5) * w, y0 + (r + .5) * h + 5 + (i - (len(ns) - 1) / 2) * 17, str(n))


with Fig("six", 122) as f:
    f.text(134, 12, "remainder by 3", size=11.5)
    table(f, 6, 2, 3, 62, 36, 48, 38)
    f.text(20, 78, "by 2", size=11.5)

with Fig("twelve", 134) as f:
    f.text(140, 12, "remainder by 6", size=11.5)
    table(f, 12, 2, 6, 50, 36, 33, 44)
    f.text(18, 84, "by 2", size=11.5)

# A point moving in the plane, with its two shadows at three moments.
with Fig("fly", 190) as f:
    X = lambda t: 62 + 150 * t
    Y = lambda t: 92 - 58 * math.sin(2 * math.pi * t * .9) * (1 - .25 * t)
    f.line(34, 164, 244, 164, "h"); f.line(34, 164, 34, 10, "h")
    f.path("M" + "L".join(f"{n1(X(i / 60))} {n1(Y(i / 60))}" for i in range(61)), "l")
    for t in (.12, .5, .86):
        f.line(X(t), Y(t), X(t), 164, "h"); f.line(X(t), Y(t), 34, Y(t), "h")
        f.dot(X(t), Y(t)); f.dot(X(t), 164, "b", 3.6); f.dot(34, Y(t), "b", 3.6)
    f.text(140, 184, "_a_(_s_)"); f.text(20, 96, "_b_(_s_)", size=11)

with Fig("cone", 168) as f:
    S, P, A, B = (128, 18), (128, 84), (42, 148), (214, 148)
    f.arrow(*S, *P, cut=(12, 13)); f.arrow(*P, *A, cut=(13, 13)); f.arrow(*P, *B, cut=(13, 13))
    f.arrow(*S, *A, cut=(13, 14), bend=26, k="h"); f.arrow(*S, *B, cut=(13, 14), bend=-26, k="h")
    for (x, y), s in ((S, "_S_"), (P, "_P_"), (A, "_X_"), (B, "_Y_")):
        f.text(x, y + 5, s, size=16)
    f.text(137, 56, "_u_", "start"); f.text(96, 134, "_p_"); f.text(160, 134, "_q_")
    f.text(56, 68, "_a_"); f.text(200, 68, "_b_")

# The numbers that divide 12 or 18; a line for each step by one prime.
with Fig("gcd", 214) as f:
    at = {n: (128 + 44 * (b - a), 192 - 50 * (a + b)) for a in range(3) for b in range(3) for n in [2 ** a * 3 ** b] if 12 % n == 0 or 18 % n == 0}
    for m in at:
        for n in at:
            if n in (2 * m, 3 * m):
                low = 6 % n == 0
                f.line(*at[m], *at[n], "l" if low else "h")
    for n, (x, y) in at.items():
        f.dot(x, y, "a" if n in (12, 18, 6) else "b", 5 if n in (12, 18, 6) else 4)
        f.text(x + (12 if x >= 128 else -12), y + 5, str(n), "start" if x >= 128 else "end")

with Fig("round", 146) as f:
    P, Q, R, A, B = (40, 24), (128, 24), (216, 24), (76, 124), (180, 124)
    f.arrow(*P, *Q, cut=(12, 12)); f.arrow(*Q, *R, cut=(12, 12))
    for s in (P, Q, R):
        f.arrow(*s, *A, cut=(14, 14), k="h"); f.arrow(*s, *B, cut=(14, 14), k="h")
    for (x, y), s in ((P, "_P_"), (Q, "_Q_"), (R, "_P_"), (A, "_X_"), (B, "_Y_")):
        f.text(x, y + 5, s, size=16)
    f.text(84, 17, "_f_"); f.text(172, 17, "_g_")
