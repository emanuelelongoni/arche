"""Draw the figures of the readings on the cycles of a permutation. Positions are computed from the mathematics.

    python3 tools/reading_figures_cycles.py [name of a reading, or a part of it]
"""
import math
import sys

import drill_figures as df

DEVS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


def cycles(perm):
    """The cycles of a permutation of 0, ..., n-1, given as a list, fixed points included."""
    seen, out = set(), []
    for i in range(len(perm)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                seen.add(j); c.append(j); j = perm[j]
            out.append(c)
    return out


def shuffle(n):
    """The perfect shuffle of n cards that keeps the top card on top: place i goes to shuffle(n)[i]."""
    return [2 * i if i < n // 2 else 2 * i - (n - 1) for i in range(n)]


def place(k, n, cx, cy, r, start=0.0):
    """Place k of n on a circle, clockwise, beginning at the top."""
    a = 2 * math.pi * k / n + start
    return cx + r * math.sin(a), cy - r * math.cos(a)


def ring(f, names, cx, cy, r, kind="a", step=1, start=0.0, off=15, size=None, bend=None, label=True):
    """Points on a circle, each with an arrow to the one `step` places on; the names stand outside."""
    n = len(names)
    pts = [place(k, n, cx, cy, r, start) for k in range(n)]
    for k in range(n):
        q = pts[(k + step) % n]
        gap = 8 if r > 24 else 7
        f.arrow(*pts[k], *q, bend if bend is not None else -2 * (r - r * math.cos(math.pi / n)), cut=(gap, gap))
    for k, p in enumerate(pts):
        f.dot(*p, kind if isinstance(kind, str) else kind[k])
        if label:
            x, y = place(k, n, cx, cy, r + off, start)
            f.text(x, y + 5, str(names[k]), size=size)
    return pts


if reading("dev.grp.permutations.cycle-decomposition.eight-shuffles"):
    s8 = shuffle(8)
    assert cycles(s8) == [[0], [1, 2, 4], [3, 6, 5], [7]]

    with Fig("deck", 226) as f:
        y = lambda i: 24 + 27 * i
        for i in range(8):
            k = "a" if i < 4 else "c"
            f.path(f"M80 {y(i)}C128 {y(i)} 128 {y(s8[i])} 176 {y(s8[i])}", "l" if i < 4 else "h")
        for i in range(8):
            f.dot(76, y(i), "a" if i < 4 else "c"); f.dot(180, y(s8[i]), "a" if i < 4 else "c")
            f.text(58, y(i) + 5, str(i)); f.text(198, y(i) + 5, str(i))

    with Fig("eight", 128) as f:
        for c, cx in (([1, 2, 4], 50), ([3, 6, 5], 174)):
            assert all(s8[c[k]] == c[(k + 1) % 3] for k in range(3))
            ring(f, c, cx, 70, 30, "a")
        for x, name in ((112, 0), (236, 7)):
            f.dot(x, 78, "c"); f.loop(x, 78); f.text(x, 100, str(name))

    with Fig("tail", 112) as f:
        x = (24, 70, 122, 186, 186)
        P = [(28, 60), (74, 60), (124, 60), (172, 28), (216, 60), (172, 92)]
        for i in range(5):
            f.arrow(*P[i], *P[i + 1], -6 if i >= 2 else 0)
        f.arrow(*P[5], *P[2], -6, k="x")
        for i, p in enumerate(P):
            f.dot(*p, "b" if i == 2 else "a")
        f.text(28, 84, "_x_"); f.text(74, 84, "_σ_(_x_)")

    with Fig("together", 92) as f:
        X = lambda k: 62 + 29 * k
        for k in range(7):
            f.text(X(k), 86, str(k))
            for j, l in enumerate((2, 3)):
                f.dot(X(k), 22 + 34 * j, "a" if k % l == 0 else "c")
        f.text(26, 27, "(1 2)", size=13); f.text(26, 61, "(3 4 5)", size=13)
        f.path("M48 22H50M48 56H50", "h")

    with Fig("six", 118) as f:
        ring(f, list(range(1, 7)), 62, 60, 34)
        pts = [place(k, 6, 192, 60, 34) for k in range(6)]
        for k in range(6):
            f.arrow(*pts[k], *pts[(k + 2) % 6], 0, k="l" if k % 2 == 0 else "h", cut=(8, 8))
        for k, p in enumerate(pts):
            f.dot(*p, "a" if k % 2 == 0 else "c")
            x, y = place(k, 6, 192, 60, 49)
            f.text(x, y + 5, str(k + 1))

    with Fig("ring", 188) as f:
        s52 = shuffle(52)
        c = cycles(s52)[1]
        assert c == [1, 2, 4, 8, 16, 32, 13, 26] and all(s52[j] == 2 * j % 51 for j in c)
        ring(f, c, 128, 94, 58, off=19)
