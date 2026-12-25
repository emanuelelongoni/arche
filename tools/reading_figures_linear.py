"""Draw the figures of the readings on linear algebra. Positions are computed from the mathematics.

    python3 tools/reading_figures_linear.py [name of a reading, or a part of it]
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


def good(x, y, n, mod=None):
    """The first n terms of the list in which each term is the sum of the two before."""
    a = [x, y]
    while len(a) < n:
        a.append(a[-1] + a[-2] if mod is None else (a[-1] + a[-2]) % mod)
    return a


if reading("dev.lin.spaces.laws.adding-and-scaling"):
    # The list 1, 2, 3, 5, ... as 1E + 2F, each term a bar of two parts.
    with Fig("stack", 176) as f:
        E, F, S = good(1, 0, 8), good(0, 2, 8), good(1, 2, 8)
        h, y0 = 3.9, 150
        for i, (a, b, c) in enumerate(zip(E, F, S)):
            assert a + b == c
            x = 22 + 27 * i
            if a:
                f.raw(f'<rect class="a" x="{x}" y="{n1(y0 - a * h)}" width="17" height="{n1(a * h)}"/>')
            if b:
                f.raw(f'<rect class="b" x="{x}" y="{n1(y0 - c * h)}" width="17" height="{n1(b * h)}"/>')
            f.text(x + 8.5, y0 + 17, str(c))
        f.line(14, y0, 240, y0, "h")

    # Four parts of the plane: a line through 0, a line beside 0, a quarter, two lines.
    with Fig("four", 218) as f:
        for k, (cx, cy) in enumerate(((66, 50), (190, 50), (66, 158), (190, 158))):
            f.line(cx - 46, cy, cx + 46, cy, "h"); f.line(cx, cy - 42, cx, cy + 42, "h")
            if k == 0:
                f.line(cx - 44, cy + 22, cx + 44, cy - 22, "l")
            if k == 1:
                f.line(cx - 44, cy + 6, cx + 44, cy - 38, "l")
            if k == 2:
                f.box(cx, cy - 42, 46, 42, "wash", r=0); f.line(cx, cy, cx + 46, cy); f.line(cx, cy - 42, cx, cy)
            if k == 3:
                f.line(cx - 46, cy, cx + 46, cy); f.line(cx, cy - 42, cx, cy + 42)
            f.dot(cx, cy, "a" if k != 1 else "c", 3.6)
            f.text(cx - 44, cy - 32, str(k + 1), size=12)

    # v -> v + v among the four hours, and among the four pairs.
    with Fig("doubles", 150) as f:
        at = {0: (62, 42), 1: (102, 82), 2: (62, 122), 3: (22, 82)}
        for v, (x, y) in at.items():
            w = 2 * v % 4
            f.loop(x, y - 7) if w == v else f.arrow(x, y, *at[w], cut=(12, 12))
            f.text(x, y + 5, str(v))
        at = {(0, 0): (192, 50), (1, 0): (148, 118), (0, 1): (192, 128), (1, 1): (236, 118)}
        for v, (x, y) in at.items():
            w = tuple(2 * i % 2 for i in v)
            f.loop(x, y - 7) if w == v else f.arrow(x, y, *at[w], cut=(12, 13))
            f.text(x, y + 5, f"{v[0]}, {v[1]}")

    # Real multiples of 1 + i/2, and the plane of all complex multiples.
    with Fig("halo", 150) as f:
        ox, oy, u = 118, 84, 44
        f.box(12, 8, 232, 134, "wash", r=14)
        f.line(16, oy, 240, oy, "h"); f.line(ox, 12, ox, 138, "h")
        P = lambda z: (ox + u * z.real, oy - u * z.imag)
        z = 1 + .5j
        f.line(*P(-2.2 * z), *P(2.6 * z), "l")
        for r in (-2, -1, 0, 1, 2):
            f.dot(*P(r * z), "a", 3.6)
        x, y = P(z); f.text(x + 4, y + 17, "1 + ½_i_", "start", 12)
        x, y = P(1j * z); f.dot(x, y, "b", 4); f.text(x - 8, y - 3, "_i_ times it", "end", 12)

    # The powers of 8 among the remainders by 11, on a circle.
    with Fig("round", 208) as f:
        p = [pow(8, k, 11) for k in range(10)]
        assert pow(8, 10, 11) == 1 and len(set(p)) == 10 and all((p[k] + p[(k + 1) % 10]) % 11 == p[(k + 2) % 10] for k in range(10))
        P = lambda k: (128 + 78 * math.sin(math.pi * k / 5), 106 - 78 * math.cos(math.pi * k / 5))
        for k in range(10):
            f.arrow(*P(k), *P(k + 1), bend=-6, k="h", cut=(13, 13))
            f.text(P(k)[0], P(k)[1] + 5, str(p[k]))
        f.text(128, 111, "times 8", size=12)
