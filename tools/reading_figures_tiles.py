"""Draw the figures of the reading on Carleson's theorem and tiles. Positions are computed from the mathematics.

    python3 tools/reading_figures_tiles.py
"""
import math

import drill_figures as df

df.HERE = df.HERE.parents[2] / "library/developments/dev.ana.fourier.tiles.cuts-that-move/figures"
df.HERE.mkdir(parents=True, exist_ok=True)
Fig, n1 = df.Fig, df.n1


def frame(f, x, y, w, h, k="l", more=""):
    f.raw(f'<rect class="{k}" x="{n1(x)}" y="{n1(y)}" width="{n1(w)}" height="{n1(h)}" rx="3"{more}/>')


def pieces(n):
    """The blocks of the numbers below n: lengths that are different powers of two, the longest first."""
    out, at = [], 0
    for j in reversed(range(n.bit_length())):
        if n >> j & 1:
            assert at % 2**j == 0
            out.append((at, 2**j))
            at += 2**j
    assert at == n
    return out


# The frequencies below 13. Under each piece the dyadic interval whose lower half it is.
with Fig("cut", 132) as f:
    X = lambda v: 8 + 15 * v
    for i in range(17):
        f.line(X(i), 26, X(i), 32, "h")
    f.line(X(0), 32, X(16), 32, "h")
    for row, (at, long) in enumerate(pieces(13)):
        y = 44 + 24 * row
        assert at + long <= 13 < at + 2 * long
        f.box(X(at), y, X(long) - 8, 16, "wash", 3)
        frame(f, X(at), y, X(2 * long) - 8, 16)
    f.path(f"M{n1(X(13))} 20V118", "x")
    f.text(X(13), 14, "13")
    f.text(X(0), 20, "0", "start")

# Four tiles of the area 1: time to the right, frequency upwards.
with Fig("shapes", 172) as f:
    at = 12
    for k in range(4):
        w, h = 100 / 2**k, 16 * 2**k
        frame(f, at, 146 - h, w, h)
        f.box(at, 146 - h / 2, w, h / 2, "wash", 2)
        at += w + 14
    f.text(244, 166, "time", "end")
    f.text(12, 20, "frequency", "start")

# Two tiles that meet, in units of 24 for the time and 16 for the frequency: 8 x 1 and 1 x 8.
with Fig("meet", 150) as f:
    X, Y = (lambda t: 16 + 24 * t), (lambda w: 140 - 16 * w)
    f.box(X(0), Y(3), X(8) - X(0), 16, "wash", 2)
    frame(f, X(0), Y(3), X(8) - X(0), 16)
    frame(f, X(2), Y(8), 24, 128)
    f.text(X(8) - 6, Y(3) - 6, "_u_")
    f.text(X(3) + 12, Y(7), "_s_")

# A tree: 8 units of time, 8 of frequency, tiles of the area 8 that all have the pitch p in their upper halves.
with Fig("tree", 262, 720) as f:
    X, Y = (lambda t: 40 + 80 * t), (lambda w: 236 - 26 * w)
    p = 7.7
    kinds = [(high, 8 // high, p // high * high, places) for high, places in ((8, (0, 3, 5, 6)), (4, (1, 3)), (2, (0,)))]
    for high, long, low, places in kinds:
        assert low + high / 2 <= p < low + high
        for i in places:
            f.box(X(i * long) + 2, Y(low + high / 2), 80 * long - 4, 13 * high, "wash", 2)
    for high, long, low, places in kinds:
        for i in places:
            frame(f, X(i * long) + 2, Y(low + high), 80 * long - 4, 26 * high)
    frame(f, X(0) - 3, Y(8) - 3, 646, 32, "l", ' style="stroke-width:2.6"')
    f.path(f"M{n1(X(0) - 18)} {n1(Y(p))}H{n1(X(8) + 18)}", "x")
    f.text(X(8), 256, "time", "end")
    f.text(X(0), 256, "frequency upwards", "start")

# The bounds of the layers for |E| = 1/64.
with Fig("layers", 150) as f:
    f.line(8, 122, 248, 122, "h")
    top = lambda n: min(2.0**n / 64, 2.0**-n)
    assert max(range(-1, 8), key=top) == 3 and math.isclose(top(3), 1 / 8)
    for n in range(-1, 8):
        x = 16 + 26 * (n + 1)
        h = 800 * top(n)
        f.box(x, 122 - h, 18, h, "wash" if n != 3 else "b", 1.5)
        f.text(x + 9, 140, str(n).replace("-", "−"))
