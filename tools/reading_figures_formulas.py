"""Draw the figures of the reading on formulas with logarithms and integrals. Positions are computed from the mathematics.

    python3 tools/reading_figures_formulas.py
"""
import cmath
import math

import drill_figures as df

DEV = "dev.fld.formula.solvable.home-again"
FOLDER = df.HERE.parents[2] / "library/developments" / DEV / "figures"
Fig = df.Fig
DASH = ' stroke-dasharray="3 4"'


def crosses():
    unit, cx, cy = 20, 122, 108
    at = lambda z: (cx + unit * complex(z).real, cy - unit * complex(z).imag)
    with Fig("crosses", 210) as f:
        for z, name, dx, dy in [(4, "4", 0, -28), (4j, "4_i_", 20, 5), (-4, "−4", -20, 5), (-4j, "−4_i_", 24, 5)]:
            x, y = at(z)
            f.path(f"M{x - 4} {y - 4}L{x + 4} {y + 4}M{x - 4} {y + 4}L{x + 4} {y - 4}")
            f.text(x + dx, y + dy, name)
        # Out to a circle round 4, once round it counterclockwise, and back. The two ways lie a little apart.
        gap = 0.35
        ring = [4 + cmath.exp(1j * (math.pi + gap + (2 * math.pi - 2 * gap) * i / 60)) for i in range(61)]
        f.path("M" + "L".join("{:.1f} {:.1f}".format(*at(z)) for z in [0, *ring, 0]), "h", ' fill="none"')
        (x, y), (u, v) = at(ring[33]), at(ring[37])
        f.arrow(x, y, u, v, 0, "h", (0, 0))
        f.dot(*at(0))
        f.text(cx - 13, cy + 5, "0")


def pieces():
    a, b = 46, 30
    heights = [0, a, a + b, b, 0]
    with Fig("pieces", 176) as f:
        x0, y0, w = 26, 122, 52
        at = [(x0 + w * i, y0 - h) for i, h in enumerate(heights)]
        f.path(f"M{x0 - 8} {y0}L{x0 + 4 * w + 8} {y0}", "l", DASH)
        for (x, y), (u, v) in zip(at, at[1:]):
            f.line(x, y, u, v, "h")
        for (x, y), s in zip(at, ["0", "_a_", "_a_ + _b_", "_b_", "0"]):
            f.dot(x, y)
            f.text(x, y - 11 if y < y0 else y + 20, s)
        for i, s in enumerate(["_α_", "_β_", "_α_ back", "_β_ back"]):
            f.text(x0 + w * (i + 0.5), y0 + 44, s, size=14)


def fan():
    with Fig("fan", 128) as f:
        p, q = (20, 96), (236, 96)
        for k in range(1, 9):
            s = 9 * k
            f.path(f"M{p[0]} {p[1]}L128 {96 - s}L{q[0]} {q[1]}", "h" if k == 5 else "l", ' fill="none"')
        f.dot(*p)
        f.dot(*q)
        f.text(p[0], p[1] + 22, "_P_")
        f.text(q[0], q[1] + 22, "_Q_")


if __name__ == "__main__":
    df.HERE = FOLDER
    crosses()
    pieces()
    fan()
