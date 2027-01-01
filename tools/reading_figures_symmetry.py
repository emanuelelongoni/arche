"""Draw the figures of the reading on choices that cannot be made.

    python3 tools/reading_figures_symmetry.py
"""
import math

import drill_figures as df

FOLDER = df.HERE.parents[2] / "library/developments/dev.set.choice.symmetry.finitely-many-names/figures"
Fig = df.Fig


def head(f, x, y, dx, dy, k="h"):
    d = math.hypot(dx, dy)
    a, b = dx / d, dy / d
    f.path(f"M{df.n1(x - 6 * a - 4 * b)} {df.n1(y - 6 * b + 4 * a)}L{df.n1(x)} {df.n1(y)}L{df.n1(x - 6 * a + 4 * b)} {df.n1(y - 6 * b - 4 * a)}", k)


def swap():
    """Five pairs, one above the other in each column. The set holds both, one, one, none, both."""
    held = [(1, 1), (1, 0), (0, 1), (0, 0), (1, 1)]
    xs, (up, low) = [28 + 50 * i for i in range(5)], (40, 88)
    with Fig("swap", 128) as f:
        for i, (x, pair) in enumerate(zip(xs, held)):
            f.box(x - 14, up - 16, 28, low - up + 32, r=14)
            for y, on in zip((up, low), pair):
                f.dot(x, y, "a" if on else "c", 6.5)
            f.text(x, 122, str(i))
        x = xs[2]
        for side in (1, -1):
            f.path(f"M{x + side * 9} {up + 5}Q{x + side * 24} {(up + low) / 2} {x + side * 9} {low - 5}", "h", ' fill="none"')
        head(f, x + 9, low - 5, -6, 10)
        head(f, x - 9, up + 5, 6, -10)


def piece():
    """A row of digits, of which a condition knows five. Another one is changed."""
    known = {0: 1, 1: 0, 2: 0, 4: 1, 5: 1}
    with Fig("piece", 92) as f:
        for i in range(9):
            x = 22 + 25 * i
            f.box(x - 10, 26, 20, 28, "wash" if i in known else "none", 6)
            f.text(x, 45, str(known.get(i, "·")))
            f.text(x, 72, str(i), size=11)
        x = 22 + 25 * 7
        f.path(f"M{x} 8V22", "h")
        head(f, x, 22, 0, 1)
        f.text(246, 45, "…")


def three():
    """Three sets of three: what the swaps that keep the set do to its elements."""
    w, h = 720, 190
    with Fig("three", h, w) as f:
        for c, (cx, moved) in enumerate([(120, (0, 1)), (360, (1, 2)), (600, ())]):
            f.box(cx - 100, 24, 200, 130, r=40)
            pts = [(cx - 55, 112), (cx, 58), (cx + 55, 112)]
            for i, (x, y) in enumerate(pts):
                f.dot(x, y, "b" if i in moved else "a", 10)
            if moved:
                (x, y), (u, v) = (pts[i] for i in moved)
                f.arrow(x, y, u, v, -16, "l", (17, 17), 6)
                f.arrow(u, v, x, y, -16, "l", (17, 17), 6)
            f.text(cx, 180, ["one stays", "one stays", "all three stay"][c], size=17)


if __name__ == "__main__":
    FOLDER.mkdir(parents=True, exist_ok=True)
    df.HERE = FOLDER
    swap(); piece(); three()
