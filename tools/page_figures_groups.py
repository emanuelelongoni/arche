"""Draw the figures of the pages on groups (library/pages) into library/drills/figures.

    python3 tools/page_figures_groups.py

Positions that state something are computed from the mathematics, as in tools/drill_figures.py.
"""
import math

from drill_figures import Fig


def square(f, x, y, r, k="l"):
    f.path(f"M{x - r} {y - r}H{x + r}V{y + r}H{x - r}Z", k)


DASH = ' stroke-dasharray="4 5"'

# ---- normal subgroup ----
with Fig("seats", 210) as f:
    X, Y = 112, 88
    square(f, X, Y, 72, "h")
    f.box(X - 32, Y - 32, 64, 64, r=3)
    f.line(X, Y - 54, X, Y + 54)
    f.path(f"M{X - 54} {Y}H{X + 54}", "l", DASH)
    f.dot(X, Y + 90, "a", 7)
    f.dot(X + 90, Y, "b", 7)
    f.text(X, Y + 116, "I")
    f.text(X + 112, Y + 5, "you")

with Fig("beads", 150) as f:
    xs, top, bottom = [28 + 40 * i for i in range(6)], 38, 104
    f.box(xs[3] - 18, bottom - 18, 2 * 40 + 36, 36, r=18)
    for i in range(3):                       # a_i goes to place i, n_i to place 3 + i
        f.line(xs[2 * i], top + 9, xs[i], bottom - 9, "h")
        f.line(xs[2 * i + 1], top + 9, xs[3 + i], bottom - 9, "h")
    for i in range(3):
        for y, a, n in ((top, 2 * i, 2 * i + 1), (bottom, i, 3 + i)):
            f.dot(xs[a], y, "c", 6)
            f.dot(xs[n], y, "a", 6)
        f.text(xs[2 * i], top - 14, "_" + "abc"[i] + "_")
        f.text(xs[i], bottom + 34, "_" + "abc"[i] + "_")
    f.text(xs[4], bottom + 34, "in _N_")

with Fig("onlyinside", 140) as f:
    f.box(8, 8, 240, 124, "l", 22)
    f.box(20, 20, 150, 76, "wash", 18)
    f.box(32, 32, 64, 52, "l", 16)
    for x, k in ((50, "a"), (78, "a"), (116, "b"), (146, "b"), (192, "c"), (222, "c")):
        f.dot(x, 50, k, 5)
    for x in (192, 222):
        f.dot(x, 82, "c", 5)
    f.text(64, 76, "_K_")
    f.text(131, 76, "_V_")
    f.text(207, 118, "all eight", size=12)

with Fig("eightmoves", 176) as f:
    R, xs = 17, [32, 96, 160, 224]
    for i, x in enumerate(xs):                       # a quarter turn moves the marked corner on
        y, a = 40, math.pi * (-.75 + i / 2)
        square(f, x, y, R)
        f.dot(x + 10 * math.sqrt(2) * math.cos(a), y + 10 * math.sqrt(2) * math.sin(a), "a", 3.6)
        f.text(x, y + 38, ("_e_", "quarter", "half", "quarter")[i], size=12)
    for i in (0, 1):
        f.box(4 + 128 * i, 104, 120, 62, r=18)
    for x, (dx, dy) in zip(xs, ((0, 1), (1, 0), (1, 1), (1, -1))):
        square(f, x, 135, R)
        f.path(f"M{x - 25 * dx} {135 - 25 * dy}L{x + 25 * dx} {135 + 25 * dy}", "l", DASH)
