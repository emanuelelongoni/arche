"""Draw the figures of the pages on averages over a group (library/pages) into library/drills/figures.

    python3 tools/page_figures_averaging.py
"""
import math

from drill_figures import Fig, n1

# The slanted mirror (x, y) -> (x + 2y, -y) with some points and their images.
with Fig("slanted", 200) as f:
    at = lambda p: (128 + 36 * p[0], 100 - 36 * p[1])
    s = lambda p: (p[0] + 2 * p[1], -p[1])
    f.path("M%s %sL%s %s" % tuple(map(n1, at((-3.4, 0)) + at((3.4, 0)))), "l", ' stroke-width="2.4"')
    f.path("M%s %sL%s %s" % tuple(map(n1, at((-2.5, 2.5)) + at((2.5, -2.5)))), "h", ' stroke-dasharray="5 4"')
    for p in ((-2.2, 1), (-1, 2), (.7, 1.1), (-2.6, 1.9)):
        q = s(p)
        assert s(q) == p or max(abs(a - b) for a, b in zip(s(q), p)) < 1e-9
        assert abs(p[1] + q[1]) < 1e-9
        f.arrow(*at(p), *at(q), cut=(6, 7))
        f.dot(*at(p)); f.dot(*at(q), "b", 5)

# A square plate with a hole that has the symmetry of the square, and the flow along a slanted direction.
with Fig("square-heat", 190) as f:
    cx, cy = 128, 95
    f.path(f"M{cx - 74} {cy - 74}h148v148h-148Z", "wash")
    f.path(f"M{cx - 74} {cy - 74}h148v148h-148Z", "l")
    hole = []
    for i in range(120):
        t = math.radians(3 * i)
        r = 25 + 9 * math.cos(4 * t)
        hole.append((cx + r * math.cos(t), cy + r * math.sin(t)))
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in hole) + "Z", "l")
    for sx in (-1, 1):
        for sy in (-1, 1):
            f.dot(cx + 48 * sx, cy + 48 * sy, "a", 7)
    for k in (-1, 0, 1):
        x, y = cx - 100 - 6 * k, cy + 26 + 24 * k
        f.arrow(x, y, x + 32, y - 13, cut=(0, 0))
        f.arrow(x + 190, y - 77, x + 222, y - 90, cut=(0, 0))
