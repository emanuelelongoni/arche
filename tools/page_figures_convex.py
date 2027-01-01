"""Draw the figures of the pages on convex sets (library/pages) into library/drills/figures.

    python3 tools/page_figures_convex.py
"""
from drill_figures import Fig, n1

# x >= 4, y >= 5, x + y <= 8, and three more conditions that could be met.
with Fig("blame", 178) as f:
    at = lambda x, y: (18 + 27 * x, 170 - 20 * y)
    P = lambda *q: "M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (at(*r) for r in q)) + "Z"
    f.path(P((4, 5), (4, 4), (3, 5)), "wash")
    for p, q in (((0, 1), (8, 2)), ((0.4, 0), (1.4, 8)), ((2, 8), (8, 6))):
        f.line(*at(*p), *at(*q), "l")
    for p, q, m, d in (((4, 0), (4, 8), (4, 1), (1, 0)), ((0, 5), (8, 5), (6.6, 5), (0, 1.3)), ((0.4, 7.6), (7.6, 0.4), (6.4, 1.6), (-.75, -.75))):
        f.line(*at(*p), *at(*q), "h")
        f.arrow(*at(*m), *at(m[0] + d[0], m[1] + d[1]), 0, "h", (0, 0))

# A set of shades: a polygon with five corners, two mixtures on a segment, one paint that is not needed.
with Fig("paints", 160) as f:
    c = [(34, 118), (72, 30), (158, 22), (214, 78), (150, 142)]
    f.path("M" + "L".join(f"{x} {y}" for x, y in c) + "Z", "wash")
    f.path("M" + "L".join(f"{x} {y}" for x, y in c) + "Z", "l")
    p, q = c[1], c[4]
    f.line(*p, *q, "l")
    for t in (.3, .62):
        f.dot(p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]), "c", 4)
    f.dot(115, 26, "c", 4)
    for x, y in c:
        f.dot(x, y)
