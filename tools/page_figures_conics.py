"""Draw the figures of the pages on conics (library/pages) into library/drills/figures.

    python3 tools/page_figures_conics.py
"""
import math

from drill_figures import Fig, n1

MOSS = ' style="stroke:var(--moss);stroke-width:2.2"'


def curve(f, at, ps, k="l", more="", closed=False):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in map(at, ps)) + ("Z" if closed else ""), k, more)


# Two listeners 2 apart and the curve on which the bang is 1 nearer to the right one.
with Fig("bang", 196) as f:
    at = lambda p: (104 + 62 * p[0], 98 - 62 * p[1])
    branch = [(math.sqrt((1 + 4 * y * y / 3) / 4), y) for y in [i / 20 for i in range(-29, 30)]]
    for p in branch:
        assert abs(math.dist(p, (-1, 0)) - math.dist(p, (1, 0)) - 1) < 1e-9
    curve(f, at, branch, "l", ' stroke-width="2.4"')
    curve(f, at, [(-1.5, 0), (2.3, 0)], "h", ' stroke-dasharray="4 4"')
    P = branch[49]
    curve(f, at, [(-1, 0), P, (1, 0)], "l", ' stroke-width="1"')
    f.dot(*at(P), "b", 5.4); f.dot(*at((1, 0))); f.dot(*at((-1, 0)))
    f.text(at((1, 0))[0] + 14, at((1, 0))[1] + 20, "you"); f.text(at((-1, 0))[0], at((-1, 0))[1] + 20, "friend")

# Five places of a comet, and the conic with the focus at the sun.
with Fig("comet", 150) as f:
    e, p = .8, 34
    r = lambda t: p / (1 - e * math.cos(t))
    at = lambda q: (38 + q[0], 78 - q[1])
    spot = lambda d: (r(math.radians(d)) * math.cos(math.radians(d)), r(math.radians(d)) * math.sin(math.radians(d)))
    curve(f, at, [spot(4 * i) for i in range(90)], "l", ' stroke-dasharray="4 4"', True)
    for d in (38, 62, 100, 160, 232):
        f.dot(*at(spot(d)))
    f.dot(*at(spot(318)), "c", 5); f.dot(*at((0, 0)), "b", 7)

# A hexagon in a circle: two pairs of parallels are drawn, and the third comes by itself.
with Fig("parallels", 214) as f:
    a, b, c, d = 160, 98, 40, 352
    e = a + b - d; g = b + c - e
    assert (g + a - c - d) % 360 == 0
    at = lambda t: (128 + 96 * math.cos(math.radians(t)), 106 - 96 * math.sin(math.radians(t)))
    f.path("M224 106A96 96 0 1 0 32 106A96 96 0 1 0 224 106Z", "h")
    for s, t, more in ((a, b, ' stroke-width="2"'), (d, e, ' stroke-width="2"'), (b, c, MOSS), (e, g, MOSS), (c, d, ' stroke-dasharray="5 4" stroke-width="1.6"'), (g, a, ' stroke-dasharray="5 4" stroke-width="1.6"')):
        f.path("M%s %sL%s %s" % tuple(map(n1, at(s) + at(t))), "l", more)
    for t, name in zip((a, b, c, d, e, g), "ABCDEF"):
        x, y = at(t); f.dot(x, y)
        f.text(128 + 1.13 * (x - 128), 106 + 1.09 * (y - 106) + 5, f"_{name}_")
