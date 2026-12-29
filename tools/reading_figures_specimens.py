"""Draw the figures of the readings on small groups and their figures. Positions are computed from the mathematics.

    python3 tools/reading_figures_specimens.py [name of a reading, or a part of it]
"""
import math

import drill_figures as df
from reading_figures_alternating import Fig, arc, place, reading


def shape(f, pts, k="l"):
    for p, q in zip(pts, pts[1:] + pts[:1]):
        f.line(*p, *q, k)


def mirror(f, p, q, more=8):
    """A dashed line through p and q, and a little beyond."""
    l = math.dist(p, q)
    dx, dy = more * (q[0] - p[0]) / l, more * (q[1] - p[1]) / l
    f.raw(f'<path class="l" stroke-dasharray="3 4" d="M{df.n1(p[0] - dx)} {df.n1(p[1] - dy)}L{df.n1(q[0] + dx)} {df.n1(q[1] + dy)}"/>')


if reading("dev.grp.portrait.corners-inside.only-the-table"):
    with Fig("mirrors", 130) as f:
        pts = [place(k, 3, 128, 78, 52) for k in range(3)]
        shape(f, pts, "h")
        for k, name in enumerate(("_r_", "_v_", "_w_")):
            mid = [(pts[k - 1][i] + pts[k - 2][i]) / 2 for i in (0, 1)]
            mirror(f, pts[k], mid)
            f.dot(*pts[k], "a")
            x, y = place(k, 3, 128, 78, 70)
            f.text(x, y + (10 if k == 0 else 5), name) if k else f.text(x + 16, y + 16, name)

    with Fig("rectangle", 118) as f:
        f.box(64, 30, 128, 64, "h", r=0)
        mirror(f, (128, 26), (128, 98)); mirror(f, (58, 62), (198, 62))
        f.dot(128, 62, "b")
        f.text(140, 55, "½", size=12)

if reading("dev.grp.zoo.dn-two-involutions.two-mirrors"):
    with Fig("twice", 128) as f:
        at = lambda a, r: (40 + r * math.cos(math.radians(a)), 112 - r * math.sin(math.radians(a)))
        for a, s in ((25, "_x_"), (62, "_y_")):
            f.line(40, 112, *at(a, 112)); f.text(*at(a, 122), s)
        # first the mirror at 25 degrees, then the one at 62
        first, second, third = 11, 2 * 25 - 11, 2 * 62 - (2 * 25 - 11)
        assert third - first == 2 * (62 - 25)
        for a, k in ((first, "a"), (second, "c"), (third, "b")):
            f.dot(*at(a, 84), k)
        for a, b in ((first, second), (second, third)):
            p, q = at(a, 84), at(b, 84)
            f.arrow(*p, *q, -8 if b - a < 40 else -14)

    with Fig("parallel", 92) as f:
        X = lambda k: 128 + 34 * k
        for k in range(-3, 4):
            f.dot(X(k), 48, "a" if k == 0 else "c"); f.text(X(k), 72, str(k).replace("-", "−"), size=12)
        for m in (0, .5):
            f.raw(f'<path class="l" d="M{df.n1(X(m))} 14V34"/>')
        f.text(X(0) - 8, 14, "0", "end", size=11); f.text(X(.5) + 6, 14, "½", "start", size=11)

if reading("dev.grp.zoo.d4-automorphisms.corners-and-sides"):
    corners = lambda cx, cy, r, a=math.pi / 4: [place(k, 4, cx, cy, r, a) for k in range(4)]
    axes = lambda f, cx, cy, r, which, a=0.0: [mirror(f, place(k, 8, cx, cy, r, a), place(k + 4, 8, cx, cy, r, a)) for k in which]
    with Fig("pairs", 104) as f:
        for cx, which, s in ((66, (1, 3), "_s_, _r_²_s_"), (190, (0, 2), "_rs_, _r_³_s_")):
            shape(f, corners(cx, 44, 42), "h")
            axes(f, cx, 44, 34, which)
            f.text(cx, 101, s, size=13)

    with Fig("eighth", 104) as f:
        for cx, a in ((66, 0.0), (190, math.pi / 4)):
            shape(f, corners(cx, 52, 40, math.pi / 4 + a), "h")
            axes(f, cx, 52, 38, (1, 3), a)
        f.arrow(108, 52, 146, 52, -8)
        f.text(127, 38, "_t_")

    with Fig("two", 116) as f:
        big = corners(128, 58, 66)
        shape(f, big, "h")
        mids = [((p[0] + q[0]) / 2, (p[1] + q[1]) / 2) for p, q in zip(big, big[1:] + big[:1])]
        shape(f, mids)
        for p in mids:
            f.dot(*p, "a")

if reading("dev.grp.portrait.visible-automorphisms.new-names"):
    with Fig("forced", 132) as f:
        for y, a, b, g in ((34, "_x_", "_g_(_x_)", "_g_"), (104, "_y_", "_α_(_g_)(_y_)", "_α_(_g_)")):
            f.dot(60, y, "a"); f.dot(196, y, "a" if y < 60 else "b")
            f.arrow(60, y, 196, y)
            f.text(128, y - 9 if y < 60 else y + 20, g)
            f.text(60, y - 14 if y < 60 else y + 22, a); f.text(196, y - 14 if y < 60 else y + 22, b)
        f.arrow(60, 34, 60, 104, k="h"); f.arrow(196, 34, 196, 104, k="h")
        f.text(48, 74, "_π_"); f.text(210, 74, "_π_")
