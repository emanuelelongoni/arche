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

if reading("dev.grp.portrait.star-polygons.every-second-corner"):
    def trip(f, n, cx, cy, r, step, names=None):
        pts = [place(k, n, cx, cy, r) for k in range(n)]
        for k in range(n):
            f.line(*pts[k], *pts[(k + step) % n])
        for k, p in enumerate(pts):
            f.dot(*p, "a")
            if names:
                x, y = place(k, n, cx, cy, r + 14)
                f.text(x, y + 5, str(names[k]))

    with Fig("both", 124) as f:
        trip(f, 5, 66, 68, 44, 1, range(5)); trip(f, 5, 190, 68, 44, 2, range(5))
    with Fig("renamed", 134) as f:
        trip(f, 5, 128, 74, 50, 2, [next(x for x in range(5) if 2 * x % 5 == k) for k in range(5)])
    with Fig("eight", 116) as f:
        trip(f, 8, 66, 58, 48, 1); trip(f, 8, 190, 58, 48, 3)

if reading("dev.grp.portrait.quaternion-four-dimensions.follow-minus-one"):
    with Fig("rings", 150) as f:
        rings = {60: ("1", "_i_", "−1", "−_i_"), 196: ("_j_", "_k_", "−_j_", "−_k_")}
        at = {}
        for cx, names in rings.items():
            pts = [place(k, 4, cx, 72, 40) for k in range(4)]
            for k, p in enumerate(pts):
                at[names[k]] = p
                f.arrow(*p, *pts[(k + 1) % 4], 0, cut=(7, 7)); f.dot(*p, "a")
                x, y = place(k, 4, cx, 72, 54)
                f.text(x, y + 5, names[k], size=13)
        f.text(60, 77, "_i_"); f.text(196, 77, "_i_")
        f.arrow(66, 27, 190, 27, -14, k="h"); f.text(128, 14, "_j_")
    with Fig("angles", 140) as f:
        o = (128, 92)
        for (u, v), name, (dx, dy) in (((128, 22), "_jv_", (0, -7)), ((204, 104), "_v_", (12, 5)), ((74, 124), "_iv_", (-12, 7))):
            f.arrow(*o, u, v); f.text(u + dx, v + dy, name)
        f.arrow(*o, 176, 46, k="h"); f.text(190, 44, "_kv_?")
        f.dot(*o, "a")

if reading("dev.grp.portrait.reversed-half.one-question"):
    with Fig("zeta", 140) as f:
        cx, cy, r = 128, 70, 48
        f.raw(f'<circle class="h" cx="{cx}" cy="{cy}" r="{r}" fill="none"/>')
        for k, name in enumerate(("1", "_ζ_", "_ζ_²", "_ζ_³ = −1", "_ζ_⁴", "_ζ_⁵")):
            a = math.pi * k / 3
            x, y = cx + r * math.cos(a), cy - r * math.sin(a)
            f.dot(x, y, "a" if k in (1, 3) else "c")
            f.text(cx + (r + (38 if k == 3 else 15)) * math.cos(a), cy - (r + 15) * math.sin(a) + 5, name, size=13)
    with Fig("two", 142) as f:
        for cx, n, half in ((66, 6, 0), (190, 6, 3)):
            out, inn = ([place(k, n, cx, 62, r) for k in range(n)] for r in (56, 24))
            for p in out: f.dot(*p, "c")
            for p in inn: f.dot(*p, "c")
            way = [out[0], inn[0], out[half]] + ([inn[(-half) % n], out[0]] if half else [])
            for i, (p, q) in enumerate(zip(way, way[1:])):
                f.arrow(*p, *q, 9 if not half else 0 if i % 2 == 0 else -14, cut=(5, 6))
            f.dot(*out[0], "a")
            f.text(cx, 139, "_b_² = _e_" if not half else "_b_⁴ = _e_", size=13)

if reading("dev.grp.zoo.dn-two-involutions.two-mirrors"):
    # for the page of the definition
    with Fig("lid", 104) as f:
        for row, side in enumerate((1, -1)):
            for k in range(6):
                cx, cy, r = 24 + 41.6 * k, 28 + 48 * row, 17
                shape(f, [place(i, 6, cx, cy, r) for i in range(6)], "h")
                a = 2 * math.pi * k / 6
                p, q = place(0, 1, cx, cy, r, a), place(0, 1, cx, cy, r * .62, a + side * .75)
                f.line(cx, cy, *p); f.line(*p, *q); f.dot(cx, cy, "a")
    with Fig("mirrors", 130) as f:
        c = (128, 66)
        for a in (0, math.pi / 3):
            mirror(f, place(0, 1, *c, 50, a), place(0, 1, *c, 50, a + math.pi))
        way = [place(0, 1, *c, 46, t) for t in (-.35, .35, 2 * math.pi / 3 - .35)]
        f.arrow(*way[0], *way[1], -4); f.arrow(*way[1], *way[2], -8)
        for p, k in zip(way, "aca"): f.dot(*p, k)
