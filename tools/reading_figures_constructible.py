#!/usr/bin/env python3
"""Draw the figures of the readings on ruler and compass into library/developments/<id>/figures/.

    python3 tools/reading_figures_constructible.py [reading name ...]

Every position that states something is computed, in the style of tools/reading_figures_fields.py.
"""
import math
import sys

from reading_figures_fields import arrow, circle, dot, path, save, text


def view(ox, oy, u):
    return lambda x, y: (ox + u * x, oy - u * y)


def thick(*points):
    return path("l", *points).replace('fill="none"', 'fill="none" style="stroke-width:2.2"')


def meet(a, b, c, d):
    r, s = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1])
    t = ((c[0] - a[0]) * s[1] - (c[1] - a[1]) * s[0]) / (r[0] * s[1] - r[1] * s[0])
    return a[0] + t * r[0], a[1] + t * r[1]


def what_a_stroke_solves():
    me = "dev.fld.draw.criterion.what-a-stroke-solves"
    at = view(104, 104, 52)
    root = (1 + math.sqrt(5)) / 2
    r = math.hypot(1, 2) / 2 * 52
    out = [path("h", (8, 104), (248, 104)), path("h", (104, 12), (104, 178)), circle(*at(0.5, 0), r, "l"), path("h", at(0, 1), at(1, -1), dashed=True),
           dot("c", *at(0, 1)), dot("c", *at(1, -1)), dot("a", *at(root, 0)), dot("a", *at(1 - root, 0)),
           text(at(0, 1)[0] - 24, at(0, 1)[1] - 6, "(0, 1)"), text(at(1, -1)[0] + 30, at(1, -1)[1] + 12, "(1, −1)"),
           text(at(root, 0)[0] + 26, 98, "1.618"), text(at(1 - root, 0)[0] - 28, 98, "−0.618")]
    save(me, "carlyle", 190, out)

    a, b = 1.6, 1.5
    at = view(34, 190, 62)
    out = [path("h", (10, 190), (246, 190)), path("h", (34, 210), (34, 14)), path("l", at(1, 0), at(0, b)), path("l", at(a, 0), at(0, a * b)),
           dot("c", *at(1, 0)), dot("c", *at(0, b)), dot("c", *at(a, 0)), dot("a", *at(0, a * b)),
           text(at(1, 0)[0], 210, "1"), text(at(a, 0)[0], 210, "a", "i"), text(18, at(0, b)[1] + 5, "b", "i"), text(18, at(0, a * b)[1] + 5, "ab", "i")]
    save(me, "products", 218, out)

    # Circles with centres 0 and 3.2 and radii 2 and 1.9: they meet on x = m.
    c, r, s = 3.0, 2.0, 1.7
    m = (c * c + r * r - s * s) / (2 * c)
    h = math.sqrt(r * r - m * m)
    at = view(82, 96, 36)
    out = [circle(*at(0, 0), 36 * r, "l"), circle(*at(c, 0), 36 * s, "l"), path("l", at(m, 2.5), at(m, -2.5), dashed=True), dot("a", *at(m, h)), dot("a", *at(m, -h)), dot("c", *at(0, 0), 3.5), dot("c", *at(c, 0), 3.5)]
    save(me, "radical", 192, out)


def out_of_reach():
    me = "dev.fld.draw.required.out-of-reach"
    out = []
    y = lambda d: 176 - 48 * math.log2(d)
    for d in (1, 2, 4, 8):
        out += [path("l", (30, y(d)), (150, y(d))), text(16, y(d) + 5, d)]
        if d < 8:
            out += [arrow(90, y(d), 90, y(2 * d), 5), text(108, (y(d) + y(2 * d)) / 2 + 5, "·2")]
    out += [path("h", (176, y(3)), (232, y(3)), dashed=True), dot("b", 204, y(3)), text(204, y(3) - 12, "degree 3")]
    save(me, "stairs", 190, out)


def two_ladders():
    me = "dev.fld.reach.quartic-test.two-ladders"
    big, w = 2.735723, math.sqrt(9 - 2.735723 ** 2)
    small = math.sqrt(4 - w * w)
    at = view(128 - 56 * w / 2 - 6, 186, 56)
    x = w / big  # the long ladder has the height 1 here
    out = [path("l", at(-0.35, 0), at(w + 0.35, 0)), path("l", at(0, 0), at(0, 3.05)), path("l", at(w, 0), at(w, 3.05)),
           thick( at(0, 0), at(w, big)), thick( at(w, 0), at(0, small)), path("h", at(x, 0), at(x, 1), dashed=True), dot("a", *at(x, 1)),
           dot("c", *at(w, big), 3.5), dot("c", *at(0, small), 3.5),
           text(at(w, big)[0] + 14, at(w, big)[1] + 5, "A", "i"), text(at(0, small)[0] - 13, at(0, small)[1] + 5, "B", "i"),
           text(at(x, 0)[0] + 10, at(x, 0.42)[1] + 5, "1"), text(at(w * .72, big * .72)[0] - 13, at(0, big * .72)[1], "3"), text(at(w * .3, 0)[0], at(0, small * .7)[1] - 7, "2"), text(at(w / 2, 0)[0], 206, "?")]
    save(me, "ladders", 212, out)

    out = []
    for k, pairs in enumerate((((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))):
        x0 = 20 + 82 * k
        p = [(x0, 24), (x0 + 50, 24), (x0, 74), (x0 + 50, 74)]
        for a, b in pairs:
            out.append(thick( p[a], p[b]))
        for i, (x, y) in enumerate(p):
            out += [dot("a", x, y, 4.5), text(x + (-2 if i % 2 == 0 else 2), y - 10 if i < 2 else y + 20, i + 1)]
    save(me, "pairs", 100, out)

    out = []
    for x, name, floors in ((66, "√2", ((8, 24), (4, 88), (2, 152))), (190, "A", ((24, 24), (6, 152)))):
        for (n, y), (m, z) in zip(floors, floors[1:]):
            out.append(path("l", (x, y + 14), (x, z - 14)))
        out += [text(x, y + 5, n) for n, y in floors]
    out += [text(66, 190, '<tspan dy="-7" font-size="11">4</tspan><tspan dy="7">√2</tspan>'), text(190, 190, "A", "i"), text(226, 93, "nothing")]
    save(me, "lattice", 200, out)


def on(cx, cy, r, k, n):
    t = math.tau * k / n
    return cx + r * math.cos(t), cy - r * math.sin(t)


def corners():
    me = "dev.geo.constructions.seventeen.which-corners-belong-together"
    at = lambda k, r=88: on(128, 116, r, k, 17)
    way = [pow(3, i, 17) for i in range(16)]
    out = [path("l", *(at(k) for k in way))]
    out += [dot("a" if k in way[:6] else "c", *at(k), 4.5) for k in range(1, 17)] + [dot("b", *at(0), 4.5)]
    out += [text(at(k, 104)[0], at(k, 104)[1] + 5, k) for k in range(17)]
    save(me, "jump", 234, out)

    out = []
    rows = [[[1, 4, 2, 8, 3, 5, 6, 7]], [[1, 4, 2, 8], [3, 5, 6, 7]], [[1, 4], [2, 8], [3, 5], [6, 7]], [[1], [4]]]
    x = {k: 30 + 28 * i for i, k in enumerate(rows[0][0])}
    for i, row in enumerate(rows):
        y = 26 + 54 * i
        for part in row:
            left, right = x[part[0]] - 11, x[part[-1]] + 11
            good = 1 in part
            out.append(f'<rect class="{"wash" if good else "h"}"{"" if good else " fill=" + chr(34) + "none" + chr(34)} x="{left}" y="{y - 14}" width="{right - left}" height="28" rx="8"/>')
            out += [text(x[k], y + 5, k) for k in part]
    for i in range(3):
        out.append(arrow(30, 26 + 54 * i + 5, 30, 26 + 54 * (i + 1) - 5, 11))
    save(me, "halving", 206, out)


def fold():
    me = "dev.geo.constructions.origami.two-things-at-once"
    t = 2 * math.cos(math.tau / 7)
    u = -t - t * t
    line = lambda x: (x, t * x + u)
    w = lambda p: 2 * (t * p[0] - p[1] + u) / (1 + t * t)
    img = lambda p: (p[0] - t * w(p), p[1] + w(p))
    p, q = (1, 1), (-1, -2)
    at = view(98, 78, 34)
    out = [path("h", (4, at(0, -1)[1]), (252, at(0, -1)[1])), path("h", (at(1, 0)[0], 6), (at(1, 0)[0], 236)), thick( at(*line(-0.95)), at(*line(3.9))),
           path("l", at(*p), at(*img(p)), dashed=True), path("l", at(*q), at(*img(q)), dashed=True), dot("c", *at(*p)), dot("c", *at(*q)), dot("a", *at(*img(p))), dot("a", *at(*img(q))),
           text(at(*p)[0] - 13, at(*p)[1] - 4, "P", "i"), text(at(*q)[0] - 14, at(*q)[1] + 4, "Q", "i")]
    save(me, "crease", 242, out)

    at = view(128, 100, 34)
    out = [path("h", (8, at(0, -1)[1]), (248, at(0, -1)[1]))]
    for k in range(-9, 10):
        s = k * 0.3
        f = lambda x: s * x - s * s
        xs = [x for x in (-3.5, 3.5)]
        # keep the crease inside the picture
        if abs(s) > 1e-9:
            lo, hi = sorted(((-2.6 + s * s) / s, (2.8 + s * s) / s))
            xs = [max(-3.5, lo), min(3.5, hi)]
        out.append(path("h", at(xs[0], f(xs[0])), at(xs[1], f(xs[1]))))
    out += [thick( *(at(x / 10, x * x / 400) for x in range(-33, 34))), dot("a", *at(0, 1)), text(at(0, 1)[0] + 14, at(0, 1)[1] - 4, "P", "i")]
    save(me, "envelope", 190, out)

    # Archimedes: O = 0, radius 1, angle AOB = theta; D = (−2 cos(theta/3), 0), C at angle pi − theta/3.
    th = math.radians(69)
    at = view(166, 108, 72)
    b, c, d = (math.cos(th), math.sin(th)), (-math.cos(th / 3), math.sin(th / 3)), (-2 * math.cos(th / 3), 0)
    e = (b[0] + 0.22 * (b[0] - d[0]), b[1] + 0.22 * (b[1] - d[1]))
    out = [circle(*at(0, 0), 72, "h"), path("h", (6, 108), (250, 108)), thick( at(*d), at(*e)), path("l", at(0, 0), at(*b)), path("l", at(0, 0), at(*c), dashed=True), dot("a", *at(*c)), dot("a", *at(*d)), dot("c", *at(*b)), dot("c", *at(0, 0)),
           text(at(*d)[0], 128, "D", "i"), text(at(*c)[0] - 6, at(*c)[1] - 10, "C", "i"), text(at(*b)[0] - 4, at(*b)[1] - 11, "B", "i"), text(166, 128, "O", "i")]
    save(me, "marked", 190, out)


def coin():
    me = "dev.geo.constructions.ruler-only.what-the-coin-knows"
    s, a, b, e0, e1 = (52, 24), (12, 150), (108, 150), (0, 84), (1, 84)
    e, f = meet(s, a, e0, e1), meet(s, b, e0, e1)
    x = meet(a, f, b, e)
    m = meet(s, x, a, b)
    photo = lambda p: (146 + 1.28 * (p[0] - 12) / (1 + 0.0066 * (p[0] - 12) + 0.0012 * (150 - p[1])), 150 - 1.1 * (150 - p[1]) / (1 + 0.0066 * (p[0] - 12) + 0.0012 * (150 - p[1])))
    out = []
    for look, end in ((lambda p: p, ""), (photo, "′")):
        g = lambda *ps: [look(p) for p in ps]
        out += [path("h", *g(s, a)), path("h", *g(s, b)), path("h", *g(a, f)), path("h", *g(b, e)), path("h", *g(s, m)), path("l", *g(a, b)), path("l", *g(e, f)), dot("a", *look(m)), dot("c", *look(a), 4), dot("c", *look(b), 4)]
        out += [text(look(a)[0], look(a)[1] + 20, "A" + end, "i"), text(look(b)[0], look(b)[1] + 20, "B" + end, "i")]
    save(me, "photo", 180, out)

    t = math.radians(38)
    c, s = math.cos(t), math.sin(t)
    at = view(128, 104, 80)
    out = [circle(*at(0, 0), 80, "l"), path("h", at(-1, 0), at(1, 0)), path("h", at(-c, s), at(c, s)), path("h", at(-c, s), at(c, -s), dashed=True), thick( at(c, s), at(c, -s)), dot("c", *at(0, 0)), dot("c", *at(1, 0)), dot("c", *at(-1, 0)), dot("a", *at(c, s)), dot("a", *at(-c, s)), dot("a", *at(c, -s)),
           text(at(0, 0)[0] - 2, 98, "O", "i"), text(222, 109, "A", "i"), text(33, 109, "A′", "i"), text(at(c, s)[0] + 13, at(c, s)[1], "B", "i"), text(at(-c, s)[0] - 13, at(-c, s)[1], "C", "i"), text(at(c, -s)[0] + 14, at(c, -s)[1] + 10, "B′", "i")]
    save(me, "cross", 200, out)


def stick():
    me = "dev.fld.reach.totally-real.the-other-picture"
    a = math.sqrt(2) - 1
    h = math.sqrt(1 - a * a)
    at = view(128, 104, 82)
    out = [path("h", (14, 104), (242, 104)), path("h", (128, 8), (128, 200)), circle(*at(0, 0), 82, "l"), thick( at(a, 1.15), at(a, -1.15)), dot("b", *at(a, h)), dot("b", *at(a, -h)), text(at(a, 0)[0] + 27, 122, "0.414"), text(at(1, 0)[0] + 9, 122, "1")]
    save(me, "task", 208, out)
    out = []
    for x0, v in ((62, a), (212, -math.sqrt(2) - 1)):
        at = view(x0, 62, 32)
        out += [path("h", (x0 - (54 if v > 0 else 88), 62), (x0 + 40, 62)), circle(*at(0, 0), 32, "l"), thick( at(v, 1.6), at(v, -1.6))]
        if v > 0:
            out += [dot("b", *at(v, h), 4), dot("b", *at(v, -h), 4)]
        out.append(text(at(v, 0)[0] + (0 if v > 0 else 0), 132, "√2 − 1" if v > 0 else "−√2 − 1"))
    save(me, "twins", 142, out)


ALL = {f.__name__: f for f in (what_a_stroke_solves, out_of_reach, two_ladders, corners, fold, coin, stick)}
if __name__ == "__main__":
    for name in sys.argv[1:] or ALL:
        ALL[name]()
