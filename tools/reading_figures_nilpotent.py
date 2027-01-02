#!/usr/bin/env python3
"""Draw the figures of the readings on nilpotent groups into library/developments/<id>/figures/.

    python3 tools/reading_figures_nilpotent.py [reading name ...]

In the style of tools/reading_figures_fields.py.
"""
import math
import sys

from reading_figures_fields import arrow, bent, box, circle, dot, path, save, text


def lamps():
    me = "dev.grp.nilpotent.two-series.eight-lamps"
    row, out = [1] + [0] * 7, []
    for t in range(9):
        y = 12 + 21 * t
        out.append(text(28, y + 5, str(t)))
        for i, v in enumerate(row):
            x = 62 + 24 * i
            out.append(dot("b", x, y, 6) if v else circle(x, y, 6))
        row = [v ^ row[(i + 1) % 8] for i, v in enumerate(row)]
    save(me, "rows", 192, out)

    # C2 x D4: the lower series has 16, 2, 1 elements, the upper one 1, 4, 16.
    out = [path("l", (78, 24), (78, 176)), path("l", (178, 24), (178, 176))]
    for x, rungs in ((78, ((24, "16"), (138, "2"), (176, "1"))), (178, ((24, "16"), (100, "4"), (176, "1")))):
        for y, n in rungs:
            out += [dot("a", x, y), text(x + (-20 if x < 128 else 20), y + 5, n)]
    out.append(path("h", (78, 138), (178, 100), dashed=True))
    out += [text(78, 206, "from above", size=14), text(178, 206, "from below", size=14)]
    save(me, "squeeze", 214, out)


def diagonals():
    me = "dev.grp.nilpotent.depths.first-diagonal"
    out, u, x0, y0 = [], 40, 48, 6
    for r in range(4):
        for s in range(4):
            x, y, k = x0 + u * s, y0 + u * r, s - r
            if k > 0:
                out.append(f'<rect class="wash" style="opacity:{0.35 + 0.3 * k:.2f}" x="{x}" y="{y}" width="{u}" height="{u}"/>')
            out.append(box(x, y, u, u, r=0))
            if k >= 0:
                out.append(text(x + u / 2, y + u / 2 + 6, "1" if k == 0 else str(k), "" if k else "i"))
    save(me, "diagonals", 172, out)


def coprime_box():
    me = "dev.grp.nilpotent.finite.orders-that-multiply"
    # The places of C2 x C3 x C5: five to the right, three upwards, two into the depth.
    ex, ey, ez, o = (38, 0), (0, -44), (30, -20), (36, 156)
    at = lambda i, j, k: tuple(o[t] + i * ex[t] + j * ey[t] + k * ez[t] for t in (0, 1))
    out = []
    for i in range(5):
        for j in range(3):
            out.append(path("h", at(i, j, 0), at(i, j, 1)))
    for k in (1, 0):
        for j in range(3):
            out.append(path("h" if k else "l", at(0, j, k), at(4, j, k)))
        for i in range(5):
            out.append(path("h" if k else "l", at(i, 0, k), at(i, 2, k)))
        out += [dot("c" if k else "a", *at(i, j, k), 4) for i in range(5) for j in range(3)]
    out += [text(112, 182, "5"), text(16, 118, "3"), text(212, 162, "2")]
    save(me, "box", 190, out)


def frattini():
    me = "dev.grp.nilpotent.frattini.three-eighths"
    out = []
    # The four cosets of {e, r2} in the group of the square, and the three maximal subgroups, each two cosets.
    where = {"e": (72, 44), "r": (184, 44), "s": (72, 132), "rs": (184, 132)}
    for names, (x, y) in zip((("e", "r²"), ("r", "r³"), ("s", "r²s"), ("rs", "r³s")), where.values()):
        out.append(box(x - 40, y - 20, 80, 40, "wash" if names[0] == "e" else "h", 12))
        out += [text(x - 18, y + 6, names[0], "i"), text(x + 18, y + 6, names[1], "i")]
    out += [path("l", (114, 44), (142, 44)), path("l", (72, 66), (72, 110)), path("l", (112, 66), (144, 110))]
    save(me, "cosets", 160, out)


def fitting():
    me = "dev.grp.nilpotent.fitting.four-elements"
    out = [box(20, 24, 142, 84, "h", 26), box(94, 24, 142, 84, "h", 26)]
    for x, a, b in ((56, "r", "r³"), (128, "e", "r²"), (200, "s", "r²s")):
        out += [text(x, 58, a, "i"), text(x, 88, b, "i")]
    out.append(text(128, 136, "generate the whole group", size=14))
    save(me, "two-fours", 146, out)


def carousel():
    me = "dev.grp.nilpotent.test.two-elements"
    c, r = (128, 104), 66
    pts = [(c[0] + r * math.cos(w), c[1] + r * math.sin(w)) for w in (-math.pi / 2, math.pi / 6, 5 * math.pi / 6)]
    out = [bent(*pts[i], *pts[(i + 1) % 3], bend=26, gap=12) for i in range(3)] + [dot("a", *p) for p in pts] + [dot("c", *c)]
    # (1 2 3) takes (1 2)(3 4) to (2 3)(1 4) and this to (3 1)(2 4).
    out += [text(128, 24, "(1 2)(3 4)"), text(214, 160, "(1 4)(2 3)"), text(44, 160, "(1 3)(2 4)"), text(128, 126, "e", "i")]
    save(me, "carousel", 172, out)


def area():
    me = "dev.grp.nilpotent.heisenberg.ten-thousand"
    u, o = 34, (60, 170)
    at = lambda a, b: (o[0] + u * a, o[1] - u * b)
    out = [f'<rect class="wash" x="{at(0, 2)[0]}" y="{at(0, 2)[1]}" width="{4 * u}" height="{u}"/>']
    out += [path("h", at(0, -0.3), at(0, 4.4)), path("l", *(at(*p) for p in ((1, 0), (4, 0), (4, 3), (2, 3), (2, 1), (1, 1), (1, 0))))]
    out += [arrow(*at(4, 1), *at(4, 2), gap=1), arrow(*at(2, 2), *at(2, 1), gap=1)]
    out += [text(at(2, 1.5)[0] - 34, at(0, 1.5)[1] + 6, "−"), text(at(3, 1.5)[0], at(0, 1.5)[1] + 6, "+"), text(at(0, 4.4)[0] - 16, at(0, 4.1)[1], "0")]
    save(me, "strips", 186, out)

    o, u = (74, 130), 36
    # x y x x y y, then back: steps up at 1, 3, 3.
    walk = ((0, 0), (1, 0), (1, 1), (3, 1), (3, 3), (0, 3), (0, 0))
    cells = [(0, 0)] + [(i, j) for j in (1, 2) for i in range(3)]
    assert len(cells) == 7
    out = [f'<rect class="wash" x="{at(i, j)[0]}" y="{at(i, j + 1)[1]}" width="{u}" height="{u}"/>' for i, j in cells]
    out += [path("h", at(i, 0), at(i, 3)) for i in range(4)] + [path("h", at(0, j), at(3, j)) for j in range(4)]
    out += [path("l", *(at(*p) for p in walk)).replace('fill="none"', 'fill="none" style="stroke-width:2.4"'), dot("b", *at(0, 0))]
    save(me, "stairs", 144, out)


def shares():
    me = "dev.grp.nilpotent.commuting.more-than-half"
    x = lambda d: 20 + (d - 0.5) * 432
    out = [path("l", (x(0.5), 40), (x(1), 40))]
    values = [1] + [(1 + 4.0**-s) / 2 for s in range(1, 7)]
    out += [dot("b", x(v), 40, 4.5 if v > 0.52 else 3) for v in values] + [circle(x(0.5), 40, 4.5, "l")]
    for v, a, b in ((0.5, "1", "2"), (0.625, "5", "8")):
        out += [text(x(v), 70, a), path("l", (x(v) - 8, 75), (x(v) + 8, 75)), text(x(v), 92, b)]
    out += [text(x(17 / 32) + 4, 12, "17/32", size=13), path("h", (x(17 / 32), 18), (x(17 / 32), 32)), text(x(1), 72, "1")]
    save(me, "points", 100, out)


def wiring():
    me = "dev.grp.nilpotent.chains.eight-runs"
    u, x0, y0 = 20, 54, 24
    wires = {(2, 0), (3, 0), (3, 1), (4, 3), (5, 0), (5, 2), (6, 3), (7, 1), (7, 4), (7, 6)}
    out = []
    for i in range(8):
        out += [text(x0 + u * i + 10, 16, str(i + 1), size=13), text(x0 - 12, y0 + u * i + 15, str(i + 1), size=13)]
        for j in range(8):
            if (i, j) in wires:
                assert j < i
                out.append(f'<rect class="a" x="{x0 + u * j + 3}" y="{y0 + u * i + 3}" width="{u - 6}" height="{u - 6}" rx="3"/>')
            if j < i:
                out.append(box(x0 + u * j, y0 + u * i, u, u, r=0))
    out.append(path("l", (x0, y0), (x0 + 8 * u, y0 + 8 * u)))
    save(me, "wiring", 190, out)


if __name__ == "__main__":
    for draw in (lamps, diagonals, coprime_box, frattini, fitting, carousel, area, shares, wiring):
        if len(sys.argv) < 2 or draw.__name__ in sys.argv[1:]:
            draw()
