#!/usr/bin/env python3
"""Draw the figures of the readings on the group of an equation into library/developments/<id>/figures/.

    python3 tools/reading_figures_equation.py [reading name ...]

In the style of tools/reading_figures_fields.py.
"""
import math
import sys

from reading_figures_fields import arrow, circle, dot, path, save, text


def whole_sums():
    out = []
    for c, h in enumerate((4, 2, 1)):
        for r in range(h):
            out.append(f'<rect class="wash" x="{40 + 34 * c}" y="{118 - 30 * r}" width="34" height="30"/>')
            x, y = 40 + 34 * c, 118 - 30 * r
            out.append(path("l", (x, y), (x + 34, y), (x + 34, y + 30), (x, y + 30), (x, y)))
        out.append(text(57 + 34 * c, 168, "t" + "₁₂₃"[c], "i"))
    for r, k in enumerate((3, 2, 1, 1)):
        x = 48 + 34 * k
        out += [arrow(x, 133 - 30 * r, 178, 133 - 30 * r), text(196, 138 - 30 * r, "s" + "₀₁₂₃"[k], "i")]
    save("dev.fld.equation.symmetric.whole-sums", "stairs", 178, out)


def a_formula_for_two():
    at = lambda x: 158 + 38 * x
    out = [path("h", (12, 74), (248, 74))]
    roots = [-3.048917, 1.356896, 1.692021]
    hop = lambda a, b, h: f'<path class="l" fill="none" d="M{at(a):.1f} {74 - math.copysign(7, h):.1f}Q{at((a + b) / 2):.1f} {74 - h} {at(b):.1f} {74 - math.copysign(7, h):.1f}"/>'
    # From each root to the value of 3x² + 4x − 14 there.
    for a, b, h in ((roots[0], roots[2], 74), (roots[2], roots[1], -34), (roots[1], roots[0], -80)):
        out.append(hop(a, b, h))
        s, t = math.copysign(1, b - a), math.copysign(1, h)
        x, y = at(b), 74 - 7 * t
        out.append(path("l", (x - 9 * s, y - 3 * t), (x, y), (x - 1 * s, y - 9 * t)))
    out += [dot("a", at(x), 74, 4.5) for x in roots]
    out += [text(30, 22, "D = 49", size=13)]
    for x, k in ((62, "a"), (130, "b"), (198, "c")):
        out += [f'<rect class="wash" x="{x - 28}" y="156" width="56" height="26" rx="10"/>', text(x, 174, f"ℚ({k})", "i"), path("h", (x, 186), (130 + (x - 130) * 0.25, 208))]
    out += [text(130, 224, "ℚ"), text(34, 146, "D = 697", size=13)]
    save("dev.fld.equation.other-roots.a-formula-for-two", "round", 232, out)


def three_out_of_four():
    o, r = (128, 96), 76
    p = [(o[0] + r, o[1]), (o[0], o[1] - r), (o[0] - r, o[1]), (o[0], o[1] + r)]
    out = [path("l", p[i], p[(i + 1) % 4]) for i in range(4)] + [path("h", p[0], p[2]), path("h", p[1], p[3])]
    out += [dot("c", (p[i][0] + p[(i + 1) % 4][0]) / 2, (p[i][1] + p[(i + 1) % 4][1]) / 2, 4) for i in range(4)]
    out += [circle(*o, 9, "l"), dot("c", *o, 4)] + [dot("a", *q, 4.5) for q in p]
    out += [text(p[0][0] + 16, p[0][1] + 5, "c", "i"), text(p[1][0] + 16, p[1][1] + 2, "ic", "i"), text(p[2][0] - 18, p[2][1] + 5, "−c", "i"), text(p[3][0] + 20, p[3][1] + 8, "−ic", "i")]
    save("dev.fld.equation.resolvent.three-out-of-four", "square", 192, out)


def three_colours():
    out = []
    for k, (x, pairs) in enumerate(((42, ((0, 2), (1, 3))), (128, ((0, 1), (2, 3))), (214, ((0, 3), (1, 2))))):
        p = [(x - 24, 30), (x + 24, 30), (x + 24, 78), (x - 24, 78)]
        out += [path("h", *p, p[0])]
        for a, b in pairs:
            out.append(path("l", p[a], p[b]).replace('fill="none"', f'fill="none" style="stroke-width:3"'))
        out += [dot("a", *q, 4.5) for q in p]
        out += [text(q[0] + (-10 if i in (0, 3) else 10), q[1] + (-5 if i < 2 else 14), str(i + 1), size=12) for i, q in enumerate(p)]
    save("dev.fld.inverse-galois.resolvent.three-colours", "colours", 108, out)


def two_discs():
    left = [(1.1673, 0), (0.1812, 1.0840), (-0.7649, 0.3525), (-0.7649, -0.3525), (0.1812, -1.0840)]
    l = [(58 + 34 * x, 84 - 34 * y) for x, y in left]
    two = [(168, 46), (220, 46)]
    three = [(194 + 32 * math.cos(w), 104 + 32 * math.sin(w)) for w in (-math.pi / 2, math.pi / 6, 5 * math.pi / 6)]
    out = [circle(62, 84, 58, "h"), circle(194, 84, 58, "h")]
    # Conjugate roots keep company on the right in the pair; the real root goes into the cycle of three.
    for a, b in ((l[1], two[0]), (l[2], two[1]), (l[0], three[0]), (l[3], three[2]), (l[4], three[1])):
        out.append(path("h", a, b, dashed=True))
    out += [arrow(two[0][0] + 9, two[0][1] - 5, two[1][0] - 9, two[1][1] - 5), arrow(two[1][0] - 9, two[1][1] + 5, two[0][0] + 9, two[0][1] + 5)]
    for i in range(3):
        (a, b), (c, d) = three[i], three[(i + 1) % 3]
        out.append(arrow(a + 0.2 * (c - a), b + 0.2 * (d - b), a + 0.8 * (c - a), b + 0.8 * (d - b)))
    out += [dot("a", *p, 4.5) for p in l] + [dot("c", *p, 4.5) for p in two + three]
    out += [text(62, 164, "complex roots", size=13), text(194, 164, "roots modulo 2", size=13)]
    save("dev.fld.equation.prime-shows-element.two-discs", "discs", 172, out)


def six_orders():
    out = []
    rows = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (1, 0, 2), (2, 1, 0)]
    for r, row in enumerate(rows):
        x0, y = (58, 24 + 34 * r) if r < 3 else (178, 24 + 34 * (r - 3))
        for k, v in enumerate(row):
            x = x0 + 30 * (k - 1)
            out.append(f'<rect class="{"wash" if v == 0 else "a" if v == 1 else "c"}" x="{x - 12}" y="{y - 12}" width="24" height="24" rx="6"/>')
            out.append(text(x, y + 5, ("r", "ωr", "ω²r")[v], "i", size=11.5))
    out.append(path("h", (118, 8), (118, 108), dashed=True))
    save("dev.fld.equation.galois-table.six-orders", "table", 112, out)


ALL = [whole_sums, a_formula_for_two, three_out_of_four, three_colours, two_discs, six_orders]
if __name__ == "__main__":
    for f in ALL:
        if not sys.argv[1:] or f.__name__ in sys.argv[1:]:
            f()
