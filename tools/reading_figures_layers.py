#!/usr/bin/env python3
"""Draw the figures of the readings on separable extensions into library/developments/<id>/figures/.

    python3 tools/reading_figures_layers.py [reading name ...]

In the style of tools/reading_figures_fields.py.
"""
import math
import sys

from reading_figures_fields import arrow, bent, circle, dot, path, save, sup, text


def thick(*points):
    return path("l", *points).replace('fill="none"', 'fill="none" style="stroke-width:2.2"')


def six_three_two():
    me = "dev.fld.layers.equal-multiplicity.six-three-two"
    out = []
    for x, m, e in ((44, 6, 1), (130, 3, 2), (216, 2, 3)):
        out.append(circle(x, 58, 28, "h"))
        for j in range(m):
            w = 2 * math.pi * j / m - math.pi / 2
            at = (x + 28 * math.cos(w), 58 + 28 * math.sin(w))
            out += [circle(*at, 4 + 3.4 * r, "l") for r in range(1, e)] + [dot("a", *at, 4)]
        out.append(text(x, 122, f"{m} · {e}"))
    save(me, "six", 134, out)


def three_digits():
    me = "dev.fld.galois.primitive.three-digits"
    o = (126, 104)
    ends = [((216, 122), "b", (228, 132)), ((72, 158), "c", (60, 170)), ((126, 18), "d", (140, 22))]
    out = []
    for p, name, at in ends:
        q = tuple(2 * a - 0.62 * b - 0.38 * a for a, b in zip(o, p))
        out += [thick(q, p), text(*at, name, "i")]
        out += [dot("a", o[0] + k * (p[0] - o[0]) / 4, o[1] + k * (p[1] - o[1]) / 4, 4) for k in (1, 2, 3)]
    # One good choice, with the box that shows its three digits.
    b, c, d = [tuple((e[0][i] - o[i]) * 0.5 for i in (0, 1)) for e in ends]
    add = lambda *v: (o[0] + sum(x[0] for x in v), o[1] + sum(x[1] for x in v))
    out += [path("h", add(b), add(b, c), add(c), dashed=True), path("h", add(b, c), add(b, c, d), dashed=True)]
    out += [dot("c", *add(b, c, d), 5.5), dot("a", *o, 4)]
    save(me, "axes", 184, out)


def hidden_half():
    me = "dev.fld.layers.two-layers.the-hidden-half"
    out = []
    for x, mid, lower, upper in ((74, "S", "visible", "hidden"), (186, "P", "hidden", "visible?")):
        y = (170, 95, 20)
        for (a, b), kind in zip(((y[0], y[1]), (y[1], y[2])), (lower, upper)):
            line = path("l", (x, a - 13), (x, b + 13), dashed=kind != "visible")
            out += [line, text(x + 34, (a + b) / 2 + 5, kind)]
        out += [text(x, y[0] + 6, "K", "i"), text(x, y[1] + 6, mid, "i"), text(x, y[2] + 6, "L", "i")]
    save(me, "towers", 188, out)


def a_step_without_length():
    me = "dev.fld.layers.no-derivations.a-step-without-length"
    at = [(74 + 44 * math.cos(w), 78 + 44 * math.sin(w)) for w in (0, 2 * math.pi / 3, 4 * math.pi / 3)]
    out = [circle(74, 78, 44, "h")]
    for i, j in ((0, 1), (0, 2)):
        (a, b), (c, d) = at[i], at[j]
        out.append(arrow(a + 0.16 * (c - a), b + 0.16 * (d - b), a + 0.84 * (c - a), b + 0.84 * (d - b)))
    out += [dot("a", *p) for p in at]
    out += [dot("a", 198, 78), arrow(198, 78, 226, 62), text(74, 148, "jumps"), text(204, 148, "a small step")]
    save(me, "jumps", 160, out)


def one_number_for_two():
    me = "dev.fld.layers.generators.one-number-for-two"
    name = lambda v, k: "" if k == 0 else v if k == 1 else v + "²"
    out = ['<rect class="wash" x="40" y="116" width="180" height="38" rx="19"/>']
    for j in range(3):
        for k in range(3):
            out.append(text(70 + 60 * j, 140 - 50 * k, (name("b", j) + name("c", k)) or "1", "i" if j + k else ""))
    save(me, "nine", 164, out)


if __name__ == "__main__":
    chosen = sys.argv[1:]
    for name, draw in list(globals().items()):
        if callable(draw) and getattr(draw, "__module__", "") == "__main__" and name not in ("thick",) and (not chosen or name.replace("_", "-") in chosen):
            draw()
