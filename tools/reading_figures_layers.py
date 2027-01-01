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


def two_lists():
    me = "dev.fld.layers.rings-of-maps.two-lists"
    out = []
    for x, top, how in ((66, "automorphisms", "σ"), (190, "derivations", "D")):
        out += [text(x, 18, top), path("l", (x, 30), (x, 62)), path("l", (x - 5, 55), (x, 62), (x + 5, 55)), text(x + 16, 51, how, "i")]
    out += ['<rect class="wash" x="20" y="68" width="216" height="40" rx="12"/>', text(128, 93, "rings of maps, with all multiplications", size=12.5)]
    out += [path("l", (128, 116), (128, 148)), path("l", (123, 141), (128, 148), (133, 141)), text(128, 168, "fields below"), text(128, 186, "degree = dimension, if finite", size=12.5)]
    save(me, "columns", 196, out)


# The readings on groups and fields.


def six_numbers():
    me = "dev.fld.galois.artin.six-numbers"
    j = lambda x: (x * x - x + 1) ** 3 / (x * x * (x - 1) ** 2)
    at = lambda x, y: (108 + 26 * x, 178 - 11.5 * y)
    out = [path("h", (4, 178), (252, 178)), path("h", (108, 8), (108, 184))]
    for a, b in ((-4, -0.02), (0.02, 0.98), (1.02, 5.5)):
        pts = [a + (b - a) * k / 160 for k in range(161)]
        out.append(path("l", *[at(x, j(x)) for x in pts if j(x) < 14.4]))
    out += [path("h", at(-4, 6.75), at(5.5, 6.75), dashed=True), path("h", at(-4, j(3)), at(5.5, j(3)))]
    out += [dot("a", *at(x, j(3)), 4) for x in (3, -2, 1 / 3, -1 / 2, 2 / 3, 3 / 2)] + [dot("c", *at(x, 6.75), 4) for x in (-1, 0.5, 2)]
    out += [text(*at(x, -1.35), str(x).replace("-", "−")) for x in (-2, -1, 1, 2, 3)]
    save(me, "six-points", 200, out)


TEN = {"L": (128, 14), "c": (22, 74), "ic": (70, 74), "√2, i": (128, 74), "(1+i)c": (180, 74), "(1−i)c": (230, 74), "√2": (58, 134), "i": (128, 134), "i√2": (196, 134), "ℚ": (128, 194)}
TENLINES = [("L", k) for k in ("c", "ic", "√2, i", "(1+i)c", "(1−i)c")] + [("c", "√2"), ("ic", "√2"), ("√2, i", "√2"), ("√2, i", "i"), ("√2, i", "i√2"), ("(1+i)c", "i√2"), ("(1−i)c", "i√2"), ("√2", "ℚ"), ("i", "ℚ"), ("i√2", "ℚ")]


def lattice(marked):
    out = []
    for a, b in TENLINES:
        (x, y), (u, v) = TEN[a], TEN[b]
        t = 15 / (v - y)
        out.append(path("h", (x + (u - x) * t, y + 15), (u - (u - x) * t, v - 15)))
    for k, (x, y) in TEN.items():
        if k in marked:
            w = 9 + 6.6 * len(k)
            out.append(f'<rect class="wash" x="{x - w / 2:.1f}" y="{y - 11}" width="{w:.1f}" height="22" rx="8"/>')
        out.append(text(x, y + 5, k, "" if k in "Lℚ" else "i", size=13))
    return out


def two_missing_fields():
    save("dev.fld.galois.correspondence.two-missing-fields", "ten", 210, lattice(("(1+i)c", "(1−i)c")))


def twins():
    out = ['<g transform="translate(0 6)">'] + lattice(("c", "ic", "(1+i)c", "(1−i)c"))
    for a, b in (("c", "ic"), ("(1+i)c", "(1−i)c")):
        (x, y), (u, _) = TEN[a], TEN[b]
        out += [f'<path class="l" fill="none" d="M{x + 2} {y - 15}Q{(x + u) / 2} {y - 34} {u - 2} {y - 15}"/>', path("l", (u - 11, y - 18), (u - 2, y - 15), (u - 4, y - 24)), path("l", (x + 11, y - 18), (x + 2, y - 15), (x + 4, y - 24))]
    save("dev.fld.between.middle-symmetries.twins", "pairs", 220, out + ["</g>"])


def three_corners():
    me = "dev.fld.between.one-square-root.three-corners"
    at = lambda k, n, c, r: (c[0] + r * math.cos(2 * math.pi * k / n), c[1] - r * math.sin(2 * math.pi * k / n))
    c, r = (128, 96), 70
    corner = [at(k, 7, c, r) for k in range(7)]
    out = [path("h", *corner, corner[0]), path("l", *[corner[k] for k in (1, 2, 4, 1)]), path("l", *[corner[k] for k in (3, 5, 6, 3)], dashed=True)]
    out += [dot("a" if k in (1, 2, 4) else "b" if k else "c", *corner[k]) for k in range(7)]
    out += [text(p[0], p[1] + 5, k) for k, p in enumerate(at(k, 7, c, r + 17) for k in range(7))]
    save(me, "triangles", 194, out)
    out = []
    for x, other in ((44, 7), (128, 5), (212, 3)):
        eight = [at(k, 8, (x, 46), 32) for k in range(8)]
        rest = [k for k in (3, 5, 7) if k != other]
        out += [path("h", *eight, eight[0]), path("l", eight[1], eight[other]), path("l", eight[rest[0]], eight[rest[1]])]
        out += [dot("a", *eight[k], 4) for k in (1, other)] + [dot("b", *eight[k], 4) for k in rest]
    out += [text(44, 104, "√2"), text(128, 104, "i", "i"), text(212, 104, "√−2")]
    save(me, "pairings", 114, out)


def no_room_for_fields():
    me = "dev.ana.complex.fundamental-algebra.no-room-for-fields"
    x = 80
    out = [text(x, 196, "ℝ"), text(x, 116, "ℂ"), text(x, 26, "E", "i"), path("l", (x, 180), (x, 124)), path("l", (x, 100), (x, 34)), text(x - 14, 156, "2")]
    for y, foot, name in ((146, 190, "odd"), (62, 110, "2")):
        out += [path("l", (x + 12, foot - 4), (176, y + 7), dashed=True), f'<circle class="l" fill="none" stroke-dasharray="3 4" cx="187" cy="{y}" r="11"/>', text(140, (foot + y) / 2 + 18, name)]
    out += [path("l", (178, 137), (90, 32), dashed=True), path("l", (177, 57), (92, 26), dashed=True)]
    save(me, "tower", 206, out)


def one_step_as_good_as_all():
    me = "dev.fld.between.closed-steps.one-step-as-good-as-all"
    out = []
    left, right = [168, 112, 34], [34, 90, 168]
    for x, ys, ns, side in ((74, left, ("M", "M′", "L"), -1), (182, right, ("M*", "M′*", "1"), 1)):
        out += [path("l", (x - 14, min(ys) - 14), (x - 14, max(ys) + 14)), path("l", (x + 14, min(ys) - 14), (x + 14, max(ys) + 14))]
        for y, n in zip(ys, ns):
            out += [thick((x - 14, y), (x + 14, y)), text(x + side * 32, y + 5, n, "" if n == "1" else "i")]
    out += [path("h", (92, a), (164, b), dashed=True) for a, b in zip(left, right)]
    out += [text(74, 145, "n", "i"), text(182, 67, "≤ n", "i", size=12)]
    save(me, "ladders", 204, out)


if __name__ == "__main__":
    chosen = sys.argv[1:]
    for name, draw in list(globals().items()):
        if callable(draw) and getattr(draw, "__module__", "") == "__main__" and name not in ("thick", "lattice") and (not chosen or name.replace("_", "-") in chosen):
            draw()
