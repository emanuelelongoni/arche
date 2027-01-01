#!/usr/bin/env python3
"""Draw the figures of the readings on what a root costs into library/developments/<id>/figures/.

    python3 tools/reading_figures_adjoin.py [reading name ...]

Every position that states something is computed, in the style of tools/reading_figures_fields.py.
"""
import cmath
import math
import sys

from reading_figures_fields import ROOT, arrow, box, circle, dot, path, save, sup, text

TAU = 2 * math.pi


def three_and_three():
    me = "dev.fld.adjoin.reciprocity.three-and-three"
    roots = [108 ** (1 / 6) * cmath.exp(1j * TAU * (2 * k + 1) / 12) for k in range(6)]
    cubes = [2 ** (1 / 3) * cmath.exp(1j * TAU * k / 3) for k in range(3)]
    cx, cy, u = 128, 104, 38
    at = lambda z: (cx + u * z.real, cy - u * z.imag)
    a = roots[0]
    c = a ** 4 / 18
    out = [circle(cx, cy, u * abs(a)), circle(cx, cy, u * abs(c)), path("l", (cx, cy), at(a)), path("l", (cx, cy), at(c))]
    out += [dot("a" if abs(z - a) < 1e-9 else "c", *at(z)) for z in roots]
    out += [dot("a" if abs(z - c) < 1e-9 else "b", *at(z)) for z in cubes]
    # the right angle between c and a
    e, d = 9 * a / abs(a), 9 * c / abs(c)
    corner = [(cx + z.real, cy - z.imag) for z in (e, e + d, d)]
    out += [path("h", *corner)]
    x, y = at(a)
    out += [text(x + 14, y - 5, "a", "i")]
    x, y = at(c)
    out += [text(x + 12, y + 16, "c", "i")]
    save(me, "hexagon", 208, out)

    # The table: the colour of (a, b) is the k with b = c(a) w(a)^k, where c = a^4/18 and w = (-1 + a/c)/2.
    x0, y0, s = 92, 34, 28
    out = [text(x0 + s * 1.5, 14, "cube roots of 2")]
    for r, a in enumerate(roots):
        c = a ** 4 / 18
        w = (-1 + a / c) / 2
        for q, b in enumerate(cubes):
            k = min(range(3), key=lambda k: abs(b - c * w ** k))
            assert abs(b - c * w ** k) < 1e-9
            out.append(dot("abc"[k], x0 + (q + 0.5) * s, y0 + (r + 0.5) * s - 8, 8))
    out += [path("h", (x0 - 6, y0 - 8), (x0 - 6, y0 + 6 * s - 8))]
    out += [text(x0 - 14, y0 + 3 * s - 14, "roots of", anchor="end"), text(x0 - 14, y0 + 3 * s + 4, "X" + sup("6") + "+108", anchor="end")]
    save(me, "colours", y0 + 6 * s, out)

    out = [text(128, 18, "K[X, Y]", "i"), arrow(112, 24, 58, 74, 10), arrow(144, 24, 198, 74, 10), text(62, 46, "f(X) = 0", anchor="end", size=12), text(194, 46, "g(Y) = 0", anchor="start", size=12)]
    out += [text(52, 90, "K(a)[Y]", "i"), text(204, 90, "K(b)[X]", "i"), arrow(58, 96, 112, 146, 10), arrow(198, 96, 144, 146, 10), text(62, 130, "g(Y) = 0", anchor="end", size=12), text(194, 130, "f(X) = 0", anchor="start", size=12)]
    out += [text(128, 162, "R", "i")]
    for i, x in enumerate((64, 128, 192)):
        out += [arrow(128 + (x - 128) * 0.15, 168, x, 212, 8, "h"), text(x, 226, f'R/M<tspan dy="4" font-size="10">{i + 1}</tspan>', "i")]
    save(me, "twice", 236, out)


def numberings_that_obey():
    me = "dev.fld.adjoin.all-roots.numberings-that-obey"
    f = lambda x: x ** 5 + x ** 4 - 4 * x ** 3 - 3 * x ** 2 + 3 * x + 1
    roots = [2 * math.cos(TAU * k / 11) for k in (1, 2, 4, 3, 5)]
    assert all(abs(f(x)) < 1e-9 for x in roots) and all(abs(roots[i] ** 2 - 2 - roots[(i + 1) % 5]) < 1e-9 for i in range(5))
    ax, y0 = (lambda x: 128 + 56 * x), 118
    curve = [(ax(t / 50), y0 - 9 * f(t / 50)) for t in range(-100, 91)]
    out = [path("h", (8, y0), (248, y0)), path("l", *curve)]
    for i, x in enumerate(roots):
        u, v = ax(x), ax(roots[(i + 1) % 5])
        side = -1 if i in (0, 2, 4) else 1
        h = abs(u - v) * 0.42 + 8
        m = (u + v) / 2
        out.append(f'<path class="l" fill="none" stroke-dasharray="3 3" d="M{u:.1f} {y0}Q{m:.1f} {y0 + side * h * 1.5:.1f} {v:.1f} {y0}"/>')
    out += [dot("a" if i == 0 else "b", ax(x), y0) for i, x in enumerate(roots)]
    save(me, "five", 236, out)

    # six numberings, as permutations; islands of the two cubics
    tri = lambda x, y, p, r=15: [path("h", *[(x + r * math.sin(TAU * k / 3), y - r * math.cos(TAU * k / 3)) for k in (0, 1, 2, 0)])] + [text(x + (r + 9) * math.sin(TAU * k / 3), y - (r + 9) * math.cos(TAU * k / 3) + 4, str(p[k]), size=11) for k in range(3)]
    even, odd = [(1, 2, 3), (3, 1, 2), (2, 3, 1)], [(1, 3, 2), (2, 1, 3), (3, 2, 1)]
    out = [text(128, 16, "X" + sup("3") + " − 2"), box(10, 26, 236, 140, "wash", 26)]
    for row, ps in enumerate((even, odd)):
        for i, p in enumerate(ps):
            out += tri(52 + 76 * i, 68 + 66 * row, p)
    out += [text(128, 196, "X" + sup("3") + " − 3X + 1"), box(10, 206, 236, 68, "wash", 26), box(10, 284, 236, 68, "wash", 26)]
    for row, ps in enumerate((even, odd)):
        for i, p in enumerate(ps):
            out += tri(52 + 76 * i, 246 + 78 * row, p)
    save(me, "islands", 360, out)

    cx, cy, r = 128, 100, 72
    pts = [(cx + r * math.cos(TAU * k / 5), cy - r * math.sin(TAU * k / 5)) for k in range(5)]
    out = [circle(cx, cy, r), path("h", *pts, pts[0])]
    out += [dot("a" if k < 2 else "b", *p) for k, p in enumerate(pts)]
    out += [text(cx + (r + 17) * math.cos(TAU * k / 5), cy - (r + 17) * math.sin(TAU * k / 5) + 5, f'x<tspan dy="4" font-size="10">{k + 1}</tspan>', "i") for k in range(5)]
    save(me, "pentagon", 200, out)


def unseen_roots():
    me = "dev.ana.complex.fundamental-algebra.unseen-roots"
    y = 1.4
    for _ in range(60):
        y -= (y ** 6 - 4 * y ** 2 - 1) / (6 * y ** 5 - 8 * y)
    u, v = (y * y + 1 / y) / 2, (y * y - 1 / y) / 2
    zs = [(s * y + e * cmath.sqrt(y * y - 4 * w)) / 2 for s, w in ((1, u), (-1, v)) for e in (1, -1)]
    assert all(abs(z ** 4 + z + 1) < 1e-9 for z in zs)
    at = lambda z: (128 + 92 * z.real, 104 - 92 * z.imag)
    out = [path("h", (8, 104), (248, 104)), path("h", (128, 6), (128, 202))]
    out += [path("l", at(zs[0]), at(zs[1]), dashed=True), path("l", at(zs[2]), at(zs[3]), dashed=True)]
    out += [dot("c", *at((zs[i] + zs[j]) / 2), 4) for i in range(4) for j in range(i)]
    out += [dot("a", *at(z)) for z in zs]
    out += [text(at(y / 2)[0] + 15, 98, "y/2", "i"), text(at(-y / 2)[0] - 20, 98, "−y/2", "i"), text(136, 118, "0", anchor="start")]
    save(me, "plane", 208, out)

    two = lambda d: 0 if d % 2 else 1 + two(d // 2)
    out = []
    for h in range(4):
        out.append(path("h", (14, 150 - 40 * h), (250, 150 - 40 * h)))
        out.append(text(6, 154 - 40 * h, str(h), size=12))
    for x0, d, k in ((26, 6, "b"), (80, 4, "a"), (146, 8, "c")):
        x, pts = x0, []
        while True:
            pts.append((x, 150 - 40 * two(d), d))
            if d % 2:
                break
            d, x = d * (d - 1) // 2, x + 26
        out.append(path("l", *[(a, b) for a, b, _ in pts]))
        out += [dot(k, a, b) for a, b, _ in pts]
        out += [text(a + (8 if b < 150 else 0), b - 7 if b < 150 else b + 18, str(e), size=11, anchor="start" if b < 150 else "middle") for a, b, e in pts]
    save(me, "stairs", 176, out)


def one_round():
    me = "dev.fld.adjoin.one-root-each.one-round"
    cx, cy, r = 128, 100, 92
    dirs = [(1, 0.25), (1, -0.7), (0.35, 1), (-0.55, 1)]
    out = []
    for i, (a, b) in enumerate(dirs):
        n = math.hypot(a, b)
        a, b = a / n, b / n
        out.append(path("l" if i else "x", (cx - r * a, cy + r * b), (cx + r * a, cy - r * b)))
    # the line w + t u, parallel to the first
    a, b = dirs[0]
    wx, wy = 0, 38
    top = lambda t: (cx + wx + t * a, cy - wy - t * b)
    out.append(path("l", top(-92), top(92), dashed=True))
    for c, d in dirs[1:]:
        t = (wy * c - wx * d) / (a * d - b * c)
        out.append(dot("b", *top(t), 4.5))
    out += [dot("a", cx, cy, 4), text(cx + 6, cy + 17, "0", anchor="start"), text(cx + 84, cy - 32, "u", "i"), text(cx + 58, cy - 62, "w + tu", "i")]
    save(me, "plane", 200, out)


def pages():
    """The margin pictures of the pages on splitting fields and on algebraic closures, in library/drills/figures."""
    def put(name, h, parts):
        f = ROOT / "library/drills/figures" / f"{name}.svg"
        f.write_text(f'<svg class="fig" viewBox="0 0 256 {h}" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">\n' + "\n".join(parts) + "\n</svg>\n", encoding="utf-8")

    cx, cy, r = 118, 96, 76
    pts = [(cx + r * math.cos(TAU * k / 3), cy - r * math.sin(TAU * k / 3)) for k in range(3)]
    out = [path("h", (14, cy), (246, cy)), circle(cx, cy, r)] + [path("l", (cx, cy), p, dashed=k > 0) for k, p in enumerate(pts)]
    out += [dot("a" if k == 0 else "c", *p) for k, p in enumerate(pts)]
    out += [text(pts[0][0] + 16, cy - 8, "c", "i"), text(pts[1][0] - 18, pts[1][1] - 4, "ωc", "i"), text(pts[2][0] - 18, pts[2][1] + 14, "ω²c", "i")]
    put("splitting-triangle", 190, out)

    # Fields between Q and C: the upper region holds the closed ones, the lower one the algebraic extensions of Q.
    out = [box(26, 8, 204, 104, "wash", 40), box(26, 78, 204, 124, "h", 40)]
    spots = {"C": (128, 30, "b"), "A": (128, 95, "a"), "Q": (128, 184, "c"), "Q(√2)": (76, 148, "c"), "Q(π)": (246, 140, "c")}
    line = lambda u, v: path("l", spots[u][:2], spots[v][:2])
    out += [line("C", "A"), line("A", "Q(√2)"), line("Q(√2)", "Q")]
    out += [dot(k, x, y) for n, (x, y, k) in spots.items() if n != "Q(π)"]
    out += [text(141, 34, "ℂ", anchor="start"), text(141, 99, "algebraic numbers", anchor="start", size=11), text(141, 188, "ℚ", anchor="start"), text(66, 152, "ℚ(√2)", anchor="end", size=11)]
    out += [text(62, 34, "nothing", size=11), text(62, 47, "missing", size=11), text(196, 146, "nothing", size=11), text(196, 159, "superfluous", size=11)]
    put("closure-two-demands", 210, out)


FIGURES = {"pages": pages, "one-round": one_round, "unseen-roots": unseen_roots, "three-and-three": three_and_three, "numberings-that-obey": numberings_that_obey}

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        FIGURES[name]()
