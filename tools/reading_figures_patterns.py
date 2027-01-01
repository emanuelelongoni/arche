"""Draw the figures of the readings on patterns that fill the plane.

    python3 tools/reading_figures_patterns.py

A pattern is given by two shifts and further motions. A motion is a triple (u, x, over): the point z goes to
u*z + x, or to u*conj(z) + x if the motion turns the plane over. All feet are computed from one foot.
"""
import cmath
import math

import drill_figures as df

DEVELOPMENTS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1

FOOT = "M-4 -17C5 -21 13 -13 10 -3C8 3 8 6 8 10C8 18 -3 19 -5 12C-6 6 -10 0 -11 -5C-12 -11 -9 -15 -4 -17Z"
i, w = 1j, cmath.exp(2j * math.pi / 3)
h = (1 + i) / 2
turn = lambda m: (cmath.exp(2j * math.pi / m), 0, False)
square, rhombus, triangles = (1, i), (h, h.conjugate()), (1, w)

PATTERNS = {
    "p1": (square, []), "p2": (square, [turn(2)]), "p3": (triangles, [turn(3)]),
    "p4": (square, [turn(4)]), "p6": (triangles, [turn(6)]),
    "pm": (square, [(1, 0, True)]), "pg": (square, [(1, .5, True)]), "cm": (rhombus, [(1, 0, True)]),
    "pmm": (square, [turn(2), (1, 0, True)]), "pmg": (square, [turn(2), (1, .5, True)]),
    "pgg": (square, [turn(2), (1, h, True)]), "cmm": (rhombus, [turn(2), (1, 0, True)]),
    "p3m1": (triangles, [turn(3), (-1, 0, True)]), "p31m": (triangles, [turn(3), (1, 0, True)]),
    "p4m": (square, [turn(4), (1, 0, True)]), "p4g": (square, [turn(4), (1, h, True)]),
    "p6m": (triangles, [turn(6), (1, 0, True)]),
}


def page(reading):
    """The figures that follow belong to this reading."""
    df.HERE = DEVELOPMENTS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def after(g, f):
    """First f, then g."""
    (u, x, o), (v, y, p) = g, f
    return (u * (v.conjugate() if o else v), u * (y.conjugate() if o else y) + x, o != p)


def send(g, z):
    return g[0] * (z.conjugate() if g[2] else z) + g[1]


def modulo(shifts, x):
    """The point of the cell that lies over x."""
    a, b = map(complex, shifts)
    n = a.real * b.imag - a.imag * b.real
    s, t = (x.real * b.imag - x.imag * b.real) / n, (a.real * x.imag - a.imag * x.real) / n
    return (s - math.floor(s + 1e-9)) * a + (t - math.floor(t + 1e-9)) * b


def motions(name):
    """One motion of the pattern for each class modulo the shifts."""
    shifts, gens = PATTERNS[name]
    gens = [(complex(u), complex(x), o) for u, x, o in gens]
    found = [(1 + 0j, 0j, False)]
    same = lambda f, g: f[2] == g[2] and abs(f[0] - g[0]) + abs(f[1] - g[1]) < 1e-6
    for f in found:
        for g in gens:
            k = after(g, f)
            k = (k[0], modulo(shifts, k[1]), k[2])
            if not any(same(k, m) for m in found):
                found.append(k)
    return found


def all_motions(name, reach=5):
    a, b = PATTERNS[name][0]
    return [(u, x + s * a + t * b, o) for u, x, o in motions(name)
            for s in range(-reach, reach + 1) for t in range(-reach, reach + 1)]


def draw(f, name, centre, box, scale, foot, size, mirrors=True):
    """The feet, and the mirrors behind them, that lie in a box about the centre."""
    (X, Y), (W, H) = centre, box
    if mirrors:
        seen = set()
        for u, x, o in all_motions(name):
            d = cmath.sqrt(u)                       # the direction of the line
            if not o or abs((x / d).real) > 1e-6:   # a glide, not a mirror
                continue
            p, ends = x / 2, []
            for z, e, r in ((d.real, p.real, W / 2 / scale), (d.imag, p.imag, H / 2 / scale)):
                if abs(z) > 1e-9:
                    ends += [(s * r - e) / z for s in (1, -1)]
            ends = sorted((p + t * d for t in ends if abs((p + t * d).real) * scale <= W / 2 + .01
                           and abs((p + t * d).imag) * scale <= H / 2 + .01), key=lambda q: (round(q.real, 6), q.imag))
            if len(ends) < 2 or abs(ends[-1] - ends[0]) * scale < 3:
                continue
            line = [n1(c) for q in (ends[0], ends[-1]) for c in (X + scale * q.real, Y - scale * q.imag)]
            if tuple(line) not in seen:
                seen.add(tuple(line))
                f.path("M{} {}L{} {}".format(*line), "x")
    for g in all_motions(name):
        p = send(g, foot)
        px, py = scale * p.real, scale * p.imag
        if abs(px) > W / 2 - size * 17 or abs(py) > H / 2 - size * 17:
            continue
        # The columns: where the steps to the right and downwards go, y pointing down.
        r, s = g[0], g[0] * (i if g[2] else -i)
        m = " ".join(f"{size * c:.3f}".rstrip("0").rstrip(".") for c in (r.real, -r.imag, s.real, -s.imag))
        f.path(FOOT, "b" if g[2] else "a", f' transform="matrix({m} {n1(X + px)} {n1(Y - py)})"')


page("dev.grp.crystal.seventeen.footprints")

# Three rows of steps, walking to the right.
with Fig("snow", 190) as f:
    for y in (35, 95, 155):
        f.path(f"M8 {y}H248", "h", ' stroke-dasharray="4 4"')
        for k in range(6):
            s = 1 if k % 2 else -1
            f.path(FOOT, "b" if k % 2 else "a", f' transform="matrix(0 {.7 * s} .7 0 {28 + 40 * k} {y + 13 * s})"')

# The two ways in which a reflection can move a net of shifts.
with Fig("nets", 150) as f:
    for x0, (a, b), names in ((62, (1, i), ("a", "b")), (192, (h, h.conjugate()), ("c", "d"))):
        S = 36 if names[0] == "a" else 52
        f.path(f"M{x0 - 54} 66H{x0 + 54}", "x")
        for s in range(-4, 5):
            for t in range(-4, 5):
                z = S * (s * a + t * b)
                if abs(z.real) < 54 and abs(z.imag) < 54:
                    f.dot(x0 + z.real, 66 - z.imag, "b", 3)
        for z, n in ((a, names[0]), (b, names[1])):
            z = S * complex(z)
            f.arrow(x0, 66, x0 + z.real, 66 - z.imag, cut=(3, 4))
            f.text(x0 + z.real + 9, 66 - z.imag + (14 if z.imag <= 0 else -5), f"_{n}_")
        f.text(x0, 142, "a rectangle" if names[0] == "a" else "a rhombus")

with Fig("three", 290) as f:
    for n, name in enumerate(("pm", "pg", "cm")):
        draw(f, name, (146, 46 + 97 * n), (212, 84), 54, .21 + .23j, .42)
        f.text(20, 50 + 97 * n, name)

# Squared paper with its centres for quarter turns and half turns.
with Fig("paper", 176) as f:
    S, x0, y0 = 72, 56, 160
    for k in range(3):
        f.line(x0 + S * k, y0 - 2 * S, x0 + S * k, y0, "h")
        f.line(x0, y0 - S * k, x0 + 2 * S, y0 - S * k, "h")
    for s in range(3):
        for t in range(3):
            f.dot(x0 + S * s, y0 - S * t, "a", 5)
            if s < 2 and t < 2:
                f.dot(x0 + S * (s + .5), y0 - S * (t + .5), "c", 5)
    f.text(x0 - 13, y0 + 5, "0")
    f.text(x0 + S / 2 + 13, y0 - S / 2 + 5, "_h_")

# The net of triangles: the corners, the middles of the triangles that point up, and of those that point down.
with Fig("triangles", 184) as f:
    S, x0, y0 = 88, 40, 166
    at = lambda z: (x0 + S * z.real, y0 - S * z.imag)
    e, m = 1 + w, (2 + w) / 3
    for p, q in ((0, 2), (e, e + 1), (0, 2 * e), (1, 1 + e), (2, 2 * e), (1, e)):
        f.line(*at(complex(p)), *at(complex(q)), "h")
    for z in (0, 1, 2, e, e + 1, 2 * e):
        f.dot(*at(complex(z)), "a", 5)
    for z in (m, m + 1, m + e):
        f.dot(*at(z), "c", 5)
    down = (1 + e + 1 + e) / 3
    f.path("M{0} {1}h9v9h-9Z".format(*(n1(c - 4.5) for c in at(down))), "b")
    f.text(x0 - 13, y0 + 5, "0")
    f.text(at(m)[0] + 13, at(m)[1] + 5, "_h_")
    f.text(at(down)[0] - 1, at(down)[1] + 20, "_−h_")



def widest(name):
    """A place for the foot, as far from all its images as possible."""
    a, b = PATTERNS[name][0]
    others = [g for g in all_motions(name, 2) if abs(g[0] - 1) + abs(g[1]) > 1e-6 or g[2]]
    places = [(s * a + t * b) / 24 for s in range(24) for t in range(24)]
    return max(places, key=lambda z: round(min(abs(send(g, z) - z) for g in others), 6))


SCALE = {"p1": 32, "p2": 40, "p3": 48, "p4": 50, "p6": 68, "pm": 40, "pg": 40, "cm": 46, "pmm": 50, "pmg": 48, "pgg": 48,
         "cmm": 66, "p3m1": 72, "p31m": 72, "p4m": 74, "p4g": 70, "p6m": 92}
ROWS = (("p1", "p2", "p3", "p4", "p6"), ("pm", "pg", "cm", "pmm", "pmg", "pgg"), ("cmm", "p3m1", "p31m", "p4m", "p4g", "p6m"))
with Fig("seventeen", 402, 660) as f:
    for r, row in enumerate(ROWS):
        for c, name in enumerate(row):
            x, y = 110 * c + 55 + (55 if r == 0 else 0), 134 * r + 52
            draw(f, name, (x, y), (100, 100), SCALE[name], widest(name), .27)
            f.text(x, y + 68, name, size=16)
