"""Draw the new figures of the readings raised in the lane "pictures". Positions are computed from the mathematics.

    python3 tools/reading_figures_raise_pictures.py
"""
import math
from fractions import Fraction as Q

import drill_figures as df

DEVELOPMENTS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def page(reading):
    """The figures that follow belong to this reading."""
    df.HERE = DEVELOPMENTS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def mix(*pairs):
    """The average of points with the given weights."""
    return tuple(sum(w * p[i] for w, p in pairs) for i in range(len(pairs[0][1])))


def poly(f, pts, k):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


def label(f, p, s, dx=0, dy=-11, anchor="middle", size=None):
    f.text(p[0] + dx, p[1] + dy, s, anchor, size)


def beyond(f, p, q, back, on, k="h"):
    """The line through p and q, longer on both sides by the given parts of pq."""
    f.line(*mix((1 + back, p), (-back, q)), *mix((-on, p), (1 + on, q)), k)


# ---------------------------------------------------------------- what lies between two points, and between many?
page("dev.geo.between.hull.the-dog-is-home")

A, B, C, E = (6, 2, 2), (2, 6, 2), (2, 2, 6), (0, 7, 3)
START, END, T = (4, 3, 3), (1, 5, 4), (1, 4, 5)
needed = lambda d: tuple(Q(x - 2, 4) for x in d)          # the weights of A, B, C
for d in (START, END, T):
    assert mix(*zip(needed(d), (A, B, C))) == d


def on_map(unit, left, foot):
    """Shares to places: red at the left, green at the top, blue at the right."""
    return lambda s: (left + unit * (s[1] / 2 + s[2]), foot - unit * s[1] * math.sqrt(3) / 2)


# Four parts of D and one of A face three parts of B and two of C.
with Fig("across", 104) as f:
    assert [4 * d + a for d, a in zip(END, A)] == [3 * b + 2 * c for b, c in zip(B, C)]
    f.line(128, 6, 128, 98, "h")
    for x0, row in ((16, "DDDDA"), (144, "BBBCC")):
        for i, s in enumerate(row):
            x = x0 + 9 + 20 * i
            f.raw(f'<circle class="{"wash" if s in "DB" else "c"}" cx="{x}" cy="46" r="9"/>')
            f.text(x, 51, f"_{s}_", size=14)
    f.text(65, 88, "left", size=13); f.text(193, 88, "right", size=13)

# The three weights while D drifts.
with Fig("drift", 190) as f:
    at = lambda t, w: (40 + 176 * float(t), 128 - 132 * float(w))
    f.line(*at(0, 0), *at(1.06, 0), "h"); f.line(*at(0, -.34), *at(0, .86), "h")
    for w, s in ((Q(1, 2), "½"), (Q(0), "0")):
        label(f, at(0, w), s, -12, 5, size=14)
    for i, s in enumerate("ABC"):
        f.line(*at(0, needed(START)[i]), *at(1, needed(END)[i]))
        label(f, at(1, needed(END)[i]), f"_{s}_", 13, 5)
    off = Q(2, 3)
    assert (1 - off) * needed(START)[0] + off * needed(END)[0] == 0
    f.dot(*at(off, 0), "b", 3.8); label(f, at(off, 0), "⅔", 4, -11, size=14)

# The same drift on the map.
with Fig("map", 176) as f:
    at = on_map(36, -34, 208)
    a, b, c = map(at, (A, B, C))
    poly(f, (a, b, c), "wash"); beyond(f, b, c, .3, .12); beyond(f, a, b, .1, .1); beyond(f, a, c, .12, .12)
    p, q = at(START), at(END)
    f.arrow(*p, *q)
    z = mix((1 / 3, p), (2 / 3, q)); w = mix((7 / 12, b), (5 / 12, c)); assert math.dist(z, w) < 1e-9
    f.dot(*z, "b", 3.8); f.dot(*p, "c"); f.dot(*q, "c")
    for v, s, o in ((a, "_A_", (-3, 20)), (b, "_B_", (-15, 2)), (c, "_C_", (-8, 20))):
        f.dot(*v); label(f, v, s, *o)
    label(f, q, "_Q_", 14, 4); label(f, p, "_P_", -14, 5)

# Seven countries and the signs of the weights of A, B, C.
with Fig("countries", 214) as f:
    a, b, c = (86, 150), (128, 77), (170, 150)
    beyond(f, a, b, .75, .7); beyond(f, b, c, .7, .75); beyond(f, a, c, .9, .9)
    for v, s, o in ((a, "_A_", (-4, -11)), (b, "_B_", (15, 5)), (c, "_C_", (4, -11))):
        f.dot(*v); label(f, v, s, *o)
    for w, s in (((.34, .33, .33), "+++"), ((-.62, .81, .81), "−++"), ((.79, -.5, .71), "+−+"), ((.81, .81, -.62), "++−"), ((1.7, -.35, -.35), "+−−"), ((-.34, 1.68, -.34), "−+−"), ((-.35, -.35, 1.7), "−−+")):
        assert abs(sum(w) - 1) < 1e-9 and "".join("+" if x > 0 else "−" for x in w) == s
        x, y = mix(*zip(w, (a, b, c)))
        f.text(x, y + 5, " ".join(s), size=17)

# Five lamps, switched on one after the other, with their amounts.
with Fig("one-by-one", 190) as f:
    lamps = [((30, 150), 2), ((66, 34), 2), ((176, 22), 2), ((228, 96), 3), ((150, 166), 3)]
    m, total = lamps[0]
    poly(f, [p for p, _ in lamps], "wash")
    names = ["_M_₂", "_M_₃", "_M_₄", "_M_₅"]
    off = [(-14, 2), (-2, -10), (12, -6), (14, 10)]
    for (p, n), s, o in zip(lamps[1:], names, off):
        new = mix((total / (total + n), m), (n / (total + n), p)); total += n
        f.line(*new, *p, "h"); f.line(*m, *new)
        f.dot(*new, "b", 3.8); label(f, new, s, *o, size=14)
        m = new
    whole = mix(*((n / total, p) for p, n in lamps)); assert math.dist(m, whole) < 1e-9
    for i, ((p, _), o) in enumerate(zip(lamps, ((-12, 18), (-10, -10), (6, -9), (12, -8), (12, 18)))):
        f.dot(*p); label(f, p, "_P_" + "₁₂₃₄₅"[i], *o, size=14)

# A line through C and E, and T beyond it.
with Fig("meter", 186) as f:
    reading = lambda s: 2 * s[2] - 3 * s[0]
    assert [reading(s) for s in (A, B, C, E, T)] == [-14, -2, 6, 6, 7]
    at = on_map(28, -14, 214)
    a, b, c, e, t = map(at, (A, B, C, E, T))
    poly(f, (a, b, e, c), "wash"); beyond(f, e, c, .15, .1)
    for v, s, o in ((a, "_A_", (-4, 20)), (b, "_B_", (-13, 2)), (c, "_C_", (-14, 19)), (e, "_E_", (-12, 0))):
        f.dot(*v); label(f, v, s, *o)
    f.dot(*t, "c"); label(f, t, "_T_", 13, 0)

# A point Z of the circle, and lamps that all read less.
with Fig("border", 180) as f:
    O, r = (122, 100), 72
    Z = (O[0], O[1] - r)
    f.raw(f'<circle class="wash" cx="{O[0]}" cy="{O[1]}" r="{r}"/>'); f.raw(f'<circle class="l" fill="none" cx="{O[0]}" cy="{O[1]}" r="{r}"/>')
    f.line(30, Z[1], 214, Z[1], "h")
    lamps = [(math.cos(w) * r, math.sin(w) * r) for w in map(math.radians, (62, 118, 200, 250, 335))]
    pts = [(O[0] + x, O[1] - y) for x, y in lamps]
    poly(f, pts, "l")
    for p in pts:
        f.dot(*p)
    f.dot(*Z, "c"); label(f, Z, "_Z_", 0, -10)

# Seven lamps evenly on the circle, and the disc that they surely show.
with Fig("seven-lamps", 172) as f:
    O, r, n = (128, 86), 76, 7
    pts = [(O[0] + r * math.sin(2 * math.pi * k / n), O[1] - r * math.cos(2 * math.pi * k / n)) for k in range(n)]
    inner = r * math.cos(math.pi / n); assert abs(math.dist(O, mix((.5, pts[0]), (.5, pts[1]))) - inner) < 1e-9
    f.raw(f'<circle class="h" fill="none" cx="{O[0]}" cy="{O[1]}" r="{r}"/>'); f.raw(f'<circle class="wash" cx="{O[0]}" cy="{O[1]}" r="{n1(inner)}"/>')
    poly(f, pts, "l")
    for p in pts:
        f.dot(*p)

# The region of all colours (CIE 1931, 2 degrees): the weights of the pure lights with respect to the three lamps of the tables.
PURE = {
    380: (.1741, .0050), 420: (.1714, .0051), 440: (.1644, .0109), 450: (.1566, .0177), 460: (.1440, .0297), 465: (.1355, .0399), 470: (.1241, .0578),
    475: (.1096, .0868), 480: (.0913, .1327), 485: (.0687, .2007), 490: (.0454, .2950), 495: (.0235, .4127), 500: (.0082, .5384), 505: (.0039, .6548),
    510: (.0139, .7502), 515: (.0389, .8120), 520: (.0743, .8338), 525: (.1142, .8262), 530: (.1547, .8059), 540: (.2296, .7543), 550: (.3016, .6923),
    560: (.3731, .6245), 570: (.4441, .5547), 580: (.5125, .4866), 590: (.5752, .4242), 600: (.6270, .3725), 620: (.6915, .3083), 700: (.7347, .2653)}
SCREEN = [(.64, .33), (.30, .60), (.15, .06)]
shares = lambda p: (p[0], p[1], 1 - p[0] - p[1])
assert math.dist(mix((-.41, SCREEN[0]), (.64, SCREEN[1]), (.77, SCREEN[2])), PURE[490]) < .003
assert all(min(shares(p)) > -1e-9 for p in [*PURE.values(), *SCREEN])


def region(f, at):
    """All colours."""
    poly(f, [at(shares(p)) for p in PURE.values()], "wash")
    poly(f, [at(shares(p)) for p in PURE.values()], "l")


with Fig("all-colours", 208) as f:
    at = on_map(232, -2, 200)
    region(f, at)
    r, g, b = (at(shares(p)) for p in SCREEN)
    poly(f, (r, g, b), "l")
    for v, s, o in ((r, "_R_", (24, 3)), (g, "_G_", (0, -10)), (b, "_B_", (-29, -16))):
        f.dot(*v); label(f, v, s, *o)
    d = at(shares(PURE[490])); f.dot(*d, "c"); label(f, d, "490", 20, 5, size=14)

with Fig("three-around", 222) as f:
    at = on_map(232, 12, 211)
    region(f, at)
    corners = [at(s) for s in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    poly(f, corners, "h")
    for v in corners:
        f.dot(*v, "c")
