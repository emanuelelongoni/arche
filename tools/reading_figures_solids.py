"""Draw the figures of the readings on larger groups. Positions are computed.

    python3 tools/reading_figures_solids.py [name of a reading, or a part of it]
"""
import itertools
import math

from reading_figures_alternating import Fig, reading
from reading_figures_centres import view

PHI = (1 + math.sqrt(5)) / 2
CUBE = list(itertools.product((1, -1), repeat=3))
TET = [(1, 1, 1), (-1, 1, -1), (1, -1, -1), (-1, -1, 1)]


def sheet(ox, oy, s, turned=28, tilt=.42):
    def at(p, k=1.0):
        u, v, _ = view([k * x for x in p], turned, tilt)
        return ox + s * u, oy - s * v
    return at


def edges(points):
    pairs = [(math.dist(p, q), p, q) for p, q in itertools.combinations(points, 2)]
    m = min(d for d, *_ in pairs)
    return [(p, q) for d, p, q in pairs if d < m + 1e-6]


def draw(f, at, points, k="l"):
    for p, q in edges(points):
        f.line(*at(p), *at(q), k)


def axis(f, at, p, a=1.4, b=1.4, k="x"):
    f.line(*at(p, -b), *at(p, a), k)


def middle(p, q):
    return tuple((x + y) / 2 for x, y in zip(p, q))


if reading("dev.grp.zoo.a4-tetrahedron.half-a-group"):
    with Fig("axes", 178) as f:
        for n, (ox, what) in enumerate(((64, "corner"), (192, "edges"))):
            at = sheet(ox, 92, 31, 62, .3)
            draw(f, at, TET)
            if what == "corner":
                axis(f, at, TET[0], 1.5, .75)
            else:
                axis(f, at, middle(TET[0], TET[1]), 2.0, 2.0)
            for i, v in enumerate(TET):
                x, y = at(v, 1.27)
                f.text(x + (12 if what == "corner" and i == 0 else 0), y + 5, str(i + 1), size=13)
    with Fig("inside", 196) as f:
        top, bottom = (128, 18), (128, 184)
        four, twos = (52, 72), [(16, 128), (52, 128), (88, 128)]
        threes = [(134, 104), (168, 104), (202, 104), (236, 104)]
        for p in twos:
            f.line(*four, *p); f.line(*p, *bottom)
        f.line(*top, *four)
        for p in threes:
            f.line(*top, *p); f.line(*p, *bottom)
        for p, n in ((top, 12), (four, 4), (bottom, 1), *((p, 2) for p in twos), *((p, 3) for p in threes)):
            f.raw(f'<circle class="c" cx="{p[0]}" cy="{p[1]}" r="12.5"/>')
            f.text(p[0], p[1] + 4.5, str(n), size=13)

if reading("dev.grp.zoo.s4-cube.painted-faces"):
    with Fig("five", 112) as f:
        for ox, p, a in ((44, (0, 0, 1), 1.75), (128, (1, -1, 1), 1.45), (212, (1, 0, 1), 1.6)):
            at = sheet(ox, 56, 24)
            draw(f, at, CUBE)
            axis(f, at, p, a, a)
    with Fig("marks", 78) as f:
        for n, ox in enumerate((26, 77, 128, 179, 230)):
            at = sheet(ox, 40, 14)
            draw(f, at, CUBE, "h")
            if n == 0: axis(f, at, (0, 0, 1), 1.8, 1.8)
            if n == 1: axis(f, at, (1, -1, 1), 1.4, 1.4)
            if n == 2: axis(f, at, (1, 0, 1), 1.6, 1.6)
            if n == 3:
                for p in ((1, 0, 0), (0, 1, 0), (0, 0, 1)): axis(f, at, p, 1.7, 1.7)
            if n == 4: draw(f, at, TET, "x")

if reading("dev.grp.zoo.a5-icosahedron.five-colours"):
    ico = [q for s in (1, -1) for t in (1, -1) for q in ((0, s, t * PHI), (s, t * PHI, 0), (t * PHI, 0, s))]
    with Fig("triple", 206) as f:
        at = sheet(128, 104, 46, 24, .3)
        draw(f, at, ico, "h")
        c = PHI ** 2 / 3
        draw(f, at, [tuple(c * x for x in p) for p in CUBE])
        for p in ((1, 0, 0), (0, 1, 0), (0, 0, 1)): axis(f, at, p, PHI * 1.18, PHI * 1.18)

if reading("dev.grp.zoo.gl2-f3-acts-on-four-lines.one-of-two"):
    with Fig("plane", 178) as f:
        at = lambda x, y: (128 + 52 * x, 88 - 52 * y)
        for (x, y), n, k in (((1, 0), 1, "l"), ((0, 1), 2, "l"), ((1, 1), 3, "x"), ((1, -1), 4, "x")):
            f.line(*at(-1.32 * x, -1.32 * y), *at(1.32 * x, 1.32 * y), k)
            u, v = at(1.5 * x, 1.5 * y)
            f.text(u + (0 if x else 13), v + (5 if x else 14), f"_L_{'₁₂₃₄'[n - 1]}", size=14)
        for x in (-1, 0, 1):
            for y in (-1, 0, 1): f.dot(*at(x, y), "a")

if reading("dev.grp.linear.points-and-hyperplanes.seven-committees"):
    with Fig("plane", 190) as f:
        c = lambda d, r=84: (128 + r * math.cos(math.radians(d)), 112 - r * math.sin(math.radians(d)))
        P = {1: c(90), 2: c(210), 4: c(330), 7: (128, 112)}
        P[3], P[5], P[6] = middle(P[1], P[2]), middle(P[1], P[4]), middle(P[2], P[4])
        for a, b in ((1, 2), (1, 4), (2, 4), (1, 6), (2, 5), (4, 3)): f.line(*P[a], *P[b])
        f.raw('<circle class="l" cx="128" cy="112" r="42"/>')
        for n, (x, y) in P.items():
            f.raw(f'<circle class="c" cx="{x:.1f}" cy="{y:.1f}" r="12"/>')
            f.text(x, y + 4.5, str(n), size=13)
