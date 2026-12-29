"""Draw the figures of the readings on coverings (inquiry coverings).

Every point is computed, and what a caption says is checked where it can be. Run `python3 tools/reading_figures_coverings.py`.
"""
import cmath
import itertools
import math

import drill_figures as df
from reading_figures_loops import head, turns
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1
TAU = math.tau


def e(t):
    return cmath.exp(1j * TAU * t)


def dashes(f, pts, k="l"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k, ' stroke-dasharray="4 4"')


def bow(p, q, lift, m=24):
    """A bent wire from p to q, as a list of points."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    c = ((p[0] + q[0]) / 2 - dy * lift, (p[1] + q[1]) / 2 + dx * lift)
    return [tuple((1 - t) ** 2 * p[i] + 2 * t * (1 - t) * c[i] + t * t * q[i] for i in (0, 1)) for t in (k / m for k in range(m + 1))]


def knob(p, way, r=11, m=30):
    """A ring at the knot p that hangs in the direction way."""
    c = (p[0] + r * math.cos(way), p[1] + r * math.sin(way))
    return [(c[0] - r * math.cos(way + TAU * k / m), c[1] - r * math.sin(way + TAU * k / m)) for k in range(m + 1)]


def then(p, q):
    return tuple(q[i] for i in p)


# ---------------------------------------------------------------- What can be lifted?
reading("dev.top.coverings.homotopy-lifting.ant-and-shadow")
X = lambda t: 128 + 62 * math.cos(TAU * t)
D = lambda t: 15 * math.sin(TAU * t)

with Fig("ant", 196) as f:
    H = lambda t: 126 - 46 * t + D(t)
    curve(f, [(X(k / 60), 168 + D(k / 60)) for k in range(61)], "h")
    curve(f, [(X(k / 60), H(k / 60)) for k in range(121)])
    f.dot(X(0), H(0), "c", 4.5); f.dot(X(2), H(2), "c", 4.5)
    t = 1.36
    dashed(f, X(t), H(t) + 6, X(t), 162 + D(t), "h")
    f.dot(X(t), H(t), "a", 5.5); f.dot(X(t), 168 + D(t), "b", 5)
    f.text(X(0) + 16, H(0) + 5, "0"); f.text(X(2) + 16, H(2) + 5, "2")

with Fig("endless", 214) as f:
    H = lambda t: 142 - 42 * t + D(t)
    curve(f, [(X(k / 60), 190 + D(k / 60)) for k in range(61)], "h")
    curve(f, [(X(k / 60), H(k / 60)) for k in range(-10, 190)], "h")
    arc = [.17 + .16 * k / 12 for k in range(13)]
    for storey in range(3):
        curve(f, [(X(t + storey), H(t + storey)) for t in arc]); f.dot(X(.25 + storey), H(.25 + storey), "a", 4)
    curve(f, [(X(t), 190 + D(t)) for t in arc]); f.dot(X(.25), 190 + D(.25), "b", 4.5)

with Fig("graph", 214) as f:
    P = lambda x: x ** 3 - 3 * x
    S = lambda x, w: (128 + 46 * x, 107 - 26 * w)
    f.line(12, 107, 244, 107, "h"); f.line(128, 10, 128, 204, "h")
    for w in (2, -2):
        dashed(f, 14, S(0, w)[1], 242, S(0, w)[1], "h")
    curve(f, [S(x / 50, P(x / 50)) for x in range(-111, 112)])
    level = 1.0
    zs = [2 * math.cos((math.acos(level / 2) + TAU * k) / 3) for k in range(3)]
    f.line(14, S(0, level)[1], 242, S(0, level)[1], "h")
    for z in zs:
        assert abs(P(z) - level) < 1e-12
        f.dot(*S(z, level), "a", 4.5)
    f.dot(*S(-1, 2), "b", 5); f.dot(*S(1, -2), "b", 5)
    f.text(236, S(0, 2)[1] - 6, "2"); f.text(236, S(0, -2)[1] - 6, "−2"); f.text(236, S(0, level)[1] - 6, "_w_")

# ---------------------------------------------------------------- What does a loop do to the points above it?
reading("dev.top.coverings.criterion.two-impossible-roots")
S = lambda z: (128 + 34 * z.real, 86 - 34 * z.imag)

with Fig("cut", 172) as f:
    walk = [3.1 * math.cos(TAU * k / 90) + 1.75j * math.sin(TAU * k / 90) for k in range(90)]
    assert turns([z - 2 for z in walk]) == turns([z + 2 for z in walk]) == 1
    curve(f, [S(z) for z in walk + walk[:1]], "h")
    f.line(*S(-2 + 0j), *S(2 + 0j)); f.dot(*S(-2 + 0j), "b", 4.5); f.dot(*S(2 + 0j), "b", 4.5)
    f.text(*(c + d for c, d in zip(S(-2 + 0j), (0, 20))), "−2"); f.text(*(c + d for c, d in zip(S(2 + 0j), (0, 20))), "2")
    p = S(walk[0])
    f.dot(*p, "a", 5)
    head(f, *p, p[0] + 20, p[1]); head(f, *p, p[0] - 20, p[1])

ZIG = [-2 + 0j, -1.3 + 1j, -.5 - .9j, .4 + 1.1j, 1.1 - .7j, 2 + 0j]
with Fig("zigzag", 128) as f:
    S = lambda z: (128 + 44 * z.real, 62 - 40 * z.imag)
    curve(f, [S(z) for z in ZIG])
    f.dot(*S(ZIG[0]), "b", 4.5); f.dot(*S(ZIG[-1]), "b", 4.5)
    f.text(S(ZIG[0])[0] - 18, 67, "−2"); f.text(S(ZIG[-1])[0] + 14, 67, "2")

with Fig("move", 168) as f:
    S = lambda z: (128 + 36 * z.real, 84 - 36 * z.imag)
    walk = [(2.75 + .3 * math.cos(3 * TAU * k / 120)) * math.cos(TAU * k / 120) + 1j * (1.75 + .25 * math.sin(2 * TAU * k / 120)) * math.sin(TAU * k / 120) for k in range(120)]
    along = [a + (b - a) * k / 10 for a, b in zip(ZIG, ZIG[1:]) for k in range(11)]
    assert {turns([z - c for z in walk]) for c in along} == {1}
    curve(f, [S(z) for z in ZIG], "h")
    curve(f, [S(z) for z in walk + walk[:1]])
    c = ZIG[2] + .45 * (ZIG[3] - ZIG[2])
    for k in range(0, 120, 15):
        f.line(*S(c), *S(walk[k]), "h")
    f.dot(*S(c), "a", 5); f.text(S(c)[0] + 13, S(c)[1] + 14, "_c_")

# ---------------------------------------------------------------- Where do coverings come from?
reading("dev.top.sheets.rotations.belt")
with Fig("belt", 104) as f:
    N = 60
    up = [(18 + 220 * k / N, 52 - 27 * math.cos(TAU * k / N) - 7 * math.sin(TAU * k / N)) for k in range(N + 1)]
    lo = [(18 + 220 * k / N, 52 + 27 * math.cos(TAU * k / N) + 7 * math.sin(TAU * k / N)) for k in range(N + 1)]
    for k in range(0, N + 1, 3):
        f.line(*up[k], *lo[k], "h")
    curve(f, up); curve(f, lo, "h")
    f.dot(*up[0], "a", 4.5); f.dot(*up[-1], "a", 4.5)

with Fig("lines", 236) as f:
    c, r = (128, 62), 48
    ring(f, *c, r, "h")
    curve(f, [(c[0] + r * math.cos(math.pi * k / 40), c[1] - r * math.sin(math.pi * k / 40)) for k in range(41)])
    f.dot(c[0] + r, c[1], "a", 5); f.dot(c[0] - r, c[1], "b", 5)
    d = (128, 172)
    for k in range(6):
        z = cmath.exp(1j * math.pi * k / 6)
        f.line(d[0] - r * z.real, d[1] + r * z.imag, d[0] + r * z.real, d[1] - r * z.imag, "l" if k == 0 else "h")
    head(f, *[d[i] + (r + 6) * v for i, v in enumerate((math.cos(.2), -math.sin(.2)))], *[d[i] + (r + 6) * v for i, v in enumerate((math.cos(.5), -math.sin(.5)))])

# ---------------------------------------------------------------- Can one unfold a space until no loop is left?
reading("dev.top.coverings.universal.map-of-walks")
with Fig("screens", 184) as f:
    U = 54
    P = lambda x, y: (20 + U * x, 172 - U * y)
    for k in range(5):
        f.line(*P(k, 0), *P(k, 3), "h")
    for k in range(4):
        f.line(*P(0, k), *P(4, k), "h")
    o = (.3, .35)
    for x, y in itertools.product(range(4), range(3)):
        f.dot(*P(x + o[0], y + o[1]), "c", 3.6)
    curve(f, bow(P(*o), P(2 + o[0], 1 + o[1]), -.18)); curve(f, bow(P(*o), P(1 + o[0], 2 + o[1]), .2))
    f.dot(*P(*o), "a", 5); f.dot(*P(2 + o[0], 1 + o[1]), "b", 5); f.dot(*P(1 + o[0], 2 + o[1]), "b", 5)

with Fig("copy", 190) as f:
    def plate(y, k):
        f.raw(f'<ellipse class="wash" cx="150" cy="{y}" rx="42" ry="13"/>'); f.dot(150, y, k, 4)
    for y, bend in ((24, -.16), (62, 0), (100, .16)):
        plate(y, "b"); curve(f, bow((34, 62), (150, y), bend), "h")
    f.dot(34, 62, "a", 5)
    dashed(f, 150, 120, 150, 146, "h")
    plate(164, "b"); f.text(206, 169, "_U_")

with Fig("tent", 150) as f:
    top = (128, 14)
    base = [(128 + 82 * math.cos(TAU * k / 60), 122 + 16 * math.sin(TAU * k / 60)) for k in range(61)]
    curve(f, base)
    for k in range(0, 60, 5):
        f.line(*base[k], *top, "h")
    for s in (.35, .7):
        curve(f, [(x + s * (top[0] - x), y + s * (top[1] - y)) for x, y in base], "h")
    f.dot(*top, "a", 5)

with Fig("rings", 172) as f:
    for n in range(1, 15):
        ring(f, 46 + 76 / n, 86, 76 / n, "l" if n < 6 else "h")
    ring(f, 46, 86, 34, "h")
    f.dot(46, 86, "a", 5)

# ---------------------------------------------------------------- How do coverings match subgroups?
reading("dev.top.coverings.classification.twelve-ways")
with Fig("three", 100) as f:
    for i, rule in enumerate((lambda a, b: a % 2, lambda a, b: b % 2, lambda a, b: (a + b) % 2)):
        x0 = 12 + 82 * i
        for a, b in itertools.product(range(5), repeat=2):
            if rule(a, b) == 0:
                f.raw(f'<rect class="wash" x="{n1(x0 + 14 * a)}" y="{n1(76 - 14 * b)}" width="14" height="14"/>')
        for k in range(6):
            f.line(x0 + 14 * k, 20, x0 + 14 * k, 90, "h"); f.line(x0, 20 + 14 * k, x0 + 70, 20 + 14 * k, "h")
        assert sum(rule(a, b) == 0 for a, b in itertools.product(range(4), repeat=2)) == 8


def net(f, at, a, b, names, away, r=11):
    """Knots with wires a (full) and b (dashed); away gives the direction in which rings hang."""
    for g, draw, lift in ((a, curve, .13), (b, dashes, .13)):
        for i, j in enumerate(g):
            draw(f, knob(at[i], away[i]) if i == j else bow(at[i], at[j], lift))
    for i, p in enumerate(at):
        f.dot(*p, "a", 5)
        q = names[i]
        f.text(*q[1:], q[0])


ROW = [(56, 62), (128, 62), (200, 62)]
with Fig("sheets", 176) as f:
    net(f, ROW, (1, 0, 2), (0, 2, 1), [("1", 56, 90), ("2", 128, 90), ("3", 200, 90)], [math.pi, 0, 0])
    f.text(92, 42, "_a_"); f.text(164, 42, "_b_"); f.text(20, 66, "_b_"); f.text(236, 66, "_a_")
    dashed(f, 128, 100, 128, 124, "h")
    curve(f, knob((128, 148), math.pi, 15)); dashes(f, knob((128, 148), 0, 15)); f.dot(128, 148, "b", 5)
    f.text(86, 152, "_a_"); f.text(170, 152, "_b_")

# ---------------------------------------------------------------- How many loops does a net of wires have?
reading("dev.top.coverings.graph-free.spider-on-a-cube")
CUBE = [(60 + 92 * (p & 1) + 36 * (p >> 1 & 1), 168 - 92 * (p >> 2) - 30 * (p >> 1 & 1)) for p in range(8)]
EDGES = [(p, p ^ b) for p in range(8) for b in (1, 2, 4) if p < p ^ b]
TREE = {(0, 4), (1, 5), (2, 6), (3, 7), (0, 1), (1, 3), (2, 3)}
with Fig("cube", 186) as f:
    assert len(EDGES) == 12 and TREE <= set(EDGES)
    seen = {0}
    for _ in range(8):
        seen |= {q for a, b in TREE for p, q in ((a, b), (b, a)) if p in seen}
    assert seen == set(range(8)) and len(TREE) == 7
    for p, q in EDGES:
        (f.line if (p, q) in TREE else lambda *c: dashed(f, *c))(*CUBE[p], *CUBE[q])
    for p in CUBE:
        f.dot(*p, "a", 4.5)

with Fig("fourfold", 236) as f:
    WAY = {1: (1, 0), -1: (-1, 0), 2: (0, -1), -2: (0, 1)}
    knots = []

    def grow(p, last, size, depth):
        for l, (dx, dy) in WAY.items():
            if l != -last:
                q = (p[0] + dx * size, p[1] + dy * size)
                (f.line if abs(l) == 1 else lambda *c: dashed(f, *c, "l"))(*p, *q)
                knots.append((q, depth))
                if depth < 4:
                    grow(q, l, size / 2, depth + 1)
    grow((128, 118), 0, 56, 1)
    assert len({(round(x, 6), round(y, 6)) for (x, y), _ in knots}) == len(knots) == 4 + 12 + 36 + 108
    for p, d in knots:
        if d < 4:
            f.dot(*p, "b", [0, 3.6, 2.6, 1.8][d])
    f.dot(128, 118, "a", 5)

with Fig("row", 176) as f:
    a, b = (1, 0, 2), (0, 2, 1)
    assert 2 * 3 - 3 + 1 == 4
    net(f, ROW, a, b, [("1", 56, 90), ("2", 128, 90), ("3", 200, 90)], [math.pi, 0, 0])
    dashed(f, 128, 100, 128, 124, "h")
    curve(f, knob((128, 148), math.pi, 15)); dashes(f, knob((128, 148), 0, 15)); f.dot(128, 148, "b", 5)

# ---------------------------------------------------------------- Are the sheets of a covering alike?
reading("dev.top.coverings.deck.no-rule-for-the-roots")
with Fig("row", 104) as f:
    # around 2 the roots 0 and −√3 are exchanged, around −2 the roots 0 and √3
    net(f, ROW, (1, 0, 2), (0, 2, 1), [("−√3", 56, 90), ("0", 128, 90), ("√3", 200, 90)], [math.pi, 0, 0])
    f.text(92, 42, "_a_"); f.text(164, 42, "_b_"); f.text(20, 66, "_b_"); f.text(236, 66, "_a_")

with Fig("triangle", 190) as f:
    at = [(128 + 70 * math.sin(TAU * k / 3), 104 - 70 * math.cos(TAU * k / 3)) for k in range(3)]
    for i in range(3):
        p, q = at[i], at[(i + 1) % 3]
        one, two = bow(p, q, -.16), bow(p, q, .1)
        curve(f, one); dashes(f, two)
        for w in (one, two):
            head(f, *w[11], *w[13])
    for i, p in enumerate(at):
        f.dot(*p, "a", 5)
        f.text(128 + 88 * math.sin(TAU * i / 3), 109 - 88 * math.cos(TAU * i / 3), str(i + 1))

# ---------------------------------------------------------------- Can one add sheets until all are alike?
reading("dev.top.sheets.closure.all-lists")
W = cmath.exp(1j * TAU / 3)
with Fig("six", 224) as f:
    S = lambda z: (128 + 54 * z.real, 112 - 54 * z.imag)
    u = 1.6 * cmath.exp(.35j)
    g = lambda v: v ** 3 + v ** -3
    points = [W ** k * v for v in (u, 1 / u) for k in range(3)]
    assert max(abs(g(v) - g(u)) for v in points) < 1e-9
    ring(f, 128, 112, 54 * 1.6, "h"); ring(f, 128, 112, 54 / 1.6, "h"); f.dot(128, 112, "c", 3.4)
    for half in (points[:3], points[3:]):
        curve(f, [S(v) for v in half + half[:1]], "h")
    for v in points:
        f.dot(*S(v), "a", 5)
    f.text(S(u)[0] + 14, S(u)[1] - 2, "_u_"); f.text(S(1 / u)[0] + 4, S(1 / u)[1] + 20, "1/_u_")

with Fig("hexagon", 302) as f:
    a, b = (1, 0, 2), (0, 2, 1)
    order = [(0, 1, 2)]
    while len(order) < 6:
        order.append(then(order[-1], a if len(order) % 2 else b))
    assert len(set(order)) == 6 and then(order[-1], b) == order[0]
    at = [(128 + 76 * math.sin(TAU * k / 6), 108 - 76 * math.cos(TAU * k / 6)) for k in range(6)]
    for i in range(6):
        p, q = at[i], at[(i + 1) % 6]
        for lift in (.14, -.14):
            (curve if i % 2 == 0 else dashes)(f, bow(p, q, lift))
    for i, p in enumerate(at):
        f.dot(*p, "a", 5)
        f.text(128 + 102 * math.sin(TAU * i / 6), 113 - 96 * math.cos(TAU * i / 6), "".join(str(k + 1) for k in order[i]))
    dashed(f, 128, 218, 128, 238, "h")
    low = [(x, y + 198) for x, y in ROW]
    net(f, low, a, b, [("1", 56, 288), ("2", 128, 288), ("3", 200, 288)], [math.pi, 0, 0])

# ---------------------------------------------------------------- What do coverings, field extensions and actions have in common?
reading("dev.top.coverings.equivalence.two-lists")
with Fig("lists", 250) as f:
    ROWS = [("_u_", 6), ("_u_ + 1/_u_", 3), ("ω_u_ + 1/(ω_u_)", 3), ("ω²_u_ + 1/(ω²_u_)", 3), ("_u_³", 2), ("_w_", 1)]
    f.text(36, 16, "subgroup", size=11); f.text(126, 16, "field", size=11); f.text(214, 16, "covering", size=11)
    for i, (field, n) in enumerate(ROWS):
        y = 42 + 38 * i
        size = 6 // n
        for k in range(size):
            f.dot(36 + 8 * (k - (size - 1) / 2), y, "a", 3)
        f.text(126, y + 4, f"ℂ({field})", size=11)
        for k in range(n):
            f.line(186, y + 4.6 * (k - (n - 1) / 2), 242, y + 4.6 * (k - (n - 1) / 2))
