"""Draw the figures of the reading on random lozenge tilings. The tiling is drawn by lot, every other position is computed.

    python3 tools/reading_figures_lozenges.py

The points (t, x) and the three kinds of lozenges are those of the atom comb.lozenges.hexagon: kind 0 has an
upright short diagonal, kind 1 one that falls to the right, kind 2 one that rises.
"""
import math
import random
from fractions import Fraction

import drill_figures as df

n1 = df.n1
df.HERE = df.HERE.parents[2] / "library/developments/dev.comb.lozenges.triangle.no-one-arranged/figures"
H = math.sqrt(3) / 2
FILL = ("var(--sun-soft)", "var(--canopy)", "var(--moss)")
LINE = ("var(--sun)", "var(--canopy)", "var(--moss)")


def by_lot(n, seed):
    """The walkers of a tiling of the regular hexagon, w[t][i], by coupling from the past: every tiling has the same chance."""
    past, back = [], 1
    while True:
        while len(past) < back:
            past.append(random.Random(f"{seed} {len(past)}").getrandbits((2 * n - 1) * n))
        low = [[i + max(0, t - n) for i in range(n)] for t in range(2 * n + 1)]
        high = [[i + min(n, t) for i in range(n)] for t in range(2 * n + 1)]
        for coins in reversed(past):
            for w in (low, high):
                toss = coins
                for t in range(1, 2 * n):
                    before, here, after = w[t - 1], w[t], w[t + 1]
                    for i in range(n):
                        if toss & 1:
                            v = min(before[i] + 1, after[i])
                            here[i] = v if i == n - 1 else min(v, here[i + 1] - 1)
                        else:
                            v = max(before[i], after[i] - 1)
                            here[i] = v if i == 0 else max(v, here[i - 1] + 1)
                        toss >>= 1
        if low == high:
            return low
        back *= 2


def lozenges(n, w):
    """(kind, corners) of all lozenges of a tiling of the regular hexagon with the side n."""
    for t in range(2 * n):
        for x, y in zip(w[t], w[t + 1]):
            yield (1 if y > x else 2), [(t, x), (t + 1, y), (t + 1, y + 1), (t, x + 1)]
    for t in range(1, 2 * n):
        for x in range(max(0, t - n), n + min(n, t)):
            if x not in w[t]:
                yield 0, [(t, x), (t + 1, x + 1), (t, x + 1), (t - 1, x)]


class Hexagon:
    """The regular hexagon with the side n, centred at (cx, cy), one unit being `one` long."""

    def __init__(self, f, n, cx, cy, one):
        self.f, self.n, self.one = f, n, one
        self.at = lambda t, x: (cx + one * H * (t - n), cy - one * (x - t / 2 - n / 2))

    def way(self, points, end="Z"):
        return "M" + "L".join(f"{n1(u)} {n1(v)}" for u, v in (self.at(*p) for p in points)) + end

    def edge(self):
        n = self.n
        self.f.path(self.way([(0, 0), (0, n), (n, 2 * n), (2 * n, 2 * n), (2 * n, n), (n, 0)]), "l")

    def tiles(self, w, pale=1.0):
        for kind in range(3):
            d = "".join(self.way(c) for k, c in lozenges(self.n, w) if k == kind)
            self.f.raw(f'<path d="{d}" style="fill:{FILL[kind]};stroke:var(--air);stroke-width:.9" opacity="{pale}"/>')


with df.Fig("lot", 600, 720) as f:
    # The hexagon is drawn with an upright side at the left and at the right.
    Hexagon(f, 20, 360, 300, 14.6).tiles(by_lot(20, "nobody"))

with df.Fig("kinds", 104) as f:
    KINDS = (("upright", [(0, -.5), (1, .5), (0, .5), (-1, -.5)], (0, 2)),
             ("falling", [(-.5, -1), (.5, 0), (.5, 1), (-.5, 0)], (3, 1)),
             ("rising", [(-.5, -.5), (.5, -.5), (.5, .5), (-.5, .5)], (0, 2)))
    for k, (name, corners, short) in enumerate(KINDS):
        cx = 44 + 84 * k
        at = [f"{n1(cx + 40 * H * t)} {n1(42 - 40 * (x - t / 2))}" for t, x in corners]
        f.raw(f'<path d="M{"L".join(at)}Z" style="fill:{FILL[k]};stroke:var(--ink-4);stroke-width:.8"/>')
        ink = "var(--air)" if k == 1 else "var(--ink)"
        f.raw(f'<path d="M{at[short[0]]}L{at[short[1]]}" stroke-dasharray="4 3" style="stroke:{ink};stroke-width:1.8"/>')
        f.text(cx, 100, name)

with df.Fig("walkers", 268) as f:
    n = 5
    w = by_lot(n, "walk 3")
    h = Hexagon(f, n, 128, 134, 25)
    h.tiles(w, 0.42)
    h.edge()
    for i in range(n):
        points = [h.at(t, w[t][i] + 0.5) for t in range(2 * n + 1)]
        f.path("M" + "L".join(f"{n1(u)} {n1(v)}" for u, v in points), "l", ' style="stroke:var(--ink-2);stroke-width:2.2"')
        for u, v in points:
            f.raw(f'<circle cx="{n1(u)}" cy="{n1(v)}" r="2.6" style="fill:var(--ink-2)"/>')

with df.Fig("waves", 200) as f:
    # d - 2h cos θ for 0 ≤ θ ≤ π, and the share of the angles where it is at most l.
    d, h, l = 1.0, 0.5, 0.75
    X, Y = (lambda th: 30 + 196 * th / math.pi), (lambda v: 172 - 74 * v)
    cut = math.acos((d - l) / (2 * h))
    f.raw(f'<rect class="wash" x="30" y="{n1(Y(2.1))}" width="{n1(X(cut) - 30)}" height="{n1(172 - Y(2.1))}"/>')
    f.path("M" + "L".join(f"{n1(X(math.pi * i / 60))} {n1(Y(d - 2 * h * math.cos(math.pi * i / 60)))}" for i in range(61)), "l")
    f.line(30, 172, 232, 172, "h")
    f.line(30, 172, 30, Y(2.1), "h")
    f.path(f"M30 {n1(Y(l))}H232", "x")
    f.dot(X(cut), Y(l), "b", 4)
    f.text(18, Y(l) + 5, "_ℓ_")
    f.text(30, 190, "0")
    f.text(226, 190, "π")
    f.text(X(cut), 190, "_θ_")

with df.Fig("products", 268) as f:
    n = 4
    h = Hexagon(f, n, 128, 134, 31)
    p = (3.2, 4.3)
    h.edge()
    (u, v) = h.at(*p)
    cx, cy = h.at(n, n)
    inner = 31 * n * H
    for k, (a, b) in enumerate(((1, 0), (.5, -H), (.5, H))):
        far = (u - cx) * a + (v - cy) * b
        ends = [(u + a * (s * inner - far), v + b * (s * inner - far)) for s in (1, -1)]
        f.raw(f'<path d="M{n1(ends[0][0])} {n1(ends[0][1])}L{n1(ends[1][0])} {n1(ends[1][1])}" style="fill:none;stroke:{LINE[k]};stroke-width:2.4"/>')
    f.dot(u, v, "m", 5)


def upright(n):
    """The chances that the segments of the middle line are short diagonals, exactly, by the lowest n eigenvectors."""
    m = 2 * n
    w = [Fraction(math.comb(m - 1, x)) ** 2 for x in range(m)]
    walker = [Fraction(0)] * m
    for k in range(n):
        lam, g = k * (4 * n - 1 - k), [Fraction(1)]
        for x in range(m - 1):
            B, E = (m - 1 - x) ** 2, x * x
            g.append(((B + E - lam) * g[x] - (E * g[x - 1] if x else 0)) / B)
        size = sum(a * b * b for a, b in zip(w, g))
        walker = [s + a * b * b / size for s, a, b in zip(walker, w, g)]
    assert sum(walker) == n
    return [1 - s for s in walker]


with df.Fig("profile", 214) as f:
    # Up the middle line of the hexagon, from its centre to the corner. The distance r is measured so that the circle has the radius 1.
    R = 2 / math.sqrt(3)
    X, Y = (lambda r: 28 + 214 * r / R), (lambda p: 182 - 160 * p)
    f.line(28, 182, 246, 182, "h")
    f.line(28, 182, 28, 16, "h")
    f.path(f"M{n1(X(1))} 182V16", "h", ' stroke-dasharray="3 4"')
    limit = lambda r: 1 if r >= 1 else math.acos(1 - 2 / (4 - 3 * r * r)) / math.pi
    f.path("M" + "L".join(f"{n1(X(R * i / 120))} {n1(Y(limit(R * i / 120)))}" for i in range(121)), "x")
    n = 20
    for x, p in list(enumerate(upright(n)))[n:]:
        f.dot(X((x + .5 - n) / n * R), Y(float(p)), "m", 2.7)
    for y, s in ((0, "0"), (1, "1"), (Fraction(1, 3), "⅓")):
        f.text(16, Y(float(y)) + 5, s)
    f.text(28, 202, "centre", "start", 12)
    f.text(X(1), 202, "flat", size=12)

with df.Fig("room", 268) as f:
    n = 8
    Hexagon(f, n, 128, 134, 15.6).tiles([[i + min(t, n) for i in range(n)] for t in range(2 * n + 1)])

with df.Fig("valley", 440, 720) as f:
    # The tiling of the opening, and for each height on its middle line the numbers from (2 - 2ξ)² to 4, filled up to 3.
    n, one, cy = 20, 10, 206
    h = Hexagon(f, n, 186, cy, one)
    h.tiles(by_lot(n, "nobody"))
    X, Y = (lambda v: 416 + 64 * v), (lambda xi: cy - one * n * (xi - 1))
    floor = lambda top: [(X((2 - 2 * xi) ** 2), Y(xi)) for xi in (1 - math.sqrt(top) / 2 + math.sqrt(top) * i / 80 for i in range(81))]
    way = lambda points: "M" + "L".join(f"{n1(u)} {n1(v)}" for u, v in points) + "Z"
    f.raw(f'<path d="{way(floor(4))}" style="fill:var(--moss);opacity:.28"/>')
    f.raw(f'<path d="{way(floor(3))}" style="fill:var(--canopy)"/>')
    f.line(186, cy - n * one, 186, cy + n * one, "x")
    for s in (1, -1):
        y = cy - s * one * n * H
        f.path(f"M30 {n1(y)}H{n1(X(4))}", "l", ' stroke-dasharray="5 5"')
    f.line(X(0), cy + n * one, X(4), cy + n * one, "h")
    for v in (0, 3, 4):
        f.text(X(v), cy + n * one + 26, str(v), size=20)

with df.Fig("tilt", 350, 720) as f:
    # An equilateral triangle with the side 1, tilted by the angle with the sine r, above its shadow, and the shadow seen from above.
    K, UP, KIND_OF = 128, math.radians(72), (0, 1, 2)
    for k, r in enumerate((0, .8, 1)):
        cx, cos = 120 + 240 * k, math.sqrt(1 - r * r)
        g = (math.cos(UP), math.sin(UP))  # the direction up the slope
        low, high = [(0.0, 0.0)], [0.0]
        for i in range(3):
            e = (math.cos(2 * math.pi * i / 3), math.sin(2 * math.pi * i / 3))
            along = e[0] * g[0] + e[1] * g[1]
            low.append(tuple(low[-1][j] + e[j] - (1 - cos) * along * g[j] for j in (0, 1)))
            high.append(high[-1] + r * along)
        assert max(map(abs, (*low[3], high[3]))) < 1e-9
        for i in range(3):
            assert abs(math.dist(low[i], low[i + 1]) ** 2 + (high[i + 1] - high[i]) ** 2 - 1) < 1e-9
        mid = [sum(p[j] for p in low[:3]) / 3 for j in (0, 1)]
        low = [(p[0] - mid[0], p[1] - mid[1]) for p in low]
        lift = .62 - sum(high[:3]) / 3
        flat = [(cx + K * (x + .25 * y), 172 - K * .34 * y) for x, y in low]
        air = [(u, v - K * (z + lift)) for (u, v), z in zip(flat, high)]
        true = [(cx + K * x, 290 - K * y) for x, y in low]
        way = lambda points: "M" + "L".join(f"{n1(u)} {n1(v)}" for u, v in points) + "Z"
        f.raw(f'<path d="{way(flat[:3])}" style="fill:var(--ink-4);stroke:var(--ink-4);stroke-width:2;opacity:.45"/>')
        for (u, v), (_, top) in zip(flat[:3], air):
            f.path(f"M{n1(u)} {n1(v)}V{n1(top)}", "h", ' stroke-dasharray="3 4"')
        f.raw(f'<path d="{way(air[:3])}" style="fill:var(--sun-soft);stroke:none;opacity:.9"/>')
        for points in (air, true):
            for i in KIND_OF:
                (a, b), (c, d) = points[i], points[i + 1]
                if points is true and r == 1 and math.dist((a, b), (c, d)) == max(math.dist(true[j], true[j + 1]) for j in KIND_OF):
                    # The flat triangle: its longest side lies on the two others, so it is drawn beside them.
                    along = math.dist((a, b), (c, d))
                    u, v = 6 * (b - d) / along, 6 * (c - a) / along
                    a, b, c, d = a + u, b + v, c + u, d + v
                f.raw(f'<path d="M{n1(a)} {n1(b)}L{n1(c)} {n1(d)}" stroke-linecap="round" style="fill:none;stroke:{LINE[i]};stroke-width:3.4"/>')


with df.Fig("slope", 176) as f:
    # Half a ball from the side, and the cardboard that touches it at the distance r from the axis.
    R, r, cx, cy = 104, .68, 128, 158
    c = math.sqrt(1 - r * r)
    u, v = cx + R * r, cy - R * c
    f.raw(f'<path class="wash" d="M{cx - R} {cy}A{R} {R} 0 0 1 {cx + R} {cy}Z"/>')
    f.path(f"M{cx - R} {cy}A{R} {R} 0 0 1 {cx + R} {cy}", "l")
    f.line(cx - R - 14, cy, cx + R + 14, cy, "h")
    f.path(f"M{cx} {cy}V{cy - R}", "h", ' stroke-dasharray="3 4"')
    f.path(f"M{cx} {n1(v)}H{n1(u)}", "h", ' stroke-dasharray="3 4"')
    f.path(f"M{cx} {cy}L{n1(u)} {n1(v)}", "l")
    f.raw(f'<path d="M{n1(u - 42 * c)} {n1(v - 42 * r)}L{n1(u + 42 * c)} {n1(v + 42 * r)}" stroke-linecap="round" style="fill:none;stroke:var(--sun);stroke-width:4"/>')
    a = math.asin(r)
    f.path(f"M{cx} {cy - 34}A34 34 0 0 1 {n1(cx + 34 * r)} {n1(cy - 34 * c)}", "l")
    f.text(cx + 48 * math.sin(a / 2), cy - 48 * math.cos(a / 2) + 5, "_α_")
    f.text((cx + u) / 2, v - 7, "_r_")

with df.Fig("ball", 640, 720) as f:
    # Equilateral triangles on a ball, seen from above. Each was laid on the top and then slid straight down to its place.
    R, cx, cy = 268, 360, 320
    at = lambda p: f"{n1(cx + R * p[0])} {n1(cy - R * p[1])}"
    polar = lambda s, deg: (s * math.cos(math.radians(deg)), s * math.sin(math.radians(deg)))
    SIDES = [polar(1, 0), polar(1, 240), polar(1, 120)]  # at right angles to the upright, the falling and the rising sides
    for k, kind in enumerate((2, 0, 1, 2, 0, 1)):
        a, b = polar(1, 60 * k), polar(1, 60 * k + 60)
        f.raw(f'<path d="M{at(a)}L{at(polar(1 / H, 60 * k + 30))}L{at(b)}A{R} {R} 0 0 1 {at(a)}Z" style="fill:{FILL[kind]}"/>')
    f.raw(f'<circle cx="{cx}" cy="{cy}" r="{R}" class="l"/>')
    parts = {0: "", 1: "", 2: ""}
    for ring, many in enumerate((1, 6, 12, 18, 24, 24, 24)):
        r = math.sin(math.radians(13 * ring))
        for j in range(many):
            p = polar(r, 360 * (j + .5 * (ring % 2)) / many)
            g = polar(1, 360 * (j + .5 * (ring % 2)) / many)
            squeeze = lambda q: tuple(q[i] - (1 - math.sqrt(1 - r * r)) * (q[0] * g[0] + q[1] * g[1]) * g[i] for i in (0, 1))
            # The corner i lies opposite to the side i.
            corner = [squeeze(polar(.122, d)) for d in (90, 330, 210)]
            u = [1 - (p[0] * e[0] + p[1] * e[1]) ** 2 for e in SIDES]
            for i in range(3):
                x, y, z = corner[i], corner[(i + 1) % 3], corner[(i + 2) % 3]
                v, w = u[(i + 1) % 3], u[(i + 2) % 3]
                got = ((y[0] - x[0]) * (z[0] - x[0]) + (y[1] - x[1]) * (z[1] - x[1])) / (math.dist(x, y) * math.dist(x, z))
                assert abs(got - (v + w - u[i]) / (2 * math.sqrt(v * w))) < 1e-9
                kite = [x, [(x[m] + y[m]) / 2 for m in (0, 1)], (0, 0), [(x[m] + z[m]) / 2 for m in (0, 1)]]
                parts[i] += "M" + "L".join(at((p[0] + q[0], p[1] + q[1])) for q in kite) + "Z"
    for i, d in parts.items():
        f.raw(f'<path d="{d}" style="fill:{FILL[i]};stroke:var(--ink-4);stroke-width:.7"/>')
