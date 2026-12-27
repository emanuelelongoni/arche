"""Draw the figures of the readings on cohomology, degree and manifolds. Every position that states something is computed.

    python3 tools/reading_figures_cohomology.py
"""
import math

import drill_figures as df
from reading_figures_topology import reading

Fig, n1 = df.Fig, df.n1
S = math.sqrt(3) / 2


def poly(f, pts, k="wash"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


def label(f, p, s, dx=0, dy=0, size=13):
    f.text(p[0] + dx, p[1] + 4.5 + dy, s, size=size)


def turn(c, r, degrees):
    """The point at this angle from the right, against the clock."""
    return c[0] + r * math.cos(math.radians(degrees)), c[1] - r * math.sin(math.radians(degrees))


def hand(f, p, degrees, r=10, k="l"):
    """A short arrow with its middle at p."""
    f.arrow(*turn(p, r, degrees + 180), *turn(p, r, degrees), cut=(0, 0), k=k, head=3.6)


# ---------------------------------------------------------------- What can one measure on a round trip?
reading("dev.top.cohomology.universal.a-day-ahead")

with Fig("clocks", 168) as f:
    P, shows = [(40, 34), (216, 34), (216, 134), (40, 134)], (2, 7, 4, 9)
    for i in range(4):
        p, q = P[i], P[(i + 1) % 4]
        d = shows[(i + 1) % 4] - shows[i]
        f.arrow(*p, *q, cut=(17, 17))
        label(f, ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2), f"{'+' if d > 0 else '−'}{abs(d)}", (0, -18, 0, 18)[i], (12, 0, -12, 0)[i])
    for p, s in zip(P, shows):
        f.raw(f'<circle class="l" cx="{p[0]}" cy="{p[1]}" r="14"/>')
        label(f, p, str(s))

with Fig("north", 212) as f:
    c, r = (128, 106), 78
    names, hours = ("London", "Bombay", "Yokohama", "San Francisco"), (5, 4, 7, 8)
    at = [turn(c, r, 270 + 90 * i) for i in range(4)]
    for i in range(4):
        poly(f, (at[i], at[(i + 1) % 4], c))
    for i in range(4):
        p, q = at[i], at[(i + 1) % 4]
        f.line(*p, *c, "h"); f.arrow(*p, *q, cut=(7, 7))
        m = ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
        label(f, m, f"+{hours[i]}", (m[0] - c[0]) * .32, (m[1] - c[1]) * .32)
        f.dot(*p)
    f.dot(*c, "b")
    for p, s, dx, dy in ((at[0], names[0], 0, 17), (at[1], names[1], 18, -15), (at[2], names[2], 0, -15), (at[3], "San Fr.", -20, -15)):
        label(f, p, s, dx, dy, 12)

with Fig("net", 176) as f:
    u, o = 62, (34, 150)
    at = lambda a, b: (o[0] + u * (a - b / 2), o[1] - u * S * b)
    ok = lambda p: 8 < p[0] < 250 and 8 < p[1] < 172
    P = [(a, b) for b in range(0, 3) for a in range(-1, 6) if ok(at(a, b))]
    for a, b in P:
        for (da, db), v in (((1, 0), 1), ((0, 1), 0), ((1, 1), 1)):
            if (a + da, b + db) in P:
                p, q = at(a, b), at(a + da, b + db)
                m = ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
                part = lambda t: (p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]))
                f.line(*part(.18), *part(.37), "h"); f.arrow(*part(.63), *part(.82), cut=(0, 0), k="h", head=3.4)
                label(f, m, str(v), size=12)
    for a, b in P:
        label(f, at(a, b), str((a + 2 * b) % 7), size=14)

with Fig("ladder", 132) as f:
    for x, s, t, up in ((74, "ℤ", "∂", False), (186, "ℤ", "_δ_", True)):
        label(f, (x, 26), s, size=16); label(f, (x, 106), s, size=16)
        f.arrow(*((x, 106, x, 26) if up else (x, 26, x, 106)), cut=(15, 15))
        label(f, (x, 66), "· 2", 18); label(f, (x, 66), t, -16)
    label(f, (74, 106), "ℤ/2 left", -44, 0, 12); label(f, (186, 26), "ℤ/2 left", 44, 0, 12)
    label(f, (130, 26), "dim 2", 0, 0, 12); label(f, (130, 106), "dim 1", 0, 0, 12)

with Fig("hands", 176) as f:
    c = (128, 88)
    for r, n in ((34, 6), (66, 12)):
        f.raw(f'<circle class="h" cx="{c[0]}" cy="{c[1]}" r="{r}"/>')
        for i in range(n):
            t = 360 / n * i
            hand(f, turn(c, r, t), t + 35, 9)
    f.dot(*c, "b", 3.6)


def ellipse(f, x, y, a, b, k="l", more=""):
    f.raw(f'<ellipse class="{k}" cx="{n1(x)}" cy="{n1(y)}" rx="{n1(a)}" ry="{n1(b)}"{more}/>')


def tyre(f, x, y, a, b):
    """A tyre seen from the side and a little from above."""
    ellipse(f, x, y, a, b, "wash")
    ellipse(f, x, y, a, b, "l", ' fill="none"')
    f.path(f"M{n1(x - .48 * a)} {n1(y - .1 * b)}Q{n1(x)} {n1(y + .5 * b)} {n1(x + .48 * a)} {n1(y - .1 * b)}")
    f.path(f"M{n1(x - .38 * a)} {n1(y + .06 * b)}Q{n1(x)} {n1(y - .4 * b)} {n1(x + .38 * a)} {n1(y + .06 * b)}")


# ---------------------------------------------------------------- What can be multiplied?
reading("dev.top.cohomology.cup.width-and-height")

with Fig("two", 124) as f:
    tyre(f, 60, 62, 54, 28)
    q = (192, 62)
    f.raw(f'<circle class="wash" cx="{q[0]}" cy="{q[1] + 24}" r="24"/>'); f.raw(f'<circle class="l" cx="{q[0]}" cy="{q[1] + 24}" r="24"/>')
    f.path(f"M{q[0] - 24} {q[1] + 24}Q{q[0]} {q[1] + 38} {q[0] + 24} {q[1] + 24}", "h")
    for s in (1, -1):
        f.path(f"M{q[0]} {q[1]}C{q[0] + s * 8} {q[1] - 52} {q[0] + s * 62} {q[1] - 40} {q[0] + s * 46} {q[1] - 14}C{q[0] + s * 38} {q[1]} {q[0] + s * 16} {q[1] - 6} {q[0]} {q[1]}")
    f.dot(*q)

with Fig("cross", 176) as f:
    x, y, a, c, b, d = 52, 144, 100, 62, 54, 62
    for u, v, w, h, k, s in ((0, 0, a, b, "wash", "_ab_"), (a, b, c, d, "wash", "_a_′_b_′"), (a, 0, c, b, None, "_a_′_b_"), (0, b, a, d, None, "_ab_′")):
        if k: f.raw(f'<rect class="{k}" x="{x + u}" y="{y - v - h}" width="{w}" height="{h}"/>')
        label(f, (x + u + w / 2, y - v - h / 2), s)
    f.raw(f'<rect class="l" fill="none" x="{x}" y="{y - b - d}" width="{a + c}" height="{b + d}"/>')
    f.line(x + a, y, x + a, y - b - d, "h"); f.line(x, y - b, x + a + c, y - b, "h")
    for p, s in (((x + a / 2, y + 14), "_a_"), ((x + a + c / 2, y + 14), "_a_′"), ((x - 14, y - b / 2), "_b_"), ((x - 14, y - b - d / 2), "_b_′")): label(f, p, s)

with Fig("span", 150) as f:
    p, q, r = (56, 124), (196, 124), (196, 30)
    f.raw(f'<rect class="wash" x="{p[0]}" y="{r[1]}" width="{q[0] - p[0]}" height="{p[1] - r[1]}"/>')
    f.arrow(*p, *q, cut=(6, 6)); f.arrow(*q, *r, cut=(6, 6)); f.arrow(*p, *r, cut=(6, 6), k="h")
    for t in (p, q, r): f.dot(*t)
    label(f, p, "_v_₀", -14, 8); label(f, q, "_v_₁", 15, 8); label(f, r, "_v_₂", 15, -6)
    label(f, ((p[0] + q[0]) / 2, p[1]), "_a_", 0, 14); label(f, (q[0], (q[1] + r[1]) / 2), "_b_′", 14)

with Fig("kinds", 170) as f:
    u, o = 74, (66, 144)
    at = lambda a, b: (o[0] + u * (a - b / 2), o[1] - u * S * b)
    for a, b in ((0, 0), (1, 0), (1, 1), (2, 1)):
        A, B, C, D = at(a, b), at(a + 1, b), at(a + 1, b + 1), at(a, b + 1)
        poly(f, (A, B, C))
        for p, q in ((A, B), (B, C), (C, D), (D, A), (A, C)): f.line(*p, *q, "h")
        m = lambda *P: (sum(p[0] for p in P) / 3, sum(p[1] for p in P) / 3)
        label(f, m(A, B, C), "1", size=15); label(f, m(A, C, D), "0", size=15)
    A, B, C = at(0, 0), at(1, 0), at(1, 1)
    f.arrow(*A, *B, cut=(4, 5)); f.arrow(*B, *C, cut=(4, 5))
    label(f, A, "_i_", -8, 10); label(f, B, "_i_ + 1", 0, 14); label(f, C, "_i_ + 3", -26, 2)

with Fig("five", 244) as f:
    c = (128, 116)
    inner = [turn(c, 52, 90 - 72 * i) for i in range(5)]
    outer = [turn(c, 102, 54 - 72 * i) for i in range(5)]
    one = {frozenset(e) for e in ((0, 1), (1, 3), (3, 4), (4, "c"), (0, "c"))}
    tris = [({"c": c, i: inner[i], (i + 1) % 5: inner[(i + 1) % 5]}) for i in range(5)] + [({i: inner[i], (i + 1) % 5: inner[(i + 1) % 5], (i + 3) % 5: outer[i]}) for i in range(5)]
    order = [0, 1, 2, 3, 4, "c"]
    count = 0
    for t in tris:
        v = sorted(t, key=order.index)
        assert sum(frozenset(e) in one for e in ((v[0], v[1]), (v[1], v[2]), (v[0], v[2]))) in (0, 2)
        if frozenset(v[:2]) in one and frozenset(v[1:]) in one:
            poly(f, t.values()); count += 1
    assert count == 3
    for t in tris:
        v = list(t)
        for p, q in ((0, 1), (1, 2), (0, 2)):
            thick = frozenset((v[p], v[q])) in one
            (x, y), (z, w) = t[v[p]], t[v[q]]
            f.path(f"M{n1(x)} {n1(y)}L{n1(z)} {n1(w)}", "l" if thick else "h", ' style="stroke-width:3"' if thick else "")
    for t in tris:
        for v, p in t.items(): f.dot(*p, "a", 3)
    for i in range(5):
        x, y = inner[i]
        label(f, (c[0] + (x - c[0]) * 1.24, c[1] + (y - c[1]) * 1.24), str(i), size=12)
        x, y = outer[i]
        label(f, (c[0] + (x - c[0]) * 1.12, c[1] + (y - c[1]) * 1.12), str((i + 3) % 5), size=12)
    label(f, c, "_c_", 9, -9, 12)


# ---------------------------------------------------------------- Why does a closed manifold look the same from both ends?
reading("dev.top.cohomology.duality.mills-and-streams")


def unrolled(u, o):
    """Places of the unrolled tyre, and the middles of its two kinds of fields."""
    at = lambda a, b: (o[0] + u * (a - b / 2), o[1] - u * S * b)
    up = lambda a, b: tuple((p + q + r) / 3 for p, q, r in zip(at(a, b), at(a + 1, b), at(a + 1, b + 1)))
    down = lambda a, b: tuple((p + q + r) / 3 for p, q, r in zip(at(a, b), at(a + 1, b + 1), at(a, b + 1)))
    return at, up, down


with Fig("dual", 178) as f:
    at, up, down = unrolled(64, (92, 146))
    c = at(1, 1)
    ring6 = [up(0, 0), down(1, 0), up(1, 1), down(1, 1), up(0, 1), down(0, 0)]
    poly(f, ring6)
    P = [(0, 0), (1, 0), (2, 1), (2, 2), (1, 2), (0, 1), (1, 1)]
    for i, p in enumerate(P):
        for q in P[i + 1:]:
            if (q[0] - p[0], q[1] - p[1]) in ((1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)): f.line(*at(*p), *at(*q), "h")
    for i, m in enumerate(ring6):
        f.line(*m, *ring6[(i + 1) % 6])
        d = (m[0] - c[0], m[1] - c[1])
        f.line(*m, m[0] + d[0] * .62, m[1] + d[1] * .62)
    for m in ring6: f.dot(*m, "b", 4)
    for p in P: f.dot(*at(*p), "a", 4.6)

with Fig("up", 188) as f:
    at, up, down = unrolled(66, (84, 168))
    for b in range(3):
        for a in (0, 1, 2):
            x, y = a + b // 2, b
            if a < 2: f.line(*at(x, y), *at(x + 1, y), "h")
            if b < 2:
                for q in ((x, y + 1), (x + 1, y + 1)):
                    if 20 < at(*q)[0] < 236: f.line(*at(x, y), *at(*q), "h")
            f.dot(*at(x, y), "a", 3.6)
    way = [up(1, 0), down(1, 0), up(1, 1), down(1, 1)]
    way = [((way[0][0] + 8), 180)] + way + [(way[-1][0] - 8, 10)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in way), "l", ' style="stroke-width:3;stroke-linejoin:round"')
    f.arrow(*way[-2], *way[-1], cut=(0, 0), head=6)

with Fig("push", 150) as f:
    c = (128, 78)
    P = [turn(c, 62, 60 * i) for i in range(6)]
    M = [turn(c, 36, 30 + 60 * i) for i in range(6)]
    for p in P: f.line(*c, *p, "h")
    poly(f, M, "wash"); poly(f, M, "h")
    f.arrow(*P[3], *c, cut=(6, 6)); f.arrow(*c, *P[0], cut=(6, 6))
    A, B = ((c[0] - 31, c[1]), (c[0] + 31, c[1]))
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in [A, M[2], M[1], M[0], B]), "l", ' style="stroke-width:3;stroke-linejoin:round"')
    f.dot(*c)
    for p in P: f.dot(*p, "a", 3.6)

with Fig("bridge", 176) as f:
    v = [(42, 146), (214, 146), (128, 22)]
    m = (128, 102)
    mid = lambda p, q: ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
    poly(f, v)
    f.line(*v[0], *v[1], "h"); f.line(*v[0], *v[2], "h"); f.arrow(*v[1], *v[2], cut=(7, 7), head=5)
    f.path(f"M{v[1][0]} {v[1][1]}L{v[2][0]} {v[2][1]}", "l", ' style="stroke-width:2.6"')
    for p, q in ((0, 2), (1, 2)): f.line(*mid(v[p], v[q]), *m, "h")
    f.path(f"M128 146L128 102", "l", ' style="stroke-width:2.6"')
    for p, q in ((0, 1), (0, 2), (1, 2)): f.dot(*mid(v[p], v[q]), "c", 4)
    f.dot(*m, "b")
    for p, s, dx, dy in zip(v, ("_v_₀", "_v_₁", "_v_₂"), (-14, 15, 0), (6, 6, -13)): f.dot(*p); label(f, p, s, dx, dy)
    label(f, m, "mill", 24, 6, 12); label(f, (128, 146), "bridge", 0, 15, 12)

with Fig("wall", 168) as f:
    c = (128, 84)
    P = [turn(c, 70, 90 + 72 * i) for i in range(5)]
    M = [tuple((c[k] + P[i][k] + P[(i + 1) % 5][k]) / 3 for k in (0, 1)) for i in range(5)]
    poly(f, M)
    for i in range(5): f.line(*c, *P[i], "h"); f.line(*P[i], *P[(i + 1) % 5], "h")
    for i in range(5): f.line(*M[i], *M[(i + 1) % 5])
    for p in M: f.dot(*p, "b", 4)
    f.dot(*c)


# ---------------------------------------------------------------- What can integrals of differential forms detect?
reading("dev.ana.forms.winding.tongs-around-a-cable")
THICK = ' style="stroke-width:3;stroke-linejoin:round"'


def through(f, pts, k="l", more=""):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), k, more)


with Fig("tongs", 176) as f:
    c = (112, 96)
    for r in (22, 38, 53):
        for i in range(12 if r > 30 else 8):
            t = 360 / (12 if r > 30 else 8) * i
            hand(f, turn(c, r, t), t + 90, 53 / r * 4 + 2, "h")
    through(f, [(128 + 78 * math.cos(math.radians(t)), 90 - 66 * math.sin(math.radians(t)) * (1 + .12 * math.cos(math.radians(2 * t)))) for t in range(0, 361, 6)], "l", THICK)
    f.dot(*c, "a", 6)

with Fig("step", 164) as f:
    o = (24, 140)
    for t in (18, 40): f.line(*o, *turn(o, 226, t), "h")
    for r in (92, 196):
        through(f, [turn(o, r, 18 + 22 * i / 12) for i in range(13)], "l", THICK)
        f.arrow(*turn(o, r, 38.6), *turn(o, r, 40), cut=(0, 0), head=5)
    f.dot(*o)
    label(f, turn(o, 50, 29), "_φ_"); label(f, o, "wire", 2, 14, 12)

with Fig("film", 168) as f:
    x, y, w = 74, 22, 112
    f.raw(f'<rect class="wash" x="{x}" y="{y}" width="{w}" height="{w}"/>')
    for i in (1, 2, 3): f.line(x + w * i / 4, y, x + w * i / 4, y + w, "h")
    f.arrow(x, y + w, x, y, cut=(0, 0)); f.arrow(x + w, y + w, x + w, y, cut=(0, 0))
    f.arrow(x, y + w, x + w, y + w, cut=(0, 0)); f.arrow(x, y, x + w, y, cut=(0, 0))
    label(f, (x, y + w / 2), "_γ_₀", -16); label(f, (x + w, y + w / 2), "_γ_₁", 17)
    label(f, (x + w / 2, y + w), "_s_", 0, 15); label(f, (x, y), "_t_", -12, 4)

with Fig("star", 164) as f:
    o = (108, 96)
    rim = [turn(o, 56 + 16 * math.cos(math.radians(3 * t - 30)) + 9 * math.sin(math.radians(2 * t)), t) for t in range(0, 361, 6)]
    poly(f, rim); through(f, rim, "h")
    p, q = turn(o, 58, 18), turn(o, 58, 42)
    f.arrow(*o, *p, cut=(5, 6)); f.arrow(*p, *q, cut=(5, 6)); f.arrow(*q, *o, cut=(6, 6))
    f.dot(*o); f.dot(*p, "b"); f.dot(*q, "b")
    label(f, o, "0", -11, 6); label(f, p, "_p_", 12, 4); label(f, q, "_q_", 4, -13)

with Fig("unroll", 168) as f:
    x, y, u = 20, 20, 72
    for i in range(4): f.line(x + u * i, 14, x + u * i, 132, "h" if i in (0, 3) else "l")
    f.raw(f'<rect class="wash" x="{x + u}" y="14" width="{u}" height="118"/>')
    for i in range(3):
        for r in (36, 74, 112):
            f.arrow(x + u * i + 8, r, x + u * (i + 1) - 8, r, cut=(0, 0), k="l" if r == 74 else "h")
    for i, s in enumerate(("0", "1")): label(f, (x + u * (i + 1), 132), s, 0, 14)
    label(f, (x + u * 2.5, 132), "_θ_", 0, 14); label(f, (244, 40), "_ϱ_")


# ---------------------------------------------------------------- How often is a point covered?
reading("dev.top.degree.degree.needle-through-the-cloth")

with Fig("side", 168) as f:
    d = "M24 138C70 138 176 128 176 100C176 74 84 88 84 62C84 34 190 60 232 138"
    f.line(14, 140, 242, 140, "h")
    f.path(d, "l", THICK)
    f.arrow(130, 14, 130, 158, cut=(0, 0), k="h", head=5)
    ends = lambda t, a, b, c, e: (1 - t) ** 3 * a + 3 * (1 - t) ** 2 * t * b + 3 * (1 - t) * t * t * c + t ** 3 * e
    got = []
    for A, B, C, D in (((24, 138), (70, 138), (176, 128), (176, 100)), ((176, 100), (176, 74), (84, 88), (84, 62)), ((84, 62), (84, 34), (190, 60), (232, 138))):
        lo, hi = 0, 1
        for _ in range(40):
            m = (lo + hi) / 2
            if (ends(m, A[0], B[0], C[0], D[0]) - 130) * (ends(0, A[0], B[0], C[0], D[0]) - 130) > 0: lo = m
            else: hi = m
        got.append(ends(lo, A[1], B[1], C[1], D[1]))
    for y, s in zip(got, ("+", "−", "+")):
        f.dot(130, y); label(f, (130, y), s, 13, -9)
    f.dot(24, 138, "b"); f.dot(232, 138, "b")
    label(f, (130, 10), "_p_", 12, 4)

with Fig("over", 158) as f:
    f.path("M30 122L150 122Q196 122 196 98Q196 76 150 76L62 76L30 122Z", "wash")
    f.path("M30 122L150 122Q196 122 196 98Q196 76 150 76L62 76", "l", THICK)
    for x, y, s in ((96, 122, 1), (118, 76, -1)):
        f.arrow(x, y, x, y - 30 * s, cut=(3, 0))
    label(f, (96, 122), "+", 12, -14); label(f, (118, 76), "−", 12, 16)
    label(f, (196, 98), "fold", 22, 0, 12)

with Fig("way", 172) as f:
    c = (128, 88)
    f.raw(f'<circle class="wash" cx="{c[0]}" cy="{c[1]}" r="62"/>'); f.raw(f'<circle class="h" cx="{c[0]}" cy="{c[1]}" r="62"/>')
    a = 200
    e = lambda t: (c[0] + 62 * math.cos(math.radians(a)) * math.cos(t) + 26 * math.cos(math.radians(a - 90)) * math.sin(t), c[1] - 62 * math.sin(math.radians(a)) * math.cos(t) - 26 * math.sin(math.radians(a - 90)) * math.sin(t))
    p, q = e(0), e(math.pi)
    through(f, [e(math.pi * i / 24) for i in range(25)], "l", THICK)
    d = (e(.02)[0] - p[0], e(.02)[1] - p[1]); n = math.hypot(*d)
    f.arrow(*p, p[0] + d[0] / n * 40, p[1] + d[1] / n * 40, cut=(4, 0), head=5)
    f.dot(*p); f.dot(*q, "b")
    label(f, p, "_x_", -13, -4); label(f, q, "−_x_", 17, -4); label(f, (p[0] + d[0] / n * 40, p[1] + d[1] / n * 40), "_v_(_x_)", -22, 4)


# ---------------------------------------------------------------- What do the zeros of a field add up to?
reading("dev.top.intersections.poincare-hopf.calm-places")

with Fig("kinds", 276) as f:
    fields = (("1", (68, 62), lambda t: t), ("1", (196, 62), lambda t: t + 90), ("−1", (68, 200), lambda t: -t), ("2", (196, 200), lambda t: 2 * t))
    for n, c, way in fields:
        for r, k in ((24, 8), (46, 12)):
            for i in range(k):
                t = 360 / k * i + (15 if r > 30 else 0)
                hand(f, turn(c, r, t), way(t), 8)
        f.dot(*c)
        label(f, c, n, 0, 64, 14)

with Fig("cut", 156) as f:
    x, y, w, h = 40, 18, 90, 118
    for i in range(2):
        a = x + w * i
        f.raw(f'<rect class="wash" x="{a}" y="{y}" width="{w}" height="{h}"/><rect class="h" x="{a}" y="{y}" width="{w}" height="{h}"/>')
        l, r, t, b = a + 9, a + w - 9, y + 9, y + h - 9
        f.path(f"M{l} {t}L{l} {b}L{r} {b}L{r} {t}L{l} {t}", "l")
        for p, q in (((l, y + 50), (l, y + 66)), ((a + 38, b), (a + 54, b)), ((r, y + 66), (r, y + 50)), ((a + 54, t), (a + 38, t))):
            f.arrow(*p, *q, cut=(0, 0), head=5)
    f.dot(x + 42, y + 58); f.dot(x + w + 48, y + 62)

with Fig("middles", 214) as f:
    A, B, C = (20, 184), (236, 184), (104, 20)
    mid = lambda *p: (sum(q[0] for q in p) / len(p), sum(q[1] for q in p) / len(p))
    G = mid(A, B, C)
    poly(f, (A, B, C))
    along = lambda p, q, s: (p[0] + (q[0] - p[0]) * s, p[1] + (q[1] - p[1]) * s)
    for p, q in ((A, B), (B, C), (C, A)):
        m = mid(p, q)
        f.line(*p, *q, "l")
        for e in (p, q): f.arrow(*along(e, m, .4), *along(e, m, .62), cut=(0, 0), head=6)
        f.arrow(*m, *G, cut=(7, 8), head=6)
    for p in (A, B, C): f.arrow(*p, *G, cut=(9, 9), k="h", head=5)
    for p in (A, B, C): f.dot(*p, "a", 5)
    for p in (mid(A, B), mid(B, C), mid(C, A)): f.dot(*p, "b", 4)
    f.dot(*G, "a", 4)

with Fig("cornered", 206) as f:
    P = [(20, 182), (238, 182), (110, 18)]
    poly(f, P, "h")
    way = []
    for i, p in enumerate(P):
        q, o = P[(i + 1) % 3], P[(i - 1) % 3]
        a = math.degrees(math.atan2(p[1] - o[1], o[0] - p[0])); b = math.degrees(math.atan2(p[1] - q[1], q[0] - p[0]))
        if a < b: a += 360
        if a - b > 180: a -= 360
        arc = [turn(p, 36, a + (b - a) * k / 12) for k in range(13)]
        way += arc
        m = turn(p, 20, (a + b) / 2); label(f, m, "_α_" + "₁₂₃"[i], 0, 4, 12)
    poly(f, way); through(f, way + way[:1], "l", THICK)
    for i in range(3):
        p, q = way[13 * i + 12], way[(13 * i + 13) % 39]
        s = lambda t: (p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t)
        f.arrow(*s(.5), *s(.56), cut=(0, 0), head=7)


# ---------------------------------------------------------------- What are charts for?
reading("dev.geo.manifolds.regular-value.four-bars")


def bars(f, o, u, alpha, a, b, c, d, side=1):
    """The mechanism with the angle alpha of the crank; returns A, P, Q, D on the picture."""
    P = (a * math.cos(math.radians(alpha)), a * math.sin(math.radians(alpha)))
    s = math.hypot(P[0] - d, P[1])
    g = math.acos(max(-1, min(1, (c * c + s * s - b * b) / (2 * c * s))))
    t = math.atan2(P[1], P[0] - d) - side * g
    Q = (d + c * math.cos(t), c * math.sin(t))
    at = [(o[0] + u * x, o[1] - u * y) for x, y in ((0, 0), P, Q, (d, 0))]
    through(f, (at[0], at[3]), "h", THICK)
    through(f, at, "l", THICK)
    for i, p in enumerate(at): f.dot(*p, "b" if i in (0, 3) else "a", 5)
    return at


def between(p, q, s=.5): return (p[0] + (q[0] - p[0]) * s, p[1] + (q[1] - p[1]) * s)


with Fig("bars", 168) as f:
    A, P, Q, D = bars(f, (48, 138), 28, 70, 2, 5, 4, 5)
    label(f, between(A, P), "_a_", -12, 0); label(f, between(P, Q), "_b_", -4, -13); label(f, between(Q, D), "_c_", 13, 4); label(f, between(A, D), "_d_", 0, 15)
    label(f, A, "_A_", -12, 8); label(f, D, "_D_", 14, 8); label(f, P, "_P_", -9, -11); label(f, Q, "_Q_", 12, -8)

with Fig("stop", 160) as f:
    A, P, Q, D = bars(f, (78, 130), 28, 120, 3, 3, 4, 5)
    label(f, A, "_A_", -4, 17); label(f, D, "_D_", 12, 10); label(f, P, "_P_", -10, -10); label(f, Q, "_Q_", 8, -13)

with Fig("diagonal", 168) as f:
    A, P, Q, D = bars(f, (48, 138), 28, 70, 2, 5, 4, 5)
    poly(f, (A, P, D)); through(f, (P, D), "l", ' style="stroke-dasharray:5 4"')
    for p in (P, D): f.dot(*p, "a" if p == P else "b", 5)
    label(f, between(P, D, .55), "_s_", -6, 13); label(f, A, "_A_", -12, 8); label(f, D, "_D_", 14, 8); label(f, P, "_P_", -9, -11); label(f, Q, "_Q_", 12, -8)

with Fig("sheets", 150) as f:
    ys = (22, 48, 74, 100)
    for x, left, right in ((38, ((0, 1), (2, 3)), ((0, 2), (1, 3))), (162, ((0, 1), (2, 3)), ((0, 1), (2, 3)))):
        w = 62
        for y in ys: through(f, ((x, y), (x + w, y)), "l", THICK)
        for pairs, e, s in ((left, x, -1), (right, x + w, 1)):
            for i, j in pairs:
                r = (12 if j - i == 1 else 18 + 10 * i) * s
                f.path(f"M{e} {ys[i]}C{e + r * 1.3} {ys[i]} {e + r * 1.3} {ys[j]} {e} {ys[j]}", "l", THICK)
        f.arrow(x, 122, x + w, 122, cut=(0, 0), k="h", head=5); label(f, (x + w / 2, 122), "_s_", 0, 14)

with Fig("cross", 236) as f:
    x, y, w = 24, 14, 208
    f.raw(f'<rect class="h" x="{x}" y="{y}" width="{w}" height="{w}"/>')
    on = lambda a, b: (x + w * ((a + 180) % 360) / 360, y + w - w * ((b + 180) % 360) / 360)
    through(f, ((x, y + w), (x + w, y)), "l", THICK)
    run = []
    for t in range(0, 361, 4):
        k = math.radians(t); u = math.asin(.6 * math.sin(k))
        run.append((math.degrees(u - k), math.degrees(u + k)))
    piece = []
    for a, b in run:
        p = on(a, b)
        if piece and math.dist(piece[-1], p) > 60:
            through(f, piece, "l", THICK); piece = []
        piece.append(p)
    through(f, piece, "l", THICK)
    f.dot(*on(0, 0), "a", 5)
    for p in ((x, y), (x + w, y), (x, y + w), (x + w, y + w)): f.dot(*p, "a", 5)
