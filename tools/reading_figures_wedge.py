"""Draw the figures of the readings on products of vectors and on alternating forms. What the figures state is computed.

    python3 tools/reading_figures_wedge.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / f"dev.lin.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def iso(s, cx, cy):
    """A point of space on the page, seen from above and in front."""
    return lambda x, y, z=0: (cx + (y - x) * 0.87 * s, cy + (x + y) * 0.45 * s - z * s)


def way(ps, closed=False):
    return "M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in ps) + ("Z" if closed else "")


SOFT = ' style="fill:var(--ink-5);fill-opacity:.3;stroke:var(--ink-5);stroke-width:1"'
SHEET = ' style="fill:var(--moss-soft);fill-opacity:.85"'

# ---------------------------------------------------------------- a sheet and three shadows
folder("wedge.two.three-shadows")
v, w = (1, 2, 0), (0, 2, 3)
p = [v[i] * w[j] - v[j] * w[i] for i, j in ((0, 1), (0, 2), (1, 2))]
assert p == [2, 3, 6]
with Fig("room", 250) as f:
    P = iso(24, 74, 158)
    c = [(0, 0, 0), v, tuple(a + b for a, b in zip(v, w)), w]
    at = lambda x, y, z: (x + 1.6, y + 1, z + 1.4)
    for a, b in (((0, 0, 0), (3.4, 0, 0)), ((0, 0, 0), (0, 5.6, 0)), ((0, 0, 0), (0, 0, 5))):
        f.line(*P(*a), *P(*b), "h")
    f.path(way([P(at(*q)[0], at(*q)[1], 0) for q in c], True), "h", SOFT)
    f.path(way([P(at(*q)[0], 0, at(*q)[2]) for q in c], True), "h", SOFT)
    f.path(way([P(0, at(*q)[1], at(*q)[2]) for q in c], True), "h", SOFT)
    f.path(way([P(*at(*q)) for q in c], True), "l", SHEET)
    mid = lambda i: sum(at(*q)[i] for q in c) / 4
    for q, n in (((mid(0), mid(1), 0), 2), ((mid(0), 0, mid(2)), 3), ((0, mid(1), mid(2)), 6)):
        x, y = P(*q)
        f.text(x, y + 5, str(n), size=15)
with Fig("arrow", 176) as f:
    for i, (h, name) in enumerate(((1, "before"), (2, "after"))):
        x0, y0, s = 58 + 128 * i, 112, 26
        f.line(x0 - 48, y0, x0 + 56, y0, "h")
        k = 1.5 / math.hypot(1, h) * 1.45
        f.line(x0 - k * s * .75, y0 + k * h * s * .75, x0 + k * s, y0 - k * h * s, "l")
        f.arrow(x0, y0, x0 - s * 1.1, y0 - h * s * 1.1, 0, "h", cut=(0, 0))
        if i:
            f.arrow(x0, y0, x0 - 2 * s * .8, y0 - s * .8, 0, "l", cut=(0, 0))
        f.dot(x0, y0, "x", 2.6)
        f.text(x0, 170, name, size=15)

# ---------------------------------------------------------------- planes and their images
folder("wedge.maps.nine-minors")
with Fig("planes", 150) as f:
    A = lambda x, y, z: (3 * x, 2 * y, z)
    for k, sq in enumerate(([(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)], [(0, 0, 0), (1, 0, 0), (1, 1, 1), (0, 1, 1)])):
        ox = 14 + 128 * k
        P = lambda x, y, z, ox=ox: (ox + 21 * x + 14 * y, 96 + 3 * x - 11 * y - 24 * z)
        for b in ((3.4, 0, 0), (0, 3, 0), (0, 0, 2.4)):
            f.line(*P(0, 0, 0), *P(*b), "h")
        f.path(way([P(*A(*q)) for q in sq], True), "l", SHEET)
        f.path(way([P(*q) for q in sq], True), "l", ' style="fill:var(--ink-5);fill-opacity:.45;stroke-width:1.2"')
        f.text(60 + 128 * k, 144, "times 6" if k == 0 else "times 4.7", size=15)

# ---------------------------------------------------------------- 35 of 64
folder("wedge.sums.two-ropes")
count = 0
with Fig("squares", 214) as f:
    for i in range(8):
        for j in range(8):
            r, c = [(i >> k) & 1 for k in (2, 1, 0)], [(j >> k) & 1 for k in (2, 1, 0)]
            on = (i or j) and sum(a * b for a, b in zip(r, c)) % 2 == 0
            count += bool(on)
            st = "fill:var(--canopy)" if on else "fill:none;stroke:var(--rule-strong)" if i or j else "fill:none;stroke:var(--ink-5);stroke-dasharray:3 3"
            f.raw(f'<rect x="{30 + 25 * j}" y="{8 + 25 * i}" width="20" height="20" rx="4" style="{st}"/>')
assert count == 35

# ---------------------------------------------------------------- the cube
folder("wedge.four.edges-of-a-cube")
CORNERS = [(i & 1, i >> 1 & 1, i >> 2) for i in range(8)]
three = lambda a: ((a, 0, 1), (1, (a - 1) / a, 0), (0, 1, 1 / (1 - a)))


def view(s, cx, cy, turn=0.35):
    def P(x, y, z):
        x, y, z = x - .5, y - .5, z - .5
        u, t = x * math.cos(turn) - y * math.sin(turn), x * math.sin(turn) + y * math.cos(turn)
        return cx + u * s, cy + t * s * .38 - z * s * .92
    return P


def long(P, p, q, m):
    d = [b - a for a, b in zip(p, q)]
    n = math.hypot(*d)
    mid = [(a + b) / 2 for a, b in zip(p, q)]
    t = sum((.5 - a) * b for a, b in zip(mid, d)) / n
    o = [a + t * b / n for a, b in zip(mid, d)]
    return [P(*(a - m * b / n for a, b in zip(o, d))), P(*(a + m * b / n for a, b in zip(o, d)))]


EDGES = (((0, 0, 1), (1, 0, 1)), ((1, 0, 0), (1, 1, 0)), ((0, 1, 0), (0, 1, 1)))
with Fig("edges", 236) as f:
    P = view(62, 118, 128)
    for c in CORNERS:
        for b in range(3):
            if not c[b]:
                d = list(c); d[b] = 1
                f.line(*P(*c), *P(*d), "h")
    for i, e in enumerate(EDGES):
        f.path(way(long(P, *e, 1.7)), "l")
    a = -1
    pts = three(a)
    f.path(way(long(P, pts[0], pts[1], 1.65)), "l", ' style="stroke:var(--redpen)"')
    for q in pts:
        f.dot(*P(*q), "b", 5)


def clip(ps, w=254, h=238):
    """The part of a segment inside the picture."""
    (x, y), (u, v) = ps
    lo, hi = 0, 1
    for d, a, b in ((u - x, 2 - x, w - x), (v - y, 2 - y, h - y)):
        if d:
            lo, hi = max(lo, min(a / d, b / d)), min(hi, max(a / d, b / d))
    return [(x + t * (u - x), y + t * (v - y)) for t in (lo, hi)]


with Fig("surface", 240) as f:
    P = view(62, 128, 120)
    for k in range(22):
        u = math.tan(math.pi * (k + .5) / 22)
        a = .5 + .87 * u
        pts = three(a)
        f.path(way(clip(long(P, pts[0], pts[1], 2.3))), "h")
    for e in EDGES:
        f.path(way(clip(long(P, *e, 2.3))), "l")

# ---------------------------------------------------------------- pairs and the rest
folder("skew.even.stakes")
with Fig("pairs", 96) as f:
    for i in range(3):
        x = 22 + 60 * i
        f.line(x, 40, x + 30, 40, "l")
        f.dot(x, 40, "a", 5); f.dot(x + 30, 40, "a", 5)
        f.text(x, 72, f"_e_{'₁₂₃'[i]}", size=15); f.text(x + 30, 72, f"_f_{'₁₂₃'[i]}", size=15)
    for i in range(2):
        f.dot(208 + 28 * i, 40, "x", 4); f.text(208 + 28 * i, 72, f"_g_{'₁₂'[i]}", size=15)

# ---------------------------------------------------------------- arcs
folder("skew.square.six-numbers")
with Fig("arcs", 92) as f:
    for k, ps in enumerate((((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))):
        x = lambda i: 14 + 88 * k + 18 * i
        for a, b in ps:
            r = (x(b) - x(a)) / 2
            f.path(f"M{x(a)} 48A{r} {r} 0 0 1 {x(b)} 48", "l")
        for i in range(4):
            f.dot(x(i), 48, "a", 3.6); f.text(x(i), 68, str(i + 1), size=13)
        f.text(x(1.5), 88, "−" if k == 1 else "+", size=17)

# ---------------------------------------------------------------- shadows of a ball
folder("skew.keep.thin-tube")
with Fig("shadows", 150) as f:
    eps = .5
    for i, (name, rx, ry) in enumerate((("_q_₁ and _p_₁", eps, 1 / eps), ("_q_₁ and _q_₂", eps, eps))):
        cx = 64 + 128 * i
        f.line(cx - 54, 64, cx + 54, 64, "h"); f.line(cx, 8, cx, 120, "h")
        f.raw(f'<circle cx="{cx}" cy="64" r="24" style="fill:none;stroke:var(--redpen);stroke-width:1.6;stroke-dasharray:4 3"/>')
        f.raw(f'<ellipse class="l" cx="{cx}" cy="64" rx="{24 * rx}" ry="{24 * ry}"{SHEET}/>')
        f.text(cx, 142, name, size=15)

# ---------------------------------------------------------------- figures of the two full pages
df.HERE = READINGS.parent / "drills/figures"
df.HERE.mkdir(parents=True, exist_ok=True)
with Fig("cut", 190) as f:
    P = iso(38, 124, 118)
    v, w = (1.2, -.3, .8), (.3, 1.2, 1.6)
    u = tuple(.75 * (b - 2 * a) for a, b in zip(v, w))
    assert abs(u[2]) < 1e-9
    f.path(way([P(*q) for q in ((-1.7, -1.7), (1.7, -1.7), (1.7, 1.7), (-1.7, 1.7))], True), "h", SOFT)
    t = tuple(a + b for a, b in zip(v, w))
    f.path(way([P(0, 0, 0), P(*v), P(*t), P(*w)], True), "l", SHEET)
    f.line(*P(*(-1.1 * c for c in u)), *P(*(1.1 * c for c in u)), "h")
    f.arrow(*P(0, 0, 0), *P(*u), 0, "l", cut=(0, 0))
    for q, n in ((v, "_v_"), (w, "_w_")):
        f.arrow(*P(0, 0, 0), *P(*q), 0, "l", cut=(0, 0))
        x, y = P(*q)
        f.text(x + (-10 if n == "_v_" else 11), y - 2, n, size=15)
with Fig("ladder", 104) as f:
    for k, ps in enumerate((((0, 1), (2, 3), (4, 5)), ((0, 1), (2, 4), (3, 5)), ((0, 2), (1, 3), (4, 5)))):
        at = lambda i: (18 + 84 * k + 26 * (i // 2), 28 + 32 * (i % 2))
        for a, b in ((0, 1), (2, 3), (4, 5), (0, 2), (2, 4), (1, 3), (3, 5)):
            f.line(*at(a), *at(b), "h")
        for a, b in ps:
            f.line(*at(a), *at(b), "l")
        for i in range(6):
            f.dot(*at(i), "a", 4); f.text(at(i)[0], 14 if i % 2 == 0 else 84, str(i + 1), size=13)
