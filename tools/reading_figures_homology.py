"""Draw the figures of the readings on homology. Every position that states something is computed.

    python3 tools/reading_figures_homology.py
"""
import itertools as it
import math
import random

import drill_figures as df
from reading_figures_topology import dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1
S = math.sqrt(3) / 2


def poly(f, pts, k="wash"):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


def mean(*pts):
    return tuple(sum(c) / len(pts) for c in zip(*pts))


def label(f, p, s, dx=0, dy=0, size=13):
    f.text(p[0] + dx, p[1] + 4.5 + dy, s, size=size)


def ellipse(f, x, y, a, b, k="l", more=""):
    f.raw(f'<ellipse class="{k}" cx="{n1(x)}" cy="{n1(y)}" rx="{n1(a)}" ry="{n1(b)}"{more}/>')


def tyre(f, x, y, a, b):
    """A tyre seen from the side and a little from above."""
    ellipse(f, x, y, a, b, "wash")
    ellipse(f, x, y, a, b, "l", ' fill="none"')
    f.path(f"M{n1(x - .48 * a)} {n1(y - .1 * b)}Q{n1(x)} {n1(y + .5 * b)} {n1(x + .48 * a)} {n1(y - .1 * b)}")
    f.path(f"M{n1(x - .38 * a)} {n1(y + .06 * b)}Q{n1(x)} {n1(y - .4 * b)} {n1(x + .38 * a)} {n1(y + .06 * b)}")


# ---------------------------------------------------------------- Why has a boundary no boundary?
reading("dev.top.simplicial.boundary.no-rim")

with Fig("twice", 150) as f:
    P = [(38, 126), (218, 126), (128, 126 - 104)]
    for p, q in it.combinations(P, 2):
        c = mean(*P)
        m = mean(p, q)
        d = math.dist(c, m)
        o = ((m[0] - c[0]) / d * 5, (m[1] - c[1]) / d * 5)
        a, b = [(u[0] + .06 * (v[0] - u[0]) + o[0], u[1] + .06 * (v[1] - u[1]) + o[1]) for u, v in ((p, q), (q, p))]
        f.line(*a, *b)
        f.dot(*a); f.dot(*b)
    for p, s, dx, dy in zip(P, "abc", (-14, 14, 0), (6, 6, -12)):
        label(f, p, f"_{s}_", dx, dy)

with Fig("cone", 140) as f:
    a, b, p = (52, 116), (214, 100), (120, 22)
    poly(f, (a, b, p))
    f.arrow(*a, *b, cut=(6, 6)); f.line(*p, *a, "h"); f.line(*p, *b, "h")
    for q in (a, b): f.dot(*q)
    f.dot(*p, "b")
    label(f, a, "_a_", -13, 5); label(f, b, "_b_", 13, 3); label(f, p, "_p_", 0, -14)
    label(f, mean(a, b), "_c_", 0, 14); label(f, mean(a, b, p), "_p_ · _c_", 0, -2)

with Fig("flat", 196) as f:
    d = [(18, 176), (238, 176), (128, 176 - 220 * S * .86)]
    m = {frozenset(c): mean(*(d[i] for i in c)) for c in it.combinations(range(3), 2)}
    inner = list(m.values())
    poly(f, inner)
    tris = [inner] + [[d[i]] + [v for k, v in m.items() if i in k] for i in range(3)]
    for t in tris:
        for p, q in it.combinations(t, 2):
            f.line(*p, *q, "h")
        c = mean(*t)
        t = sorted(t, key=lambda p: -math.atan2(p[1] - c[1], p[0] - c[0]))
        t = [tuple(c[i] + .68 * (p[i] - c[i]) for i in (0, 1)) for p in t]
        for p, q in zip(t, t[1:] + t[:1]):
            f.arrow(*p, *q, cut=(5, 5), head=3.4)
    for p in inner: f.dot(*p)
    for p in d: f.dot(*p, "b")

# ---------------------------------------------------------------- Which round trips go around a hole?
reading("dev.top.simplicial.torus.seven-towns")


def plane(ox, oy, s):
    """The place (a, b) of the unrolled map: a steps to the right, b steps up to the left."""
    return lambda a, b: (ox + s * (a - b / 2), oy - s * S * b)


def grid(f, P, places, size=11, skip=()):
    for a, b in places:
        for da, db in ((1, 0), (0, 1), (1, 1)):
            if (a + da, b + db) in places:
                p, q = P(a, b), P(a + da, b + db)
                t = 8.5 / math.dist(p, q)
                f.line(p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]), q[0] - t * (q[0] - p[0]), q[1] - t * (q[1] - p[1]), "h")
    for a, b in places:
        if (a, b) not in skip:
            label(f, P(a, b), str((a + 2 * b) % 7), 0, -.5, size)


def window(P, h, w=256, m=9):
    return {(a, b) for a in range(-12, 16) for b in range(-6, 9)
            if m <= P(a, b)[0] <= w - m and m <= P(a, b)[1] <= h - m}


with Fig("plane", 168) as f:
    P = plane(38, 108, 28)
    poly(f, [P(0, 0), P(7, 0), P(7, 1), P(0, 1)])
    fields = [frozenset(((a + 2 * b) % 7) for a, b in t) for i in range(7)
              for t in (((i, 0), (i + 1, 0), (i + 1, 1)), ((i, 0), (i, 1), (i + 1, 1)))]
    assert len(set(fields)) == 14 and all(len(t) == 3 for t in fields)
    W = window(P, 168)
    assert {(0, 0), (7, 0), (7, 1), (0, 1)} <= W
    grid(f, P, W)

with Fig("diary", 176) as f:
    P = plane(128, 146, 38)
    W = window(P, 176)
    grid(f, P, W, 12)
    way = [(0, 0)]
    for s in ((0, 1), (0, 1), (1, 1)): way.append((way[-1][0] + s[0], way[-1][1] + s[1]))
    base = (0, 0)
    while (base[0] + 2 * base[1]) % 7 != 1: base = (base[0] + 1, base[1])
    way = [(a + base[0], b + base[1]) for a, b in way]
    assert [(a + 2 * b) % 7 for a, b in way] == [1, 3, 5, 1] and set(way) <= W
    for p, q in zip(way, way[1:]): f.arrow(*P(*p), *P(*q), cut=(10, 10))
    for p in (way[0], way[-1]): f.raw('<circle class="l" cx="%s" cy="%s" r="9"/>' % tuple(map(n1, P(*p))))

with Fig("swap", 116) as f:
    P = plane(104, 94, 84)
    q = [P(0, 0), P(1, 0), P(1, 1), P(0, 1)]
    poly(f, q)
    f.line(*q[0], *q[2], "h")
    f.arrow(*q[0], *q[1]); f.arrow(*q[1], *q[2])
    for a, b in ((0, 3), (3, 2)): dashed(f, *q[a], *q[b])
    for p in q: f.dot(*p)
    for p, s, dx, dy in zip(q, ("_i_", "_i_ + 1", "_i_ + 3", "_i_ + 2"), (-12, 24, 24, -24), (5, 5, -4, -4)): label(f, p, s, dx, dy)

with Fig("kinds", 190) as f:
    P = plane(96, 134, 38)
    W = window(P, 190)
    grid(f, P, W, 12)
    o, u, v = (0, 0), (2, -1), (1, 3)
    w = (u[0] + v[0], u[1] + v[1])
    assert w == (3, 2) and all((a + 2 * b) % 7 == 0 for a, b in (u, v, w)) and {o, u, v, w} <= W
    for t in (u, v, w): f.arrow(*P(*o), *P(*t), cut=(10, 10))
    dashed(f, *P(*u), *P(*w), "h"); dashed(f, *P(*v), *P(*w), "h")

with Fig("two", 150) as f:
    def tri(x, y, s, turn=0):
        t = [(x + s * math.cos(math.radians(90 + turn + 120 * i)), y - s * math.sin(math.radians(90 + turn + 120 * i))) for i in range(3)]
        poly(f, t, "l")
        for p in t: f.dot(*p)
    tri(66, 42, 26); tri(186, 42, 26)
    tri(66, 112, 26, -90 - 120); tri(118, 112, 26, 90)
    f.dot(196, 112, "b")

# ---------------------------------------------------------------- Can one count the holes of a whole from two halves?
reading("dev.top.simplicial.mayer-vietoris.two-tubes")


def half(f, x, y, R, r, side):
    """One half of a ring of radii r < R, on the left (0) or the right (1)."""
    f.path(f"M{n1(x)} {n1(y - R)}A{R} {R} 0 0 {side} {n1(x)} {n1(y + R)}L{n1(x)} {n1(y + r)}A{r} {r} 0 0 {1 - side} {n1(x)} {n1(y - r)}Z", "wash")
    f.path(f"M{n1(x)} {n1(y - R)}A{R} {R} 0 0 {side} {n1(x)} {n1(y + R)}")
    f.path(f"M{n1(x)} {n1(y - r)}A{r} {r} 0 0 {side} {n1(x)} {n1(y + r)}")


with Fig("cut", 172) as f:
    y, R, r = 86, 74, 34
    for x, side in ((104, 0), (152, 1)):
        half(f, x, y, R, r, side)
        for s in (1, -1): ellipse(f, x, y + s * (R + r) / 2, 7, (R - r) / 2, "l")
    label(f, (50, y), "_A_"); label(f, (206, y), "_B_")

with Fig("split", 172) as f:
    x, y, R, r = 128, 86, 74, 34
    half(f, x, y, R, r, 0); half(f, x, y, R, r, 1)
    m = (R + r) / 2
    for s in (1, -1): ellipse(f, x, y + s * m, 7, (R - r) / 2, "h")
    f.path(f"M{x} {n1(y - m)}A{n1(m)} {n1(m)} 0 0 0 {x} {n1(y + m)}", "l")
    f.path(f"M{x} {n1(y + m)}A{n1(m)} {n1(m)} 0 0 0 {x} {n1(y - m)}", "l", ' stroke-dasharray="3 4"')
    f.dot(x, y - m); f.dot(x, y + m)
    label(f, (x - m + 12, y), "_a_"); label(f, (x + m - 12, y), "_b_")

with Fig("six", 246) as f:
    c, R = (128, 78), 54
    P = [(c[0] + R * math.sin(2 * math.pi * i / 5), c[1] - R * math.cos(2 * math.pi * i / 5)) for i in range(5)]
    poly(f, P); poly(f, P, "l")
    for i, p in enumerate(P):
        f.line(*c, *p, "h"); f.dot(*p)
        label(f, p, str(i), 13 * math.sin(2 * math.pi * i / 5), -13 * math.cos(2 * math.pi * i / 5))
    f.dot(*c, "b"); label(f, c, "_c_", 12, 6)
    zig = [1, 3, 0, 2, 4, 1, 3]
    Z = [(35 + 31 * i, 168 if i % 2 == 0 else 222) for i in range(7)]
    rooms = {frozenset(zig[i:i + 3]) for i in range(5)}
    assert rooms == {frozenset((i, (i + 1) % 5, (i + 3) % 5)) for i in range(5)}
    for i in range(5): poly(f, Z[i:i + 3])
    for i in range(5): f.line(*Z[i], *Z[i + 2])
    for i in range(1, 5): f.line(*Z[i], *Z[i + 1], "h")
    f.arrow(*Z[0], *Z[1], cut=(4, 24)); f.arrow(*Z[5], *Z[6], cut=(4, 24)); f.line(*Z[0], *Z[1]); f.line(*Z[5], *Z[6])
    for i, p in enumerate(Z): f.dot(*p); label(f, p, str(zig[i]), 0, -13 if i % 2 == 0 else 14)

# ---------------------------------------------------------------- Does a finer net catch more holes?
reading("dev.top.cohomology.subdivision.finer-net")
A, B, C = (28, 142), (228, 142), (128, 22)


def cut(f, names=True):
    t = mean(A, B, C)
    M = {"ab": mean(A, B), "bc": mean(B, C), "ac": mean(A, C)}
    poly(f, (A, B, C), "l")
    for p in (A, B, C, *M.values()): f.line(*t, *p, "h")
    if names:
        for p, s, dx, dy in ((A, "a", -12, 5), (B, "b", 12, 5), (C, "c", 0, -13)): label(f, p, f"_{s}_", dx, dy)
    return t, M


with Fig("six", 158) as f:
    poly(f, (A, B, C))
    t, M = cut(f, False)
    for p in (A, B, C): f.dot(*p)
    for p in M.values(): f.dot(*p, "b")
    f.dot(*t, "c")

with Fig("push", 164) as f:
    t, M = cut(f)
    f.arrow(*M["ab"], *B, bend=-14, cut=(6, 7)); f.arrow(*M["ac"], *C, bend=14, cut=(6, 7))
    f.arrow(*M["bc"], *C, bend=-14, cut=(6, 7)); f.arrow(*t, *C, bend=12, cut=(6, 7))
    for p in (A, B, C): f.dot(*p)
    for p in (t, *M.values()): f.dot(*p, "b")
    label(f, M["ab"], "_m_", 0, 14)

with Fig("fill", 164) as f:
    t, M = mean(A, B, C), {"ac": mean(A, C)}
    poly(f, (A, M["ac"], t)); poly(f, (M["ac"], C, t))
    t, M = cut(f)
    f.arrow(*A, *t, cut=(7, 8)); f.arrow(*A, *M["ac"], cut=(7, 8)); f.arrow(*M["ac"], *C, cut=(7, 8))
    dashed(f, *t, *C)
    for p in (A, C): f.dot(*p)
    for p in (t, M["ac"]): f.dot(*p, "b")
    label(f, t, "_t_", 13, 3); label(f, M["ac"], "_m′_", -17, -4)

# ---------------------------------------------------------------- Must some point stay where it is?
reading("dev.top.simplicial.brouwer.crumpled-sheet")

with Fig("paper", 172) as f:
    poly(f, [(14, 158), (182, 158), (242, 100), (74, 100)]); poly(f, [(14, 158), (182, 158), (242, 100), (74, 100)], "l")
    top = [(78, 62), (102, 30), (134, 40), (166, 18), (190, 44), (178, 74), (146, 70), (118, 88), (92, 82)]
    poly(f, top); poly(f, top, "l")
    q = (138, 56)
    for i in (1, 3, 5, 7): f.line(*q, *top[i], "h")
    f.line(*top[0], *q, "h")
    x = (122, 62)
    y = (122, 130)
    dashed(f, *x, *y)
    f.dot(*x); f.dot(*y, "b")
    label(f, x, "_x_", -11, -1); label(f, y, "_f_(_x_)", 24, 2)

# Cut twice from the centres. A label is any corner of the smallest face; the rooms with all three are shaded.
with Fig("labels", 216) as f:
    V = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    X = lambda p: tuple(sum(p[i] * c[j] for i, c in enumerate(((14, 194), (242, 194), (128, 20)))) for j in (0, 1))
    rooms = [tuple(V)]
    for _ in range(2):
        rooms = [tuple(tuple(sum(p[i] for p in o[:k]) / k for i in range(3)) for k in (1, 2, 3))
                 for r in rooms for o in it.permutations(r)]
    key = lambda p: tuple(round(c, 6) for c in p)
    pts = sorted({key(p) for r in rooms for p in r})
    random.seed(5)
    lab = {p: random.choice([i for i in range(3) if p[i] > 0]) for p in pts}
    full = [r for r in rooms if len({lab[key(p)] for p in r}) == 3]
    assert len(rooms) == 36 and len(pts) == 25 and len(full) % 2 == 1
    for r in full: poly(f, [X(p) for p in r])
    for p, q in {tuple(sorted((key(p), key(q)))) for r in rooms for p, q in it.combinations(r, 2)}:
        f.line(*X(p), *X(q), "h")
    for p in pts: f.dot(*X(p), df.KIND[lab[p]], 4)
    for v, s, dx, dy in zip(V, "012", (0, 0, 12), (15, 15, -4)): label(f, X(v), s, dx, dy)

with Fig("turn", 128) as f:
    tyre(f, 128, 62, 108, 50)
    f.path("M58 84Q128 116 198 84")
    f.arrow(186, 89, 204, 80, cut=(0, 0))
    f.dot(58, 84)

# ---------------------------------------------------------------- Do the holes belong to the space or to its triangles?
reading("dev.top.singular.simplicial.no-corners")

with Fig("sin", 130) as f:
    X = lambda x: 18 + 226 * x
    Y = lambda y: 66 - 74 * y
    xs = [1 / t for t in [1 + .06 * i for i in range(1700)]][::-1]
    g = lambda x: x * math.sin(1 / x) * 1.0
    f.path("M" + "L".join(f"{X(x):.2f} {Y(g(x)):.2f}" for x in [0] + xs if x >= 0 for g in [lambda x: x * math.sin(1 / x) if x else 0]))
    f.line(8, 66, 250, 66, "l")
    f.dot(X(0), 66, "a", 3.4)

with Fig("sing", 132) as f:
    t = [(16, 100), (92, 100), (54, 34)]
    poly(f, t); poly(f, t, "l")
    f.arrow(94, 62, 146, 62, bend=-10, cut=(0, 0)); label(f, (120, 44), "_σ_")
    d = "M158 104C176 84 214 122 240 92C250 66 214 60 212 28C190 26 196 54 176 58C152 64 170 88 158 104Z"
    f.path(d, "wash"); f.path(d, "l")
    for p in t + [(158, 104), (240, 92), (212, 28)]: f.dot(*p, r=4)
    for p, s, dx, dy in zip(t, "012", (0, 0, 0), (15, 15, -13)): label(f, p, s, dx, dy)

with Fig("square", 160) as f:
    v0, v1, w0, w1 = (62, 130), (194, 130), (62, 32), (194, 32)
    poly(f, (v0, v1, w1, w0))
    f.arrow(*v0, *v1); f.arrow(*w0, *w1); f.line(*v0, *w0); f.line(*v1, *w1); f.line(*v0, *w1, "h")
    for p, s, dx, dy in ((v0, "_v_₀", -17, 4), (v1, "_v_₁", 17, 4), (w0, "_w_₀", -18, -2), (w1, "_w_₁", 18, -2)): f.dot(*p); label(f, p, s, dx, dy)

with Fig("prism", 142) as f:
    for i in range(3):
        o = 6 + 86 * i
        v = [(o + 8, 106), (o + 64, 114), (o + 42, 86)]
        w = [(x, y - 70) for x, y in v]
        T = v[:i + 1] + w[i:]
        for p, q, r in it.combinations(T, 3): poly(f, (p, q, r))
        for t in (v, w):
            for p, q in it.combinations(t, 2): f.line(*p, *q, "h")
        for p, q in zip(v, w): f.line(*p, *q, "h")
        for p, q in zip(T, T[1:]): f.line(*p, *q)
        for p in T: f.dot(*p, "a", 3.4)
        label(f, (o + 38, 126), "corner %d" % i, 0, 6, 12)

with Fig("sphere", 176) as f:
    c = (128, 88)
    ring(f, *c, 50)
    f.raw('<circle class="l" cx="128" cy="88" r="50"/>')
    for i in range(8):
        t = math.pi / 8 + i * math.pi / 4
        u = (math.cos(t), math.sin(t))
        at = lambda r: (c[0] + r * u[0], c[1] + r * u[1])
        f.arrow(*at(84), *at(50), cut=(0, 4)); f.arrow(*at(14), *at(50), cut=(0, 4))
    f.raw('<circle class="c" cx="128" cy="88" r="4"/>')

with Fig("bouquet", 124) as f:
    tyre(f, 62, 62, 54, 28)
    q = (194, 62)
    disc(f, q[0], q[1] + 24, 24); f.raw(f'<circle class="l" cx="{q[0]}" cy="{q[1] + 24}" r="24"/>')
    f.path(f"M{q[0] - 24} {q[1] + 24}Q{q[0]} {q[1] + 38} {q[0] + 24} {q[1] + 24}", "h")
    for s in (1, -1):
        f.path(f"M{q[0]} {q[1]}C{q[0] + s * 8} {q[1] - 52} {q[0] + s * 62} {q[1] - 40} {q[0] + s * 46} {q[1] - 14}C{q[0] + s * 38} {q[1]} {q[0] + s * 16} {q[1] - 6} {q[0]} {q[1]}")
    f.dot(*q)
