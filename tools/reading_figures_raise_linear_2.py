"""Draw the figures of the raised readings of the lane linear-2. What the figures state is computed.

    python3 tools/reading_figures_raise_linear_2.py
"""
import math
from fractions import Fraction as F

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig
MORE = ' style="fill:var(--moss-soft);fill-opacity:.85"'
LESS = ' style="fill:var(--other);fill-opacity:.2"'


def folder(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def det(v, w):
    return v[0] * w[1] - v[1] * w[0]


def add(v, w, c=1):
    return v[0] + c * w[0], v[1] + c * w[1]


def way(ps, closed=True):
    return "M" + "L".join(f"{float(x):.1f} {float(y):.1f}" for x, y in ps) + ("Z" if closed else "")


def pair(f, at, v, w, names=("_v_", "_w_"), off=11):
    """The parallelogram with the sides v and w, and its two arrows."""
    f.path(way([at((0, 0)), at(v), at(add(v, w)), at(w)]), "wash", MORE if det(v, w) > 0 else LESS)
    o = at((0, 0))
    for x, name in zip((v, w), names):
        p = at(x)
        f.arrow(*o, *p, cut=(0, 0))
        if name:
            l = math.dist(o, p)
            f.text(p[0] + (p[0] - o[0]) / l * off, p[1] + (p[1] - o[1]) / l * off + 4.5, name, size=13)


# ---------------------------------------------------------------- why must an area have a sign?
folder("dev.lin.det.sign.two-squares")

# The same two sides in two orders, and the two boxes to which slides lead.
with Fig("boxes", 236) as f:
    for i, (v, w) in enumerate((((3, 1), (1, 2)), ((1, 2), (3, 1)))):
        h = det(v, w)
        u = add(v, w, F(1 - v[0], w[0]))
        x = add(w, u, -w[0])
        assert x == (0, h) and add(u, x, F(-u[1], h)) == (1, 0) and abs(h) == 5
        s = 19
        at = lambda p, cx=14 + 128 * i: (cx + float(p[0]) * s, 110 - float(p[1]) * s)
        pair(f, at, v, w)
        f.line(4 + 128 * i, 110, 118 + 128 * i, 110, "h")
        b = lambda p, cx=92 + 128 * i: (cx + float(p[0]) * s, 110 - float(p[1]) * s)
        f.path(way([b((0, 0)), b((1, 0)), b((1, h)), b((0, h))]), "l", MORE if h > 0 else LESS)
        x, y = b((.5, h))
        f.text(x, y + (16 if h < 0 else -6), "5 above" if h > 0 else "5 below", size=13)

# (v, w) -> (v, v + w) -> (-w, v + w) -> (-w, v)
with Fig("turn", 212) as f:
    v, w = (2, F(1, 2)), (F(1, 2), F(3, 2))
    steps = [(v, w)]
    steps.append((v, add(w, v)))
    steps.append((add(v, steps[1][1], -1), steps[1][1]))
    steps.append((steps[2][0], add(steps[2][1], steps[2][0])))
    assert steps[3] == ((-w[0], -w[1]), v) and len({det(*p) for p in steps}) == 1
    names = (("_v_", "_w_"), ("_v_", "_v_ + _w_"), ("−_w_", "_v_ + _w_"), ("−_w_", "_v_"))
    for i, ((a, b), n) in enumerate(zip(steps, names)):
        x0, y0 = 30 + 124 * (i % 2), 62 + 96 * (i // 2)
        pair(f, lambda p: (x0 + float(p[0]) * 22, y0 - float(p[1]) * 20), a, b, n, off=10 if "+" not in n[1] else 15)
        f.text(x0 - 20, y0 - 40, str(i + 1), size=12)

# The worth over the height, for three worths of the lower box.
with Fig("bent", 190) as f:
    x0, y0, s = 128, 112, 30
    f.line(18, y0, 238, y0, "h"); f.line(x0, 184, x0, 10, "h")
    f.line(x0, y0, x0 + 3.1 * s, y0 - 3.1 * s)
    for low in (1, 0, -1):
        t = 3.1 if low > -1 else 2.2
        f.line(x0, y0, x0 - t * s, y0 - low * t * s)
    f.text(x0 - 100, y0 - 84, "1", size=13); f.text(x0 - 102, y0 - 6, "0", size=13); f.text(x0 - 76, y0 + 66, "−1", size=13)
    f.text(232, y0 + 16, "height", "end", 13); f.text(x0 + 6, 18, "worth", "start", 13)

# A triangle and a post outside of it.
with Fig("post", 200) as f:
    P = [(1, 1), (4, 2), (2, 5)]
    parts = [det(P[i], P[(i + 1) % 3]) for i in range(3)]
    assert parts == [-2, 16, -3] and sum(parts) == det(add(P[1], P[0], -1), add(P[2], P[0], -1)) == 11
    at = lambda p: (58 + 34 * p[0], 184 - 34 * p[1])
    f.path(way([at((0, 0)), at(P[1]), at(P[2])]), "wash", MORE)
    for i in (0, 2):
        f.path(way([at((0, 0)), at(P[i]), at(P[(i + 1) % 3])]), "wash", LESS.replace(".2", ".45"))
    for i in range(3):
        (x, y), (u, v) = at(P[i]), at(P[(i + 1) % 3])
        f.arrow(x, y, u, v, cut=(0, 0))
    f.dot(*at((0, 0)), "x", 3)
    f.text(at((0, 0))[0] - 12, at((0, 0))[1] + 2, "_O_", size=13)
    for p, n, dx, dy in zip(P, "PQR", (13, 11, 0), (-7, 6, -8)):
        f.text(at(p)[0] + dx, at(p)[1] + dy, f"_{n}_", size=13)

# A body that flies past O and is pushed on the line through O. Each triangle has the same area.
with Fig("sky", 236) as f:
    p, u = (F(16, 5), F(-3, 5)), (F(0), F(7, 5))
    pushes = [F(c, 10) for c in (-6, 2, -9, -3, -9, -6)]
    at = lambda p: (114 + 39 * float(p[0]), 130 - 39 * float(p[1]))
    places, kicks = [p], []
    for c in pushes + [None]:
        q = add(p, u)
        assert det(p, q) == det(p, u) == F(112, 25)
        places.append(q)
        if c:
            kicks.append((q, c))
        p, u = q, add(u, q, c or 0)
    assert len(places) == 8 and len(kicks) == 6 and [c > 0 for _, c in kicks].count(True) == 1
    for i, (a, b) in enumerate(zip(places, places[1:])):
        f.path(way([at((0, 0)), at(a), at(b)]), "wash", MORE if i % 2 else MORE.replace(".85", ".4"))
        f.arrow(*at(a), *at(b), cut=(0, 0))
    for q, c in kicks:
        f.arrow(*at(q), *at(add(q, q, c / 2)), cut=(0, 0), k='l" style="stroke:var(--other)')
    f.dot(*at((0, 0)), "x", 3)
    f.text(at((0, 0))[0] + 8, at((0, 0))[1] + 17, "_O_", size=13)

# Two squares on v that stand at a right angle to each other, and the rectangle over the sum.
with Fig("book", 176) as f:
    iso = lambda x, y, z: (92 + 62 * x - 46 * y, 126 + 20 * x + 26 * y - 66 * z)
    o, v, w, u = (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)
    plus = lambda *ps: tuple(map(sum, zip(*ps)))
    both = plus(w, u)
    assert math.isclose(math.hypot(*both), math.sqrt(2))
    f.path(way([iso(*p) for p in (o, v, plus(v, w), w)]), "wash", MORE)
    f.path(way([iso(*p) for p in (o, v, plus(v, u), u)]), "wash", MORE)
    f.path(way([iso(*p) for p in (o, v, plus(v, both), both)]), "l", ' style="stroke-dasharray:4 3"')
    for p, n, dx, dy in ((v, "_v_", 10, 8), (w, "_w_", -10, 8), (u, "_w_′", 2, -7), (both, "_w_ + _w_′", -28, 0)):
        x, y = iso(*p)
        f.arrow(*iso(*o), x, y, cut=(0, 0))
        f.text(x + dx, y + dy, n, size=13)
