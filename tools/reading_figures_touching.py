"""Draw the figures of the reading on balls that touch one ball. Positions are computed.

    python3 tools/reading_figures_touching.py
"""
import itertools as it
import math

import drill_figures as df

Fig, n1 = df.Fig, df.n1
df.HERE = df.HERE.parents[2] / "library/developments/dev.geo.packing.touching.a-thirteenth-ball/figures"
df.HERE.mkdir(parents=True, exist_ok=True)
on = lambda x, y, r, deg: (x + r * math.cos(math.radians(deg)), y - r * math.sin(math.radians(deg)))


def ring(f, x, y, r, k="h"):
    f.path(f"M{n1(x - r)} {n1(y)}a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-2 * r} 0Z", k)


def curve(f, fun, a, b, X, Y, k="l", n=160):
    ts = [a + (b - a) * i / n for i in range(n + 1)]
    f.path("M" + "L".join(f"{n1(X(t))} {n1(Y(fun(t)))}" for t in ts), k)


# Six coins round one, and the triangle of three centres.
with Fig("coins", 226) as f:
    c, r = (128, 113), 36
    outer = [on(*c, 2 * r, 60 * k) for k in range(6)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (c, outer[0], outer[1])) + "Z", "wash")
    for p in (c, *outer):
        ring(f, *p, r)
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (c, outer[0], outer[1])) + "Z", "l")
    for p in (c, outer[0], outer[1]):
        f.dot(*p, "a" if p == c else "b", 4)
    f.text(c[0] + 22, c[1] - 8, "60°", size=13)

# One ball on another, and the cap that it hides: 30° to each side.
with Fig("cap", 216) as f:
    c, r = (128, 160), 50
    top = on(*c, 2 * r, 90)
    p, q = on(*c, r, 60), on(*c, r, 120)
    f.path(f"M{n1(c[0])} {n1(c[1])}L{n1(p[0])} {n1(p[1])}A{r} {r} 0 0 0 {n1(q[0])} {n1(q[1])}Z", "wash")
    ring(f, *c, r); ring(f, *top, r)
    for a in (60, 120):
        f.line(*c, *on(*c, 2 * r * math.cos(math.radians(30)), a), "h")   # the tangents from the centre
    f.line(*c, *top)
    f.path(f"M{n1(p[0])} {n1(p[1])}A{r} {r} 0 0 0 {n1(q[0])} {n1(q[1])}", "l", ' style="stroke-width:3.4"')
    f.dot(*c, "a", 4); f.dot(*top, "b", 4)
    f.text(c[0] + 32, c[1] - 22, "30°", "start", 13)

# The polynomial that gives thirteen, scaled so that its highest value on the left can be seen.
with Fig("thirteen", 158) as f:
    fun = lambda t: (2 * t - 1) * (3 * t + 1) ** 2 * (9 * t + 8) ** 2
    X, Y = (lambda t: 14 + (t + 1) * 114), (lambda v: 62 - v / 3.1)
    f.line(X(-1), Y(0), X(1), Y(0), "h")
    stop = next(i / 1000 for i in range(500, 1000) if Y(fun(i / 1000)) < 8)
    curve(f, fun, -1, stop, X, Y)
    for t, s, dy in ((-8 / 9, "−8/9", -9), (-1 / 3, "−1/3", -9), (.5, "1/2", -9)):
        f.dot(X(t), Y(0), "a", 4)
        f.text(X(t) + (14 if t == .5 else 0), Y(0) + (17 if t == .5 else dy), s, size=13)
    low = min(fun(-1 + i / 500) for i in range(750))
    assert Y(low) < 156 and all(fun(-1 + i / 500) <= 1e-9 for i in range(751))

# Seen from above the place p: the circle at 45°, and four directions of which two are close.
with Fig("near", 196) as f:
    c, r = (128, 98), 84
    ring(f, *c, r)
    dirs = [(20, .8), (92, .9), (190, .72), (285, .86)]
    gaps = [(b[0] - a[0]) % 360 for a, b in zip(dirs, dirs[1:] + dirs[:1])]
    assert sum(gaps) == 360 and gaps[0] == min(gaps) <= 90
    a, b = (on(*c, 26, dirs[i][0]) for i in (0, 1))
    f.path(f"M{n1(c[0])} {n1(c[1])}L{n1(a[0])} {n1(a[1])}A26 26 0 0 0 {n1(b[0])} {n1(b[1])}Z", "wash")
    for i, (d, s) in enumerate(dirs):
        p = on(*c, r * s, d)
        f.line(*c, *p, "l" if i < 2 else "h")
        f.dot(*p, "b" if i < 2 else "a")
    f.dot(*c, "a", 3.4)
    f.text(c[0] - 12, c[1] + 17, "_p_"); f.text(c[0] + 36, c[1] - 28, "_φ_")
    f.text(c[0] + 62, c[1] + 82, "45°", "start", 13)

# What one of the 240 balls sees: the others above their scalar products, and the score that is zero there.
roots = [tuple(2 * s if k == i else 2 * t if k == j else 0 for k in range(8)) for i, j in it.combinations(range(8), 2) for s in (1, -1) for t in (1, -1)]
roots += [v for v in it.product((1, -1), repeat=8) if v.count(-1) % 2 == 0]
one = (2, 2, 0, 0, 0, 0, 0, 0)
seen = {}
for v in roots:
    seen[sum(a * b for a, b in zip(one, v)) / 8] = seen.get(sum(a * b for a, b in zip(one, v)) / 8, 0) + 1
assert len(roots) == 240 and seen == {1: 1, .5: 56, 0: 126, -.5: 56, -1: 1}
with Fig("eight", 330, 760) as f:
    fun = lambda t: (t + 1) * (t + .5) ** 2 * t * t * (t - .5)
    X, Y = (lambda t: 90 + (t + 1) * 290), (lambda v: 226 - v * 2600)
    for t, n in seen.items():
        wide = 9 if n > 1 else 1
        for i in range(n):
            f.dot(X(t) + (i % wide - (min(n, wide) - 1) / 2) * 11, 204 - (i // wide) * 11, "b" if t == 1 else "a", 3.9)
        rows = (n + wide - 1) // wide
        f.text(X(t), 204 - rows * 11 - 8, "itself" if t == 1 else str(n), size=19)
    f.line(X(-1) - 40, Y(0), X(1) + 40, Y(0), "h")
    stop = next(i / 5000 for i in range(2500, 5000) if fun(i / 5000) > .0045)
    curve(f, fun, -1, stop, X, Y, n=400)
    assert max(fun(-1 + i / 1000) for i in range(1501)) <= 1e-12
    for t, s in ((-1, "180°"), (-.5, "120°"), (0, "90°"), (.5, "60°"), (1, "0°")):
        f.text(X(t), 318, s, size=19)
