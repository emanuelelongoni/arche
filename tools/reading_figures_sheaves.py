"""Draw the figures of the readings on local choices. Positions are computed from the numbers they show.

    python3 tools/reading_figures_sheaves.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def page(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def curve(f, fn, a, b, X, Y, k="l", n=60):
    pts = [(X(a + (b - a) * i / n), Y(fn(a + (b - a) * i / n))) for i in range(n + 1)]
    f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), k)


# ---------------------------------------------------------------- which properties can be checked near each point
page("dev.top.sheaves.sheaf.near-each-point")

# The function x on three intervals, each between its own two bounds.
with Fig("glue", 156) as f:
    u, x0 = 17, 14
    for n in (1, 2, 3):
        c = x0 + n * u
        for s in (1, -1):
            f.line(x0, 66 - s * n * u, x0 + 2 * n * u, 66 - s * n * u, "h")
        f.line(x0, 66 + n * u, x0 + 2 * n * u, 66 - n * u)
        for s in (1, -1):
            f.dot(c + s * n * u, 66 - s * n * u, "c", 3.4)
        f.text(c, 144, f"−{n} to {n}", size=12)
        x0 += 2 * n * u + 14

# A disc around f(a) that does not reach 0, and the directions in which it is seen from 0.
with Fig("disc", 176) as f:
    o, d, a = (26, 146), 142, math.radians(33)
    c = (o[0] + d * math.cos(a), o[1] - d * math.sin(a))
    r = 58
    assert r < d
    half, t = math.asin(r / d), math.sqrt(d * d - r * r)
    f.raw(f'<circle class="wash" cx="{c[0]:.1f}" cy="{c[1]:.1f}" r="{r}"/>')
    f.raw(f'<circle class="h" cx="{c[0]:.1f}" cy="{c[1]:.1f}" r="{r}"/>')
    for s in (1, -1):
        f.line(*o, o[0] + t * math.cos(a + s * half), o[1] - t * math.sin(a + s * half))
    f.line(*o, *c, "h")
    f.dot(*o, "b"); f.dot(*c, "a")
    f.text(o[0] - 4, o[1] + 20, "0"); f.text(c[0] + 8, c[1] + 18, "_f_(_a_)", "start")

# Two functions with the same germ at a, and only the same value at b.
with Fig("germ", 170) as f:
    X, Y = (lambda x: 20 + 216 * x), (lambda y: 120 - 80 * y)
    base = lambda x: .55 + .38 * math.sin(5.2 * x - .6)
    bump = lambda x: 0 if .22 <= x <= .46 else (2.6 * (.22 - x) if x < .22 else 9 * (x - .46) ** 2 * (.8 - x))
    other = lambda x: base(x) + bump(x)
    assert abs(other(.8) - base(.8)) < 1e-9 and all(abs(other(.3 + e / 100) - base(.3 + e / 100)) < 1e-9 for e in range(-7, 15))
    f.line(20, 140, 236, 140, "h")
    curve(f, base, 0, 1, X, Y); curve(f, other, 0, 1, X, Y, "x")
    for p, name in ((.34, "a"), (.8, "b")):
        f.line(X(p), Y(base(p)), X(p), 140, "h")
        f.dot(X(p), Y(base(p)), "a" if name == "a" else "b"); f.text(X(p), 160, f"_{name}_")

# A family of germs that comes from one constant on each interval.
with Fig("family", 120) as f:
    f.line(14, 98, 242, 98, "h")
    for a, b, y, v in ((30, 112, 66, 1), (144, 226, 34, 3)):
        f.line(a, y, b, y, "h")
        for i in range(6):
            x = a + (b - a) * (i + .5) / 6
            f.line(x - 5, y, x + 5, y); f.dot(x, y, "a", 2.6)
        f.text(a - 6, y + 4, str(v), "end", 12.5)
        f.line(a, 98, b, 98)
        for x in (a, b):
            f.dot(x, 98, "c", 3.2)


# ---------------------------------------------------------------- where is surjectivity lost
page("dev.top.sheaves.exact.around-the-lamp")


def sector(f, o, r, a, b, k="l"):
    """The border of a sector: two short radial ends and an arc, angles in degrees."""
    at = lambda q, t: (o[0] + q * math.cos(math.radians(t)), o[1] - q * math.sin(math.radians(t)))
    (x, y), (u, v) = at(r, a), at(r, b)
    f.path(f"M{x:.1f} {y:.1f}A{r} {r} 0 {int(b - a > 180)} 0 {u:.1f} {v:.1f}", k)
    for t in (a, b):
        (x, y), (u, v) = at(r - 5, t), at(r + 5, t)
        f.line(x, y, u, v, k)


FRIENDS = ((-75, 75), (45, 195), (165, 315))
minus = lambda n: str(n).replace("-", "−")

with Fig("lamp", 236) as f:
    o = (128, 118)
    at = lambda q, t: (o[0] + q * math.cos(math.radians(t)), o[1] - q * math.sin(math.radians(t)))
    for i, (a, b) in enumerate(FRIENDS):
        u, v = FRIENDS[(i + 1) % 3]
        lo = u if u > a else u + 360          # the overlap with the next friend
        assert b - lo == 30
        (x, y), (p, q) = at(94, lo), at(94, b)
        f.path(f"M{o[0]} {o[1]}L{x:.1f} {y:.1f}A94 94 0 0 0 {p:.1f} {q:.1f}Z", "wash")
    for i, (a, b) in enumerate(FRIENDS):
        r = 58 + 14 * i
        sector(f, o, r, a, b, ("l", "x", "l")[i])
        x, y = at((36, 52, 101)[i], (a + b) / 2)
        f.text(x, y + 4, ("first", "second", "third")[i], size=12)
    for t, words in ((60, ("60", "60")), (180, ("180", "180")), (300, ("300", "−60"))):
        x, y = at(109, t)
        f.text(x, y + 4, words[0] if words[0] == words[1] else " / ".join(words), size=12)
    f.dot(*o, "a", 5)

# The strip: places across, the written numbers upwards.
with Fig("unrolled", 196) as f:
    X, Y = (lambda t: 40 + (t + 75) * .5), (lambda n: 150 - (n + 75) * .33)
    for t in (-60, 300):
        f.line(X(t), 18, X(t), 164, "h")
    f.line(X(-75), 164, X(315), 164, "h")
    for i, (a, b) in enumerate(FRIENDS):
        d = 5 * (i - 1)
        f.line(X(a), Y(a) + d, X(b), Y(b) + d, ("l", "x", "l")[i])
    for n in (-60, 300):
        f.dot(X(n), Y(n) + (-5 if n < 0 else 5), "a", 4)
    f.text(X(-60) + 9, Y(-60) + 10, "−60", "start", 12); f.text(X(300) - 9, Y(300) + 2, "300", "end", 12)
    f.text(X(-60), 182, "same place", size=12); f.text(X(300), 182, "same place", size=12)

with Fig("two", 172) as f:
    o = (128, 86)
    for a, b in ((80, 100), (260, 280)):
        p, q = [(o[0] + 74 * math.cos(math.radians(t)), o[1] - 74 * math.sin(math.radians(t))) for t in (a, b)]
        f.path(f"M{o[0]} {o[1]}L{p[0]:.1f} {p[1]:.1f}A74 74 0 0 0 {q[0]:.1f} {q[1]:.1f}Z", "wash")
    sector(f, o, 50, -100, 100); sector(f, o, 66, 80, 280, "x")
    f.text(o[0] + 28, o[1] + 4, "first", size=12); f.text(o[0] - 96, o[1] + 4, "second", size=12)
    f.dot(*o, "a", 5)


# ---------------------------------------------------------------- what do all local solutions together make
page("dev.top.choices.classes.paper-rings")


def band(f, o, r, w, a, b, squash=.5, k="wash"):
    """A piece of a flat ring in perspective, from the angle a to b."""
    at = lambda q, t: (o[0] + q * math.cos(math.radians(t)), o[1] - squash * q * math.sin(math.radians(t)))
    n = 24
    out = [at(r + w, a + (b - a) * i / n) for i in range(n + 1)] + [at(r - w, b - (b - a) * i / n) for i in range(n + 1)]
    f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in out) + "Z", k)
    f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in out) + "Z", "h")


with Fig("ring", 176) as f:
    o = (128, 88)
    for i, a in enumerate((-30, 90, 210)):
        band(f, o, 84, 20, a + 3, a + 117, .72)
        t = math.radians(a + 60)
        f.text(o[0] + 84 * math.cos(t), o[1] - .72 * 84 * math.sin(t) + 5, str(i))
    for a in (-30, 90, 210):
        t = math.radians(a)
        f.line(o[0] + 62 * math.cos(t), o[1] - .72 * 62 * math.sin(t), o[0] + 106 * math.cos(t), o[1] - .72 * 106 * math.sin(t), "x")

# Lines of equal reading on a strip: with a constant unit, and with one that doubles.
with Fig("stretch", 200) as f:
    for top, unit in ((14, lambda s: 7), (112, lambda s: 7 * 2 ** s)):
        f.box(28, top, 200, 62, "wash", r=2)
        for m in range(-4, 5):
            pts = [(28 + 200 * i / 40, top + 31 - m * unit(i / 40)) for i in range(41)]
            pts = [q for q in pts if top <= q[1] <= top + 62]
            f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), "l" if m else "x")
            if m % 2 == 0:
                f.text(20, pts[0][1] + 4, minus(m), "end", 10.5)
                if pts[-1][0] > 227:
                    f.text(236, pts[-1][1] + 4, minus(m), "start", 10.5)

# The strip whose ends fit only after a half turn.
with Fig("mobius", 92) as f:
    f.box(28, 22, 200, 48, "wash", r=2)
    f.line(28, 22, 228, 22, "h"); f.line(28, 70, 228, 70, "h")
    f.arrow(28, 74, 28, 18, 0, cut=(4, 4)); f.arrow(228, 18, 228, 74, 0, cut=(4, 4))


# ---------------------------------------------------------------- when is there nothing to obstruct
page("dev.top.sheaves.partition.everybody-gives-way")


def written(x):
    """What stands at the direction x, from -45 to 405, after the first friend has given way."""
    x = (x + 45) % 360 - 45
    return x + 4 * (45 - x) if x < 45 else x


with Fig("flat", 190) as f:
    X, Y = (lambda x: 22 + 212 * (x + 45) / 405), (lambda v: 150 - 126 * v / 360)
    f.line(22, Y(0), 236, Y(0), "h")
    for v in (45, 180, 315):
        f.line(22, Y(v), 236, Y(v), "h"); f.text(18, Y(v) + 4, str(v), "end", 10)
    curve(f, lambda x: x, 45, 315, X, Y)
    curve(f, written, -45, 44.99, X, Y, "x")
    curve(f, written, 315, 360, X, Y, "x")
    for x in (-45, 45, 180, 315):
        f.text(X(x), 168, str(x).replace("-", "−"), size=11)

with Fig("weights", 150) as f:
    sets = [(0, 4.4), (3, 8), (6.8, 11)]
    X, Y = (lambda x: 16 + 224 * x / 11), (lambda v: 86 - 62 * v)
    # the ends 0 and 11 are the ends of the picture, not of the first and the last interval
    def dist(k, x):
        a, b = sets[k]
        return max(0, min([1] + ([x - a] if k else []) + ([b - x] if k < 2 else [])))
    def weight(k, x):
        a = [dist(i, x) for i in range(3)]
        cut = [max(0, v - max(a) / 2) for v in a]
        return cut[k] / sum(cut)
    f.line(16, Y(0), 240, Y(0), "h")
    for k, (a, b) in enumerate(sets):
        assert all(abs(sum(weight(i, x / 50) for i in range(3)) - 1) < 1e-9 for x in range(551))
        assert weight(k, b - .05 if k < 2 else a + .05) == 0
        lo, hi = max(0, a), min(11, b)
        curve(f, lambda x: weight(k, x), lo, hi, X, Y, "lx"[k == 1], 240)
        y = 104 + 15 * k
        f.line(X(lo), y, X(hi), y, "lx"[k == 1])
        f.text(X((lo + hi) / 2), y - 4, f"_U_{'₁₂₃'[k]}", size=11)


# ---------------------------------------------------------------- what the pattern of the overlaps knows
page("dev.top.sheaves.nerve.impossible-triangle")

with Fig("triangle", 226) as f:
    # x1 + x2 + x3 = S, and x_k is the distance from the k-th side, counted in half widths of a bar
    S, far = 10, 112
    V = [(128 + far * math.sin(t) * 1.16, 140 - far * math.cos(t) * 1.16) for t in (0, 2 * math.pi / 3, 4 * math.pi / 3)]

    def at(x):
        assert sum(x) == S
        return sum(x[k] * V[k][0] for k in range(3)) / S, sum(x[k] * V[k][1] for k in range(3)) / S

    face = [(0, S - 1, 1), (0, 1, S - 1), (S - 3, 1, 2), (S - 4, 2, 2), (1, 2, S - 3), (1, S - 1, 0)]
    for turn, k in enumerate(("wash", None, "a")):
        pts = [at(tuple(x[(i - turn) % 3] for i in range(3))) for x in face]
        d = "M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + "Z"
        if k:
            f.path(d, k)
        f.path(d, "l", ' fill="none"')

with Fig("stars", 150) as f:
    P = {"a": (40, 40), "b": (128, 24), "c": (112, 112), "d": (208, 92)}
    edges = ("ab", "bc", "ca", "bd", "cd")
    for e in edges:
        f.line(*P[e[0]], *P[e[1]], "h")
    for e in edges:
        if "b" in e:
            (x, y), (u, v) = P["b"], P[e.replace("b", "")]
            f.line(x, y, u + (x - u) * .07, v + (y - v) * .07, "x")
    for n, (x, y) in P.items():
        f.dot(x, y, "b" if n == "b" else "a", 4.4 if n == "b" else 3.4)
    f.text(128, 14, "_v_", size=13)
    assert len(edges) - len(P) + 1 == 2

with Fig("twoarcs", 128) as f:
    def arc(o, r, a, b, k):
        pts = [(o[0] + r * math.cos(math.radians(a + (b - a) * i / 40)), o[1] - r * math.sin(math.radians(a + (b - a) * i / 40))) for i in range(41)]
        f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), k)
    o = (62, 56)
    arc(o, 40, -20, 200, "l"); arc(o, 46, 160, 380, "x")
    f.line(136, 53, 204, 53, "l"); f.line(180, 59, 244, 59, "x")
    for x in (62, 190):
        f.line(x - 22, 120, x + 22, 120, "l"); f.dot(x - 22, 120, "a", 3.4); f.dot(x + 22, 120, "a", 3.4)
