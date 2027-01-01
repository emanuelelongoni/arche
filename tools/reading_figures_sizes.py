"""Draw the figures of the readings on the sizes of sets. Every position that states something is computed.

    python3 tools/reading_figures_sizes.py
"""
import math
from fractions import Fraction as Q

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1


def frac(f, x, y, v, size=15):
    """A fraction with a bar, its middle at (x, y)."""
    w = size * .32 * max(len(str(v.numerator)), len(str(v.denominator))) + 3
    f.text(x, y - 4, str(v.numerator), size=size); f.text(x, y + size * .82, str(v.denominator), size=size)
    f.line(x - w, y, x + w, y)


# ---------------------------------------------------------------- What fits into a list?
reading("dev.set.match.next-fraction.no-fraction-twice")

with Fig("table", 196) as f:
    X, Y = lambda p: 34 + 42 * (p - 1), lambda q: 24 + 42 * (q - 1)
    walk = [(p, s - p) for s in range(2, 8) for p in range(1, s)]
    walk = [(p, q) for p, q in walk if p <= 5 and q <= 4 and p + q <= 6]
    for (p, q), (r, s) in zip(walk, walk[1:]):
        if p + q == r + s:
            a = math.hypot(X(r) - X(p), Y(s) - Y(q)); u, v = (X(r) - X(p)) / a, (Y(s) - Y(q)) / a
            f.line(X(p) + 15 * u, Y(q) + 15 * v, X(r) - 15 * u, Y(s) - 15 * v)
    for p in range(1, 6):
        for q in range(1, 5):
            if p + q <= 6 or (p, q) in ((5, 2), (4, 3), (3, 4)):
                size = 13
                w = 5
                again = math.gcd(p, q) > 1
                if again: f.raw(f'<g opacity=".45">')
                f.text(X(p), Y(q) - 3, str(p), size=size); f.text(X(p), Y(q) + 12, str(q), size=size)
                f.path(f"M{n1(X(p) - w)} {n1(Y(q))}H{n1(X(p) + w)}", "l")
                if again: f.raw("</g>")
    f.text(X(5) + 34, Y(1) + 5, "…"); f.text(X(1), Y(4) + 38, "⋮")

rows = [[Q(1)]]
for _ in range(3):
    rows.append([c for v in rows[-1] for c in (Q(v.numerator, v.numerator + v.denominator), Q(v.numerator + v.denominator, v.denominator))])
x = Q(1)
for v in [v for r in rows for v in r]:
    assert v == x
    x = 1 / (2 * math.floor(x) + 1 - x)

with Fig("tree", 392, 640) as f:
    pos = [[(320 + 604 * ((j + .5) / len(r) - .5), 36 + 100 * i) for j in range(len(r))] for i, r in enumerate(rows)]
    for i in range(3):
        for j, (a, b) in enumerate(pos[i]):
            for k in (0, 1):
                c, d = pos[i + 1][2 * j + k]
                f.line(a + (c - a) * .25, b + 27, c - (c - a) * .18, d - 32, "h")
    # The thread: along each row, and from its end to the beginning of the next one.
    for i, r in enumerate(pos):
        for (a, b), (c, d) in zip(r, r[1:]):
            f.path(f"M{n1(a + 19)} {n1(b)}H{n1(c - 19)}", "l", ' style="stroke:var(--moss);stroke-width:2.4"')
        if i < 3:
            (a, b), (c, d) = r[-1], pos[i + 1][0]
            m = (b + d) / 2 + 6
            f.path(f"M{n1(a + 19)} {n1(b)}C{n1(a + 60)} {n1(b)} {n1(a + 60)} {n1(m)} {n1(a)} {n1(m)}H{n1(c)}C{n1(c - 44)} {n1(m)} {n1(c - 44)} {n1(d)} {n1(c - 19)} {n1(d)}", "l", ' style="stroke:var(--moss);stroke-width:1.5" stroke-dasharray="2 5"')
    n = 1
    for r, q in zip(rows, pos):
        for v, (a, b) in zip(r, q):
            frac(f, a, b, v, 26); f.text(a, b + 42, str(n), size=17); n += 1

# If s leads from x to y, it leads from a child of x to the next child, and on to the left child of y.
with Fig("next", 126) as f:
    x, y = (76, 26), (180, 26)
    kids = [(46, 100), (106, 100), (150, 100), (210, 100)]
    for p, (a, b) in ((x, kids[:2]), (y, kids[2:])):
        for c in (a, b):
            f.line(p[0] + (c[0] - p[0]) * .15, p[1] + 10, c[0] - (c[0] - p[0]) * .12, c[1] - 10, "h")
    f.arrow(*x, *y, -10, cut=(12, 12)); f.arrow(*kids[0], *kids[1], 14, cut=(9, 9)); f.arrow(*kids[1], *kids[2], 11, cut=(8, 8))
    f.text(x[0], x[1] + 5, "_x_"); f.text(y[0], y[1] + 5, "_y_")
    for i, (a, b) in enumerate(kids):
        f.dot(a, b, "a" if i < 3 else "c", 4.2)


# ---------------------------------------------------------------- What is always larger?
reading("dev.set.match.missing-set.never-on-the-list")

ROWS = ["011010", "110100", "010011", "101101", "001110", "110001"]


def table(name, places):
    """Six rows, one marked place in each, and the row that disagrees at these places. No column twice."""
    assert sorted(places) == list(range(6))
    new = [""] * 6
    for r, j in zip(ROWS, places):
        new[j] = "10"[int(r[j])]
    assert all(r[j] != new[j] for r, j in zip(ROWS, places))
    with Fig(name, 194) as f:
        X, Y = lambda j: 58 + 28 * j, lambda i: 18 + 23 * i
        for i, (r, p) in enumerate(zip(ROWS, places)):
            f.box(X(p) - 11, Y(i) - 11, 22, 22, "wash", 6)
            for j, c in enumerate(r):
                f.text(X(j), Y(i) + 5, c, size=14)
        f.line(44, 152, 212, 152, "h")
        for j, c in enumerate(new):
            f.box(X(j) - 11, 162, 22, 22, "wash", 6); f.text(X(j), 178, c, size=14)


table("diagonal", range(6))
table("others", [2, 0, 3, 1, 5, 4])


# ---------------------------------------------------------------- How are two injections turned into a bijection?
reading("dev.set.match.two-parts.disc-and-square")

STRONG = ' style="stroke-width:2.6;stroke:var(--a)"'

with Fig("ladder", 136) as f:
    X = lambda n: 24 + 40 * n
    top, low = 34, 100
    for n in range(6):
        if n < 5:
            for (a, b, c, d), use in (((X(n), top, X(n + 1), low), n % 2 == 0), ((X(n), low, X(n + 1), top), n % 2 == 0)):
                l = math.hypot(c - a, d - b); u, v = (c - a) / l, (d - b) / l
                f.path(f"M{n1(a + 9 * u)} {n1(b + 9 * v)}L{n1(c - 9 * u)} {n1(d - 9 * v)}", "l" if use else "h", STRONG if use else "")
        f.dot(X(n), top, "a"); f.dot(X(n), low, "b")
        f.text(X(n), top - 14, str(n)); f.text(X(n), low + 24, str(n))

c = 1 / math.sqrt(2)


def square(f, x, y, h, k="l", more=""):
    f.path(f"M{n1(x - h)} {n1(y - h)}H{n1(x + h)}V{n1(y + h)}H{n1(x - h)}Z", k, more)


with Fig("inside", 200) as f:
    for i in range(9):
        r = 92 * c ** i
        square(f, 128, 100, r); f.raw(f'<circle class="l" cx="128" cy="100" r="{n1(r)}"/>')

with Fig("cut", 300, 640) as f:
    dark, light = ' style="fill:var(--canopy)"', ' style="fill:var(--moss-soft)"'
    R = 136
    circ = lambda x, r, k: f.raw(f'<circle cx="{x}" cy="150" r="{n1(r)}"{k}/>')
    for i in range(12):
        r = R * c ** i
        circ(160, r, dark); square(f, 160, 150, r * c, "", light)
    for i in range(12):
        r = R * c ** i
        square(f, 480, 150, r, "", light); circ(480, r, dark)

with Fig("frames", 180) as f:
    r = 82
    square(f, 128, 90, r, "wash"); f.raw(f'<circle cx="128" cy="90" r="{r}" style="fill:var(--air)"/>')
    square(f, 128, 90, r); f.raw(f'<circle class="l" cx="128" cy="90" r="{r}"/>')

with Fig("lines", 176) as f:
    X = [44, 128, 212]
    names = [("begins", "in _X_"), ("begins", "in _Y_"), ("has no", "beginning")]
    for k, x in enumerate(X):
        n = 5
        for i in range(n):
            y = 20 + 26 * i
            up = (i + k) % 2 == 0
            f.dot(x - 13 if up else x + 13, y, "a" if up else "b")
            if i < n - 1:
                a, b = (x - 13, x + 13) if up else (x + 13, x - 13)
                f.arrow(a, y, b, y + 26, 0, "l", cut=(7, 7))
        f.path(f"M{n1(x)} {20 + 26 * n - 16}V{20 + 26 * n - 6}", "h", ' stroke-dasharray="2 3"')
        if k == 2:
            f.path(f"M{n1(x)} 0V12", "h", ' stroke-dasharray="2 3"')
        f.text(x, 154, names[k][0], size=12); f.text(x, 169, names[k][1], size=12)

with Fig("third", 100) as f:
    X = lambda t: 24 + 208 * t
    for t in (0, 1):
        f.arrow(X(t), 26, X((1 + t) / 3), 74, 0, "h", cut=(7, 7))
    f.line(X(0), 26, X(1), 26); f.dot(X(0), 26, "a"); f.dot(X(1), 26, "a")
    f.line(X(0) + 5, 74, X(1) - 5, 74); ring(f, X(0), 74, 4.6, "l"); ring(f, X(1), 74, 4.6, "l")
    f.path(f"M{n1(X(1/3))} 74H{n1(X(2/3))}", "l", ' style="stroke-width:5;stroke:var(--b)"')
    f.text(X(0), 12, "0"); f.text(X(1), 12, "1"); f.text(X(1/3), 97, "⅓"); f.text(X(2/3), 97, "⅔")


# ---------------------------------------------------------------- Has a square more points than its side?
reading("dev.set.size.continuum.weaving-two-decimals")

with Fig("squeeze", 122) as f:
    U = lambda x: 128 + 21 * x                      # the line
    V = lambda x: 128 + 100 * x / (1 + abs(x))      # its place between -1 and 1
    f.line(8, 28, 248, 28); f.line(V(0) - 97, 88, V(0) + 97, 88)
    for x in range(-5, 6):
        f.line(U(x), 34, V(x), 82, "h"); f.dot(U(x), 28, "a", 3.4); f.dot(V(x), 88, "a", 3.4)
    for s in (-1, 1):
        ring(f, 128 + 100 * s, 88, 4, "l")
        f.text(128 + 100 * s, 113, "1" if s > 0 else "−1")
    f.text(128, 14, "0"); f.text(128, 113, "0"); f.text(U(5), 14, "5"); f.text(U(-5), 14, "−5")

with Fig("table", 176) as f:
    X, Y = lambda k: 76 + 36 * k, lambda m: 24 + 36 * m
    ans = ["10110", "00100", "11110", "00110"]
    walk = [(s - k, k) for s in range(5) for k in range(s + 1) if s - k < 4]
    for (m, k), (p, q) in zip(walk, walk[1:]):
        if m + k == p + q:
            f.line(X(k) + 9, Y(m) - 9, X(q) - 9, Y(p) + 9)
    for m, r in enumerate(ans):
        f.text(30, Y(m) + 5, f"_x_{'₀₁₂₃'[m]}")
        for k, c in enumerate(r):
            f.text(X(k), Y(m) + 5, c)
    f.text(X(4) + 26, Y(0) + 5, "…"); f.text(X(0), Y(3) + 30, "⋮")

with Fig("circle", 150) as f:
    ring(f, 128, 75, 52)
    a = math.radians(205)
    p, q = (128 + 52 * math.cos(a), 75 + 52 * math.sin(a)), (128 - 52 * math.cos(a), 75 - 52 * math.sin(a))
    dashed(f, *p, *q, "h")
    for t in (a, a + math.pi):                       # both a little more than a third of a turn, in the same sense
        pts = [(128 + 64 * math.cos(t + s), 75 + 64 * math.sin(t + s)) for s in [.18 + .055 * i for i in range(41)]]
        curve(f, pts); (x, y), (u, v) = pts[-4], pts[-1]
        l = math.hypot(u - x, v - y); tx, ty = (u - x) / l, (v - y) / l
        for s in (1, -1):
            f.line(u, v, u - 5.5 * tx + 4 * s * ty, v - 5.5 * ty - 4 * s * tx)
    f.dot(*p, "a", 6); f.dot(*q, "b", 6)


# ---------------------------------------------------------------- How many infinite sets of natural numbers can have almost nothing in common?
reading("dev.set.size.almost-disjoint.room-for-one-more-club")

with Fig("approach", 104) as f:
    # Two real numbers, each with fractions n-th nearer than 1/n; drawn are floor(2^n x) / 2^n without repetition.
    X = lambda t: 128 + 104 * (t - 1.5)
    f.line(8, 52, 248, 52, "h")
    for v, k, name in ((math.sqrt(2) / 2, "a", "_x_"), (math.sqrt(5), "b", "_y_")):
        f.box(X(v) - 27, 34, 54, 36, "wash", 18)
        for q in sorted({math.floor(2 ** n * v) / 2 ** n for n in range(1, 12)} | {math.ceil(3 ** n * v) / 3 ** n for n in range(0, 7)}):
            if 12 < X(q) < 244: f.dot(X(q), 52, k, 3.2)
        f.path(f"M{n1(X(v))} 40V64"); f.text(X(v), 90, name)

with Fig("cut", 92) as f:
    f.line(8, 34, 248, 34, "h")
    f.path("M8 34H176", "l", ' style="stroke-width:13;stroke:var(--moss-soft)"')
    f.path("M8 34H104", "l", ' style="stroke-width:13;stroke:var(--moss)"')
    f.path("M104 22V46M176 22V46")
    f.text(104, 68, "_x_"); f.text(176, 68, "_y_")

with Fig("strips", 236) as f:
    ox, oy, u = 128, 118, 18
    for m, k in ((.5, "a"), (-1.3, "b")):
        w = math.hypot(1, m) * u                     # the vertical half width of a strip of distance 1
        t = 104 if abs(m) < 1 else 66
        f.path(f"M{n1(ox - t)} {n1(oy + m * t - w)}L{n1(ox + t)} {n1(oy - m * t - w)}L{n1(ox + t)} {n1(oy - m * t + w)}L{n1(ox - t)} {n1(oy + m * t + w)}Z", "wash")
        f.line(ox - t, oy + m * t, ox + t, oy - m * t)
    n = 0
    for i in range(-6, 7):
        for j in range(-6, 7):
            a, b = abs(j - .5 * i) / math.hypot(1, .5) < 1, abs(j + 1.3 * i) / math.hypot(1, 1.3) < 1
            n += a and b
            f.dot(ox + u * i, oy - u * j, "c" if a and b else "a" if a and abs(i) < 6 else "b" if b and abs(i) < 4 else "c", 5 if a and b else 3.4 if (a and abs(i) < 6) or (b and abs(i) < 4) else 1.3)
    print("common houses", n)


# ---------------------------------------------------------------- When do endless sequences make a set larger?
reading("dev.set.size.konig-sum.tower-of-sets")

with Fig("step", 168) as f:
    pts = []
    for i, (h, s) in enumerate(((116, 62), (92, 40), (128, 76), (104, 30))):
        x = 34 + 63 * i
        f.box(x - 15, 138 - h, 30, h, "h", 10)
        f.raw(f'<rect class="wash" x="{x - 15}" y="{138 - s}" width="30" height="{s}" rx="10"/>')
        y = 138 - s * .55 if i == 2 else 138 - (h + s) / 2
        assert (y > 138 - s) == (i == 2)
        pts.append((x, y))
        f.text(x, 160, f"_Y_{'₁₂₃₄'[i]}")
    for p, q in zip(pts, pts[1:]):
        f.line(*p, *q)
    for i, (x, y) in enumerate(pts):
        f.dot(x, y, "b" if i == 2 else "a")
    f.text(pts[2][0] + 25, pts[2][1] + 14, "_x_"); f.text(pts[0][0] + 24, pts[0][1] - 6, "_z_₁")

with Fig("colours", 274, 640) as f:
    # Light bands on a dark square. On the left they shrink to nothing at the line `gap`, so that this line is dark.
    def bands(x, c, gap):
        thin = 1 if gap is None else max(0, min(1, (abs(x - gap) - 6) / 70)) ** .5
        for k in range(3):
            mid, half = 40 + 76 * k + 12 * math.sin(.045 * x + 2.1 * k + c), (17 + 7 * math.sin(.07 * x + k + 2 * c)) * thin
            yield mid - half, mid + half
    for x0, c, gap in ((48, 0, 118), (360, 1.3, None)):
        f.raw(f'<rect x="{x0}" y="14" width="232" height="232" style="fill:var(--canopy)"/>')
        for k in range(3):
            edge = [(x, *list(bands(x, c, gap))[k]) for x in range(0, 233, 4)]
            assert all(0 <= u <= v <= 232 for _, u, v in edge)
            f.path("M" + "L".join(f"{n1(x0 + x)} {n1(14 + y)}" for x, y in [(x, u) for x, u, _ in edge] + [(x, v) for x, _, v in reversed(edge)]) + "Z", "", ' style="fill:var(--moss-soft)"')
        if gap:
            assert all(u == v for u, v in bands(gap, c, gap))
            f.path(f"M{x0 + gap} 4V256", "l", ' style="stroke:var(--other);stroke-width:3.5"')
        else:
            for n in range(9):
                x = 20 + 24 * n
                lo, hi = list(bands(x, c, gap))[(2 * n + n // 3) % 3]
                f.path(f"M{x0 + x} 4V256", "l", ' style="stroke:var(--other);stroke-width:1.4"')
                f.raw(f'<circle cx="{x0 + x}" cy="{n1(14 + (lo + hi) / 2)}" r="7" style="fill:var(--other)"/>')

with Fig("tower", 188) as f:
    for n in range(4):
        w = 44 + 48 * n
        f.box(112 - w / 2, 138 - 36 * n, w, 32, "wash", 8)
        f.text(112, 159 - 36 * n, f"_X_{'₀₁₂₃'[n]}")
        if n < 3:
            f.arrow(112 + w / 2 + 2, 152 - 36 * n, 112 + w / 2 + 26, 124 - 36 * n, 9, "h", cut=(3, 3))
    f.text(112, 20, "⋮")


# ---------------------------------------------------------------- Are two copies of an infinite set more than one?
reading("dev.set.size.square.blind-to-the-plane")

with Fig("copies", 170) as f:
    # Some marks that stand for the unknown set B; the same ones three times.
    marks = [-.86, -.47, -.2, .31, .55, .93]
    f.line(20, 24, 236, 24, "h")
    for m in marks: f.dot(128 + 100 * m, 24, "a")
    f.text(128, 50, "the line")
    f.line(52, 104, 204, 104, "h"); f.line(128, 62, 128, 146, "h")
    for m in marks: f.dot(128 + 70 * m, 104, "a"); f.dot(128, 104 - 38 * m, "b")
    f.text(128, 166, "the plane")

with Fig("shift", 92) as f:
    X = lambda n: 30 + 38 * n
    f.box(50, 22, 212, 62, "h", 20)
    for n in range(5):
        f.arrow(X(n), 42, X(n + 1), 42, -12, cut=(7, 8))
        f.text(X(n), 64, "_y_" if n == 0 else f"_x_{'₀₁₂₃'[n - 1]}")
        f.dot(X(n), 42, "b" if n == 0 else "a")
    f.text(X(5) + 8, 46, "…")
    for x, y in ((112, 77), (150, 74), (196, 78)):
        f.dot(x, y, "c", 2.8)

with Fig("border", 276, 640) as f:
    x, y, a, b = 208, 14, 111, 111
    y0 = y + a + b                                   # the lower left corner is (x, y0)
    f.raw(f'<rect x="{x}" y="{y0 - a}" width="{a}" height="{a}" style="fill:var(--canopy)"/>')
    for u, v, w, h in ((x + a + 3, y0 - a, b, a), (x, y0 - a - b - 3, a, b), (x + a + 3, y0 - a - b - 3, b, b)):
        f.raw(f'<rect x="{u}" y="{v}" width="{w}" height="{h}" style="fill:var(--moss-soft)"/>')
    for (u, v), t in (((x + a / 2, y0 - a / 2), "_Y_ × _Y_"), ((x + a + 3 + b / 2, y0 - a / 2), "_Z_ × _Y_"), ((x + a / 2, y0 - a - b / 2 + 2), "_Y_ × _Z_"), ((x + a + 3 + b / 2, y0 - a - b / 2 + 2), "_Z_ × _Z_")):
        f.text(u, v + 5, t, size=17)
        if t == "_Y_ × _Y_": f.out[-1] = f.out[-1].replace('style="', 'style="fill:var(--moss-soft);')
    f.text(x + a / 2, y0 + 26, "_Y_", size=18); f.text(x + a + b / 2, y0 + 26, "_Z_", size=18)
    f.text(x - 20, y0 - a / 2 + 5, "_Y_", size=18); f.text(x - 20, y0 - a - b / 2 + 5, "_Z_", size=18)

with Fig("wild", 250) as f:
    # f(a + b sqrt 2) = a, for fractions a and b with denominators up to 5.
    some = sorted({Q(n, d) for d in range(1, 6) for n in range(-4 * d, 4 * d + 1)})
    X, Y = lambda x: 128 + 74 * x, lambda y: 125 - 74 * y
    f.line(8, 125, 248, 125, "h"); f.line(128, 5, 128, 245, "h")
    at = [(a + b * math.sqrt(2), a) for a in some for b in some if b]
    f.path("".join(f"M{n1(X(x))} {n1(Y(a))}h.1" for x, a in at if abs(x) < 1.6 and abs(a) < 1.6), "l", ' style="stroke:var(--ink-3);stroke-width:2.2;stroke-linecap:round"')
    for a in some:
        if abs(a) < 1.6 and a.denominator <= 4: f.dot(X(a), Y(a), "a", 4)
