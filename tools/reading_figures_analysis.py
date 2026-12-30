"""Draw the figures of the readings on analysis. Positions that state something are computed.

    python3 tools/reading_figures_analysis.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def disc(f, x, y, r, k="wash"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def curve(f, g, X, Y, a, b, k="l", n=80):
    f.path("M" + "L".join(f"{n1(X(a + (b - a) * i / n))} {n1(Y(g(a + (b - a) * i / n)))}" for i in range(n + 1)), k)


def halvings(n):
    v = 0
    while n % 2 == 0:
        n, v = n // 2, v + 1
    return v


# ---------------------------------------------------------------- What can be said with distances alone?
reading("dev.ana.near.limits.distances-alone")

# The sums 1, 3, 7, ..., their difference from -1, and a bar of the length 1/2^v.
with Fig("sums", 158) as f:
    f.text(30, 16, "sum", size=12); f.text(92, 16, "from −1", size=12); f.text(128, 16, "halvings", "start", 12)
    for i in range(5):
        s = 2 ** (i + 1) - 1
        y = 42 + 26 * i
        f.text(30, y, str(s)); f.text(92, y, str(s + 1))
        f.box(128, y - 11, 224 * 2.0 ** -halvings(s + 1), 13, "wash", r=3)
        f.text(128 + 224 * 2.0 ** -halvings(s + 1) + 6, y, str(halvings(s + 1)), "start", 12)

with Fig("third", 104) as f:
    p, q = (84, 52), (172, 52)
    disc(f, *p, 49); disc(f, *q, 49)
    f.line(*p, 128, 40); f.line(128, 40, *q); f.line(*p, *q, "h")
    f.dot(*p); f.dot(*q); f.dot(128, 40, "c")
    f.text(p[0] - 14, 57, "_p_"); f.text(q[0] + 14, 57, "_q_"); f.text(128, 30, "_x_")

# 0 to 15, sorted by the last binary digit first. The path of 15 = 1111 is drawn strongly.
with Fig("tree", 150) as f:
    pos = lambda n, k: sum((n >> i & 1) * 2 ** (k - 1 - i) for i in range(k))
    P = lambda n, k: (128 + ((pos(n, k) + .5) / 2 ** k - .5) * 240, 10 + 28 * k)
    for k in range(4):
        for n in range(2 ** k):
            for m in (n, n + 2 ** k):
                f.line(*P(n, k), *P(m, k + 1), "l" if m == 2 ** (k + 1) - 1 else "h")
    for n in range(16):
        x, y = P(n, 4)
        f.dot(x, y, "a" if n in (1, 3, 7, 15) else "c", 3.4)
        f.text(x, y + 19, str(n), size=11.5)

with Fig("ball", 128) as f:
    at = lambda n: 128 + (n - 5) * 6.6
    for y, near in ((26, lambda n: n == 5 or halvings(n - 5) >= 3), (84, lambda n: abs(n - 5) < 4)):
        for n in range(-13, 24):
            f.dot(at(n), y, "a" if near(n) else "c", 3.4 if near(n) else 1.6)
            if near(n) and (y < 50 or n in (2, 5, 8)):
                f.text(at(n), y + 21, str(n).replace("-", "−"), size=12)

# Strips of equal height around 1/p for p = 0.8 and p = 0.25, and what 1/x sends into them.
with Fig("reciprocal", 190) as f:
    X, Y = (lambda x: 24 + 214 * x), (lambda y: 168 - 26 * y)
    e = .5
    for p in (.8, .25):
        lo, hi = 1 / p - e, 1 / p + e
        f.box(X(0), Y(hi), 214, Y(lo) - Y(hi), "wash", r=0)
        for x in (1 / hi, min(1, 1 / lo)):
            f.line(X(x), Y(1 / x), X(x), Y(0), "h")
        f.line(X(1 / hi), Y(0), X(min(1, 1 / lo)), Y(0), "x")
    f.line(X(0), Y(0), X(1), Y(0), "h"); f.line(X(0), Y(0), X(0), Y(6), "h")
    curve(f, lambda x: 1 / x, X, Y, 1 / 6, 1)
    f.text(X(0), 185, "0"); f.text(X(1), 185, "1"); f.text(X(.25), 185, "_p_", size=13); f.text(X(.8), 185, "_q_", size=13)

with Fig("root", 142) as f:
    X, Y = (lambda x: 22 + 212 * x), (lambda y: 118 - 100 * y)
    f.line(X(0), Y(0), X(1), Y(0), "h")
    for x in (1, 1 / 4, 1 / 16, 1 / 64):
        f.line(X(0), Y(0), X(x), Y(math.sqrt(x)), "h"); f.dot(X(x), Y(math.sqrt(x)), "a", 3.4)
    f.path("M" + "L".join(f"{n1(X((i / 60) ** 2))} {n1(Y(i / 60))}" for i in range(61)))
    f.text(X(0), 136, "0"); f.text(X(1), 136, "1"); f.text(X(1 / 4), 136, "¼")

# Witnesses at distances just below 1, 1/2, 1/3, ... from p, and images outside the ball around f(p).
with Fig("witnesses", 134) as f:
    R = 54
    for n in (1, 2, 3, 4):
        disc(f, 62, 60, R / n, "h")
    for n in range(1, 8):
        t = 2.4 * n
        f.dot(62 + .84 * R / n * math.cos(t), 60 + .84 * R / n * math.sin(t), "b", 3)
    f.dot(62, 60, "a", 3)
    disc(f, 196, 60, 32); f.dot(196, 60, "a", 3)
    for n in range(1, 8):
        t = 2.4 * n + 1
        r = 38 + 3 * (n * 5 % 4)
        f.dot(196 + r * math.cos(t), 60 + r * math.sin(t), "b", 3)
    f.arrow(114, 14, 160, 14, bend=-6, cut=(0, 0)); f.text(137, 30, "_f_")
    f.text(62, 126, "_p_"); f.text(196, 126, "_f_(_p_)")

# ---------------------------------------------------------------- What do fixed points know about the space?
reading("dev.ana.contract.converse.what-fixed-points-know")

chairs = {7: 3, 3: 1, 1: 0, 0: 0}
assert all(abs(chairs[a] - chairs[b]) < abs(a - b) for a in chairs for b in chairs if a != b)
with Fig("chairs", 96) as f:
    at = lambda n: 24 + n * 30
    f.line(at(0) - 8, 62, at(7) + 8, 62, "h")
    for a, b in chairs.items():
        if a != b:
            f.arrow(at(a), 62, at(b), 62, bend=9 * (a - b) + 8, cut=(8, 8))
        f.dot(at(a), 62, "a" if a == b else "b"); f.text(at(a), 84, str(a))

with Fig("moves", 150) as f:
    X, Y = (lambda x: 26 + (x - 1) * 21), (lambda y: 122 - 100 * y)
    f.line(X(1), Y(0), 246, Y(0), "h"); f.path(f"M241 {n1(Y(0) - 4)}L246 {n1(Y(0))}L241 {n1(Y(0) + 4)}", "h")
    curve(f, lambda x: 1 / x, X, Y, 1, 11.2)
    for x in (1, 2, 4, 8):
        f.line(X(x), Y(0), X(x), Y(1 / x)); f.dot(X(x), Y(1 / x), "a", 3.4); f.text(X(x), 142, str(x))
    f.text(X(4) + 10, Y(1 / 4) - 14, "1/_x_", "start")

# The terms 1/2^n and the jump x_n -> x_(n+2): all terms from the place n+2 on are within half the distance from
# x_n to its nearest neighbour x_(n+1).
with Fig("jump", 104) as f:
    at = lambda v: 16 + v * 436
    f.line(at(0), 62, at(.5) + 8, 62, "h")
    f.dot(at(0), 62, "c", 4.6)
    for n in range(1, 9):
        if n <= 3:
            f.arrow(at(2.0 ** -n), 62, at(2.0 ** -(n + 2)), 62, bend=[0, 44, 26, 15][n], cut=(6, 6))
        f.dot(at(2.0 ** -n), 62, "a", 4.2 if n < 5 else 2.4)
        if n <= 3:
            f.text(at(2.0 ** -n), 84, "_x_" + "₁₂₃"[n - 1])

with Fig("waves", 96) as f:
    X, Y = (lambda x: 20 + 216 * x), (lambda y: 48 - 34 * y)
    u = [1 + (58 - 1) * i / 1600 for i in range(1601)]
    f.path("M" + "L".join(f"{n1(X(1 / t))} {n1(Y(math.sin(t)))}" for t in u), "l")

# The walk of (x, y) -> (10 y, x / 20) from (0, 1). One unit upwards is drawn as long as ten to the right.
with Fig("tilt", 156) as f:
    X, Y = (lambda x: 28 + x * 20), (lambda y: 130 - y * 104)
    f.line(X(0), Y(0), X(10) + 14, Y(0), "h"); f.line(X(0), Y(0), X(0), Y(1) - 14, "h")
    w = [(0.0, 1.0)]
    for _ in range(7):
        x, y = w[-1]; w.append((10 * y, x / 20))
    for i, (a, b) in enumerate(zip(w, w[1:])):
        if i < 5:
            f.arrow(X(a[0]), Y(a[1]), X(b[0]), Y(b[1]), bend=0, cut=(6, 6), k="l" if i < 2 else "h")
    for i, p in enumerate(w):
        f.dot(X(p[0]), Y(p[1]), "a" if i % 2 == 0 else "b", 4.2 if i < 5 else 2.6)
    f.dot(X(0), Y(0), "c", 4)
    f.text(X(10), 150, "10"); f.text(X(5), 150, "5"); f.text(14, Y(1) + 5, "1"); f.text(12, Y(.5) + 5, "½")

# The step z -> A z with A = diag(1/2, -1/3) + a point on the mirror: it commutes with the reflection in the line y = 0.
with Fig("mirror", 132) as f:
    S = lambda p: (.5 * p[0], -.45 * p[1])
    P = lambda p: (52 + 160 * p[0], 66 - 50 * p[1])
    f.line(14, 66, 242, 66, "h")
    for s, k in ((1, "a"), (-1, "b")):
        w = [(1.1, s * 1.0)]
        for _ in range(3):
            w.append(S(w[-1]))
        for a, b in zip(w, w[1:]):
            f.arrow(*P(a), *P(b), cut=(6, 6), k="l" if s == 1 else "h")
        for p in w:
            f.dot(*P(p), k, 3.6)
    f.dot(*P((0, 0)), "c", 5); f.text(P((0, 0))[0] - 14, 62, "_p_")

# x, Tx, TTx and TTTx with shrinking moves.
with Fig("less", 52) as f:
    xs, step = [26.0], 88.0
    for _ in range(4):
        xs.append(xs[-1] + step); step *= .55
    for a, b in zip(xs, xs[1:]):
        f.arrow(a, 30, b, 30, bend=-13, cut=(6, 6), head=3.4)
    for x, s in zip(xs, ("_x_", "_Tx_", "", "", "")):
        f.dot(x, 30, "a", 3.8); f.text(x, 48, s, size=13)


# ---------------------------------------------------------------- How does Newton's method find a root?
reading("dev.ana.deriv.newton.what-was-dropped")

# A square of side 1, two strips of width 1/2, and the corner: together a square of side 3/2.
with Fig("corner", 190) as f:
    s, x, y = 104, 40, 176
    f.box(x, y - s, s, s, "wash", r=0)
    for u, v, w, h in ((x + s, y - s, s / 2, s), (x, y - 1.5 * s, s, s / 2)):
        f.box(u, v, w, h, "l", r=0)
    f.path(f"M{x + s} {n1(y - 1.5 * s)}h{n1(s / 2)}v{n1(s / 2)}", "h")
    f.text(x + s / 2, y - s / 2 + 5, "1"); f.text(x + 1.25 * s, y - s / 2 + 5, "½"); f.text(x + s / 2, y - 1.25 * s + 5, "½")
    f.text(x + 1.25 * s, y - 1.25 * s + 5, "¼")
    f.text(x - 14, y - .75 * s + 5, "3/2")

# A square from which two strips are cut that overlap in a corner.
with Fig("cut", 172) as f:
    s, h, x, y = 140, 30, 50, 162
    f.box(x, y - s + h, s - h, s - h, "wash", r=0)
    f.box(x, y - s, s, s, "l", r=0)
    f.line(x + s - h, y - s, x + s - h, y); f.line(x, y - s + h, x + s, y - s + h)
    f.path(f"M{x + s - h} {y - s + h}L{x + s} {y - s}M{x + s - h} {y - s + h / 2}L{x + s - h / 2} {y - s}M{x + s - h / 2} {y - s + h}L{x + s} {y - s + h / 2}", "h")
    f.text(x + (s - h) / 2, y - (s - h) / 2 + 5, "17/12")
    f.text(x + s + 24, y - s + h / 2 + 5, "twice", size=12); f.text(x + s / 2, y - s - 6 + 0, "3/2", size=12)

# y = x^2 - 2 near its zero, with one step of the method from x = 2.6.
with Fig("tangent", 176) as f:
    X, Y = (lambda x: 20 + (x - .9) * 112), (lambda y: 134 - 23 * y)
    g, x = (lambda x: x * x - 2), 2.6
    u = x - g(x) / (2 * x)
    f.line(12, Y(0), 246, Y(0), "h")
    curve(f, g, X, Y, .95, 2.72)
    f.line(X(u - .2), Y(-.2 * 2 * x), X(2.7), Y(g(x) + .1 * 2 * x), "h")
    f.line(X(x), Y(0), X(x), Y(g(x)), "h"); f.line(X(u), Y(0), X(u), Y(g(u)))
    f.dot(X(x), Y(0), "a", 3.8); f.dot(X(u), Y(0), "a", 3.8); f.dot(X(x), Y(g(x)), "a", 3.8); f.dot(X(2 ** .5), Y(0), "c", 4.4)
    f.text(X(x), Y(0) + 20, "_x_"); f.text(X(u) + 4, Y(0) + 20, "_x_′"); f.text(X(2 ** .5) - 2, Y(0) + 20, "_z_")

# The remainders modulo 7, the seven that continue 3 modulo 49, the seven that continue 10 modulo 343.
with Fig("nest", 150) as f:
    rows = [list(range(7)), [3 + 7 * t for t in range(7)], [10 + 49 * t for t in range(7)]]
    X = lambda i: 24 + 34.5 * i
    good = [[c for c in r if (c * c - 2) % 7 ** (k + 1) == 0] for k, r in enumerate(rows)]
    assert good == [[3, 4], [10], [108]]
    for k, r in enumerate(rows):
        y = 20 + 52 * k
        for i, c in enumerate(r):
            if c == (3, 10, 108)[k]:
                f.box(X(i) - 16, y - 13, 32, 24, "wash", r=8)
                if k < 2:
                    f.line(X(i), y + 11, X(0) - 12, y + 37, "h"); f.line(X(i), y + 11, X(6) + 12, y + 37, "h")
            f.text(X(i), y + 5, str(c), size=12)

# Newton's method for (z - a)(z - b) in the plane, with the line in the middle and two walks.
with Fig("halves", 170) as f:
    a, b = complex(-1, -.35), complex(1, .35)
    P = lambda z: (128 + 62 * z.real, 85 - 62 * z.imag)
    m, d = (a + b) / 2, (b - a) * 1j / abs(b - a)
    e = 1.45
    q = [P(m + d * e), P(m - d * e)]
    f.line(*q[0], *q[1], "h")
    for z in (complex(-.75, 1.1), complex(1.5, -1.1)):
        k = 0
        while min(abs(z - a), abs(z - b)) > .03 and k < 6:
            w = z - (z - a) * (z - b) / (2 * z - a - b)
            if abs(w - z) > .16:
                f.arrow(*P(z), *P(w), cut=(5, 6), head=3.6)
            f.dot(*P(z), "c" if k == 0 else "b", 4.2 if k == 0 else 3); z = w; k += 1
    for z, s, t in ((a, "_a_", -14), (b, "_b_", 14)):
        f.dot(*P(z), "a", 5); f.text(P(z)[0] + t, P(z)[1] + 5, s)

# z^3 = 1: every start on a grid, in the tone of the root that the walk has reached.
with Fig("three", 256) as f:
    roots = [complex(1, 0), complex(-.5, 3 ** .5 / 2), complex(-.5, -3 ** .5 / 2)]
    N, R = 128, 1.6

    def basin(z):
        for _ in range(60):
            if z == 0:
                return None
            z = z - (z ** 3 - 1) / (3 * z * z)
        k = min(range(3), key=lambda i: abs(z - roots[i]))
        return k if abs(z - roots[k]) < 1e-6 else None
    tone, d = {0: .06, 1: .2, 2: .5}, ["", "", ""]
    for j in range(N):
        row = [basin(complex(-R + (i + .5) * 2 * R / N, R - (j + .5) * 2 * R / N)) for i in range(N)]
        i = 0
        while i < N:
            k = i
            while k < N and row[k] == row[i]:
                k += 1
            if row[i] is not None:
                d[row[i]] += f"M{2 * i} {2 * j}h{2 * (k - i)}v2h{-2 * (k - i)}z"
            i = k
    for r in (0, 1, 2):
        f.raw(f'<path class="wash" style="fill:currentColor;fill-opacity:{tone[r]};stroke:none" d="{d[r]}"/>')
    for z in roots:
        f.dot(128 + 80 * z.real, 128 - 80 * z.imag, "a", 4)


# ---------------------------------------------------------------- When does a law of change fix the future?
reading("dev.ana.contract.picard.one-future")

# Solutions of x' = -x and of h' = -2 sqrt(h).
with Fig("kitchen", 236) as f:
    X = lambda t: 26 + 62 * t
    for base, start, g in ((104, (.25, .5, .75, 1.0), lambda a, t: a * math.exp(-t)),
                           (214, (.16, .36, .64, 1.0), lambda a, t: max(a ** .5 - t / 1.6, 0) ** 2)):
        Y = lambda v, b=base: b - 84 * v
        f.line(X(0), base, 244, base, "h"); f.line(X(0), base, X(0), base - 92, "h")
        for a in start:
            curve(f, lambda t, a=a: g(a, t), X, Y, 0, 3.4)
            f.dot(X(0), Y(a), "a", 3.2)
    f.text(238, 30, "tea", "end", 13); f.text(238, 142, "bucket", "end", 13)

# h = 0 up to the time c, then (t - c)^2.
with Fig("wait", 132) as f:
    X, Y = (lambda t: 24 + 60 * t), (lambda v: 106 - 84 * v)
    f.line(X(0), Y(0), 246, Y(0), "l")
    for c in (0, .8, 1.6, 2.4):
        curve(f, lambda t, c=c: (t - c) ** 2, X, Y, c, c + 1.08)
        f.dot(X(c), Y(0), "a", 3.4)
    f.text(X(1.6), 126, "_c_"); f.text(X(0), 126, "0")

with Fig("hump", 128) as f:
    v = [10.0 ** k / math.factorial(k) for k in range(31)]
    assert max(v) < 2800 and v[24] > 1 > v[25]
    for k, w in enumerate(v):
        f.box(18 + 7.4 * k, 104 - 92 * w / max(v), 5, max(92 * w / max(v), .5), "wash", r=0)
    f.line(14, 104, 250, 104, "h")
    for k in (0, 10, 20, 30):
        f.text(20.5 + 7.4 * k, 122, str(k), size=12)

# A film with speed at most M in the box of radius r.
with Fig("cone", 160) as f:
    x0, y0, r, h = 34, 78, 58, 150
    f.box(x0, y0 - r, h + 44, 2 * r, "h", r=0)
    f.line(x0, y0, x0 + h, y0 - r); f.line(x0, y0, x0 + h, y0 + r); f.line(x0 + h, y0 - r, x0 + h, y0 + r, "h")
    M = r / h
    g = lambda t: 26 * math.sin(t / 42) * .55 + .04 * t
    assert all(abs(g(t + 1) - g(t)) <= M for t in range(h))
    curve(f, lambda t: g(t), lambda t: x0 + t, lambda v: y0 - v, 0, h)
    f.dot(x0, y0, "a", 4); f.text(x0 - 14, y0 + 5, "_p_"); f.text(x0 + h, y0 + r + 19, "_r_/_M_")
    f.line(x0 + h + 52, y0 - r, x0 + h + 52, y0, "h"); f.line(x0 + h + 48, y0, x0 + h + 56, y0, "h"); f.line(x0 + h + 48, y0 - r, x0 + h + 56, y0 - r, "h"); f.text(x0 + h + 64, y0 - r / 2 + 5, "_r_")

with Fig("swing", 236) as f:
    X, Y = (lambda t: 24 + 33 * t), (lambda v: 48 - 34 * v)
    f.line(X(0), Y(0), 246, Y(0), "h")
    curve(f, math.sin, X, Y, 0, 6.6); curve(f, lambda t: -math.sin(t), X, Y, 0, 6.6, "h"); f.dot(X(.6), Y(math.sin(.6)), "a", 4); f.dot(X(.6), Y(-math.sin(.6)), "b", 4)
    for t in (0, math.pi, 2 * math.pi):
        f.dot(X(t), Y(0), "c", 3.6)
    cx, cy, R = 128, 164, 52
    f.raw(f'<circle class="l" cx="{cx}" cy="{cy}" r="{R}"/>')
    f.line(cx - R - 22, cy, cx + R + 22, cy, "h"); f.line(cx, cy - R - 14, cx, cy + R + 14, "h")
    for s, k in ((1, "a"), (-1, "b")):
        P = lambda t: (cx + R * s * math.sin(t), cy - R * s * math.cos(t))
        f.dot(*P(.6), k, 4.6)
        a, b = P(.75), P(1.25)
        f.arrow(*a, *b, bend=-7 , cut=(1, 1))
    f.text(cx + R + 32, cy + 5, "_x_"); f.text(cx + 12, cy - R - 8, "_v_"); f.text(248, 62, "_t_", "end")


# ---------------------------------------------------------------- How many theorems is one contraction?
reading("dev.ana.contract.banach.one-proof-many-spaces")

LENSES = ((0, 0), (.5, 0), (.25, .5))  # three copies at half size: two below, one above in the middle


def frames(n):
    """The lower left corners of the 3^n squares of side 2^-n."""
    P = [(0.0, 0.0)]
    for _ in range(n):
        P = [(x / 2 + a, y / 2 + b) for a, b in LENSES for x, y in P]
    return P


SHAPES = {
    "cat": [[(.2, .1), (.8, .1), (.92, .45), (.88, .95), (.66, .72), (.34, .72), (.12, .95), (.08, .45)]],
    "letter": [[(.1, .05), (.27, .05), (.36, .3), (.64, .3), (.73, .05), (.9, .05), (.58, .95), (.42, .95)]],
    "dot": [[(.7 + .13 * math.cos(t * math.pi / 5), .3 + .13 * math.sin(t * math.pi / 5)) for t in range(10)]],
}


def print_sheet(f, shape, n, x0, y0, side):
    d = []
    for a, b in frames(n):
        for poly in shape:
            pts = [(x0 + side * (a + u / 2 ** n), y0 + side - side * (b + v / 2 ** n)) for u, v in poly]
            d.append("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + "Z")
    f.raw(f'<path class="a" stroke="none" d="{"".join(d)}"/>')


with Fig("copies", 206) as f:
    for i, shape in enumerate(SHAPES.values()):
        for j, n in enumerate((0, 1, 2, 5)):
            x0, y0 = 4 + 64 * j, 6 + 68 * i
            f.box(x0, y0, 56, 56, "h", r=0)
            print_sheet(f, shape, n, x0, y0, 56)

with Fig("sheets", 72) as f:
    for n in range(4):
        x0, y0, s = 4 + 64 * n, 8, 56
        f.box(x0, y0, s, s, "h", r=0)
        for a, b in frames(n):
            f.box(x0 + s * a, y0 + s - s * (b + 2.0 ** -n), s * 2.0 ** -n, s * 2.0 ** -n, "wash", r=0)
            f.box(x0 + s * a, y0 + s - s * (b + 2.0 ** -n), s * 2.0 ** -n, s * 2.0 ** -n, "h", r=0)

# Barnsley's fern: x -> A x + b, with A = ((p, q), (r, s)).
FERN = ((.85, .04, -.04, .85, 0, 1.6), (.2, -.26, .23, .22, 0, 1.6), (-.15, .28, .26, .24, 0, .44), (0, 0, 0, .16, 0, 0))


def apply(m, x, y):
    return m[0] * x + m[1] * y + m[4], m[2] * x + m[3] * y + m[5]


for p, q, r, s, *_ in FERN:  # the largest factor of a map: the root of the larger eigenvalue of A^T A
    t, d = p * p + q * q + r * r + s * s, p * s - q * r
    assert math.sqrt((t + math.sqrt(t * t - 4 * d * d)) / 2) < .86
with Fig("fern", 250) as f:
    import random
    R, z, pts = random.Random(7), (0.0, 0.0), []
    for i in range(5200):
        z = apply(R.choices(FERN, (.82, .08, .08, .02))[0], *z)
        if i > 60:
            pts.append(z)
    X, Y = (lambda x: 124 + 23.4 * x), (lambda y: 242 - 23.4 * y)
    f.path("".join(f"M{X(x):.1f} {Y(y):.1f}h.8" for x, y in pts), "l")
    x0, x1, y0, y1 = min(p[0] for p in pts), max(p[0] for p in pts), 0, max(p[1] for p in pts)
    for m in ((1, 0, 0, 1, 0, 0),) + FERN[:3]:
        c = [apply(m, *p) for p in ((x0, y0), (x1, y0), (x1, y1), (x0, y1))]
        f.path("M" + "L".join(f"{X(x):.1f} {Y(y):.1f}" for x, y in c) + "Z", "h")

# p -> p - |p|^2 p / 9 on the net of straight lines inside the unit disc.
with Fig("lens", 128) as f:
    def net(cx, g):
        for i in range(-4, 5):
            c = .24 * i
            h = math.sqrt(1 - c * c)
            for turn in (0, 1):
                P = []
                for k in range(41):
                    t = h * (k / 20 - 1)
                    u, v = g(*((c, t) if turn else (t, c)))
                    P.append(f"{cx + 56 * u:.1f} {64 - 56 * v:.1f}")
                f.path("M" + "L".join(P), "l" if i % 2 == 0 else "h")
    net(62, lambda x, y: (x, y))
    # Drawn larger than on the page: with 1/3 in the place of 1/9, so that it can be seen.
    net(194, lambda x, y: (x * (1 - (x * x + y * y) / 3), y * (1 - (x * x + y * y) / 3)))

with Fig("room", 190) as f:
    cx, cy, r, q = 122, 95, 88, .45
    tx, ty = cx + (1 - q) * r * math.cos(.5), cy - (1 - q) * r * math.sin(.5)
    f.raw(f'<circle class="l" cx="{cx}" cy="{cy}" r="{r}"/>')
    disc(f, tx, ty, q * r)
    f.dot(cx, cy); f.dot(tx, ty, "b")
    f.arrow(cx, cy, tx, ty, bend=-10)
    f.text(cx - 12, cy + 16, "_a_"); f.text(tx + 6, ty + 20, "_T_(_a_)", "middle", 13); f.text(cx - 58, cy - 42, "_B_")

# Solving f(p) = y with the slope at a kept.
with Fig("slope", 176) as f:
    g = lambda p: p + .42 * p * p
    X, Y = (lambda p: 30 + 190 * p), (lambda v: 150 - 88 * v)
    f.line(20, Y(0), 246, Y(0), "h"); f.line(20, Y(1.05), 246, Y(1.05), "h")
    curve(f, g, X, Y, -.05, 1.1)
    p = 0.0
    f.dot(X(0), Y(0)); f.text(X(0), 170, "_a_")
    for i in range(4):
        n = p + 1.05 - g(p)
        if i:
            f.line(X(p), Y(1.05), X(p), Y(g(p)), "h"); f.dot(X(p), Y(g(p)), "b", 3.4)
        f.line(X(p), Y(g(p)), X(n), Y(1.05), "l" if i == 0 else "h")
        p = n
    f.text(24, Y(1.05) - 7, "_y_")
    root = (-1 + math.sqrt(1 + 4 * .42 * 1.05)) / .84
    f.dot(X(root), Y(1.05), "c", 4)

with Fig("mountain", 250) as f:
    tent = lambda x: abs(x - math.floor(x + .5))
    part = lambda n: lambda x: sum(tent(2 ** k * x) / 2 ** k for k in range(n))
    for i, n in enumerate((1, 2, 3, 12)):
        base = 62 + 60 * i
        X, Y = (lambda x: 14 + 228 * x), (lambda v, b=base: b - 74 * v)
        f.line(X(0), base, X(1), base, "h")
        curve(f, part(n), X, Y, 0, 1, n=256)


# ---------------------------------------------------------------- When does a distance come from a length?
reading("dev.ana.near.unit-ball.no-dents")


def reach(steps, n):
    """All places within n steps from (0, 0)."""
    seen = {(0, 0)}
    for _ in range(n):
        seen |= {(x + a, y + b) for x, y in seen for a, b in steps}
    return seen


STREETS = [(1, 0), (-1, 0), (0, 1), (0, -1)]
with Fig("cities", 92) as f:
    for i, more in enumerate(([], [(1, 1), (-1, -1)], [(1, 1), (-1, -1), (1, -1), (-1, 1)])):
        cx, cy = 43 + 85 * i, 46
        f.raw('<path class="a" stroke="none" d="' + "".join(
            f"M{cx + 3.7 * x - 1:.1f} {cy - 3.7 * y - 1:.1f}h2v2h-2z" for x, y in sorted(reach(STREETS + more, 10))) + '"/>')

STAR = [(3, 0), (-3, 0), (0, 3), (0, -3), (1, 1), (1, -1), (-1, 1), (-1, -1)]
with Fig("fills", 92) as f:
    for i, n in enumerate((1, 2, 6)):
        cx, cy = 43 + 85 * i, 46
        u, r = 34 / (3 * n), (3.4, 2.2, 1.0)[i]
        for x, y in sorted(reach(STAR, n)):
            f.dot(cx + u * x, cy - u * y, "a", r)

with Fig("star", 190) as f:
    P, v, w = (56, 142), (168, 22), (30, -116)
    at = lambda a, b: (P[0] + a * v[0] + b * w[0], P[1] + a * v[1] + b * w[1])
    f.line(*P, *at(1, 0), "h"); f.line(*P, *at(0, 1), "h"); f.line(*at(1, 0), *at(0, 1), "h")
    for s in (.25, .75):
        f.line(*at(1 - s, 0), *at(1 - s, s), "h"); f.dot(*at(1 - s, s), "c", 3.6)
    f.arrow(*P, *at(.5, 0), cut=(6, 2)); f.arrow(*at(.5, 0), *at(.5, .5), cut=(2, 6))
    f.dot(*P); f.dot(*at(1, 0), "b"); f.dot(*at(0, 1), "b"); f.dot(*at(.5, .5))
    f.text(P[0] - 14, P[1] + 8, "_P_"); f.text(at(1, 0)[0] - 6, at(1, 0)[1] + 20, "_P_ + _v_"); f.text(at(0, 1)[0] - 6, at(0, 1)[1] - 10, "_P_ + _w_")

with Fig("balls", 210) as f:
    cx, cy, R = 128, 105, 88
    pol = lambda N, k: f.path("M" + "L".join(
        f"{cx + R * math.cos(t) / N(math.cos(t), math.sin(t)):.1f} {cy - R * math.sin(t) / N(math.cos(t), math.sin(t)):.1f}"
        for t in (2 * math.pi * i / 240 for i in range(240))) + "Z", k)
    pol(lambda x, y: (math.sqrt(abs(x)) + math.sqrt(abs(y))) ** 2, "wash")
    pol(lambda x, y: abs(x) + abs(y), "l"); pol(lambda x, y: math.hypot(x, y), "l"); pol(lambda x, y: max(abs(x), abs(y)), "l")
    f.line(cx - R - 14, cy, cx + R + 14, cy, "h"); f.line(cx, cy - R - 12, cx, cy + R + 12, "h")
    f.dot(cx + R, cy, "a", 3.6); f.dot(cx, cy - R, "a", 3.6)

with Fig("inside", 180) as f:
    cx, cy, r = 128, 90, 41
    for s, k in ((2, "h"), (1, "l")):
        f.path(f"M{cx + s * r} {cy}L{cx} {cy - s * r}L{cx - s * r} {cy}L{cx} {cy + s * r}Z", k)
    f.raw(f'<circle class="l" cx="{cx}" cy="{cy}" r="{r}"/>')
    f.box(cx - r, cy - r, 2 * r, 2 * r, "l", r=0)

with Fig("thin", 150) as f:
    X, Y = (lambda x: 28 + 200 * x), (lambda v: 132 - 112 * v)
    f.line(X(0), Y(0), X(1), Y(0), "h"); f.line(X(1), Y(0), X(1), Y(1), "h"); f.line(X(0), Y(1), X(1), Y(1), "h")
    for n in (1, 3, 9, 27):
        curve(f, lambda x, n=n: x ** n, X, Y, 0, 1, "l", 120)
    f.dot(X(1), Y(1)); f.text(X(0) - 12, Y(1) + 5, "1"); f.text(X(0) - 12, Y(0) + 5, "0")


# ---------------------------------------------------------------- What is missing between the fractions?
reading("dev.ana.line.supremum.the-missing-border")

# 3 by 2 and its half 2 by 3/2, both drawn with the short side 80.
with Fig("half", 158) as f:
    u = 80
    f.box(24, 18, u, u * 3 / 2, "wash", r=0); f.box(24, 18, u, u * 3 / 2, "l", r=0); f.line(24, 18 + u * 3 / 4, 24 + u, 18 + u * 3 / 4, "h")
    f.box(150, 18, u, u * 4 / 3, "wash", r=0); f.box(150, 18, u, u * 4 / 3, "l", r=0)
    y = 18 + u * math.sqrt(2)
    f.line(8, y, 246, y, "h")
    f.text(64, 154, "3 : 2"); f.text(190, 154, "4 : 3")

with Fig("cut", 176) as f:
    q = 150; p = q * math.sqrt(2); x, y = 22, 12
    f.box(x + q, y + p - q, p - q, 2 * q - p, "wash", r=0)
    f.box(x, y, p, q, "l", r=0)
    f.line(x + q, y, x + q, y + q); f.line(x + q, y + p - q, x + p, y + p - q)
    f.box(x + q, y + p - q, p - q, 2 * q - p, "l", r=0)
    f.text(x + q / 2, y + q / 2 + 5, "_Q_ by _Q_"); f.text(x + (p + q) / 2, y + (p - q) / 2 + 5, "_P_ − _Q_", size=12)

# Each sheet with its two new squares; the old sheet is washed.
with Fig("grow", 136) as f:
    u, y0 = 16.5, 116
    x = 12
    for (p, q), up in (((1, 1), False), ((3, 2), True), ((7, 5), False)):
        w, h = (q, p) if up else (p, q)
        f.box(x, y0 - u * h, u * w, u * h, "l", r=0)
        if p > 1:
            a, b = 2 * q - p, p - q                      # the sheet before: a by b
            aw, ah = (a, b) if up else (b, a)
            # the old sheet lies at the bottom left; the first square stands on its short side
            f.box(x, y0 - u * ah, u * aw, u * ah, "wash", r=0)
            if up:
                f.line(x, y0 - u * ah, x + u * w, y0 - u * ah); f.line(x + u * aw, y0 - u * ah, x + u * aw, y0)
            else:
                f.line(x + u * aw, y0, x + u * aw, y0 - u * h); f.line(x, y0 - u * ah, x + u * aw, y0 - u * ah)
        else:
            f.box(x, y0 - u, u, u, "wash", r=0)
        f.text(x + u * w / 2, y0 + 16, f"{p} by {q}", size=12)
        x += u * w + 27

with Fig("crowds", 178) as f:
    low, r = [], 1.0
    for _ in range(4):
        low.append(r); r = (2 * r + 2) / (r + 2)
    X, y = (lambda r: 16 + 224 * (r - 1)), 72
    f.line(X(1), y, X(2), y, "h"); f.line(X(math.sqrt(2)), y - 9, X(math.sqrt(2)), y + 9, "h")
    for i, r in enumerate(low[:2]):
        f.arrow(X(r), y, X(2 / r), y, bend=-(X(2 / r) - X(r)) * .55, k="h", cut=(5, 6), head=3)
        f.dot(X(r), y, "a", 4.2); f.dot(X(2 / r), y, "b", 4.2)
    for r, t in ((1, "1"), (4 / 3, "4/3"), (3 / 2, "3/2"), (2, "2")):
        f.text(X(r) - (4 if t == "4/3" else -4 if t == "3/2" else 0), y + 24, t, size=13)
    # the piece from 4/3 to 3/2, enlarged
    Z, z = (lambda r: 16 + 224 * (r - 4 / 3) * 6), 136
    f.line(X(4 / 3), y + 30, Z(4 / 3), z - 8, "h"); f.line(X(3 / 2), y + 30, Z(3 / 2), z - 8, "h")
    f.line(Z(4 / 3), z, Z(3 / 2), z, "h"); f.line(Z(math.sqrt(2)), z - 12, Z(math.sqrt(2)), z + 12, "h")
    for r in low[1:]:
        f.dot(Z(r), z, "a", 3.6); f.dot(Z(2 / r), z, "b", 3.6)
    for r, t in ((4 / 3, "4/3"), (7 / 5, "7/5"), (10 / 7, "10/7"), (3 / 2, "3/2")):
        f.text(Z(r) + (6 if t == "10/7" else -6 if t == "7/5" else 0), z + 26, t, size=13)

with Fig("ruler", 74) as f:
    f.line(8, 40, 248, 40)
    for i in range(11):
        f.line(16 + 22.4 * i, 40, 16 + 22.4 * i, 30, "h")
    a, b = 16 + 22.4 * 4 + 14, 16 + 22.4 * 5 + 19
    f.dot(a, 40, "a", 4); f.dot(b, 40, "a", 4); f.dot(16 + 22.4 * 5, 30, "c", 4)
    f.text(a, 62, "_x_"); f.text(b, 62, "_y_")

with Fig("nest", 128) as f:
    X = lambda r: 16 + 224 * (r - 1)
    f.line(X(math.sqrt(2)), 8, X(math.sqrt(2)), 120, "h")
    r = 1.0
    for i in range(4):
        y = 24 + 26 * i
        f.line(X(r), y, X(2 / r), y); f.dot(X(r), y, "a", 3.6); f.dot(X(2 / r), y, "b", 3.6)
        r = (2 * r + 2) / (r + 2)


# ---------------------------------------------------------------- In how many ways can one say that the line has no gaps?
reading("dev.ana.line.equivalent-forms.six-promises")

with Fig("rays", 172) as f:
    X = lambda r: 128 + 300 * (r - math.sqrt(2))
    lo = [1.0]
    for _ in range(3):
        lo.append((2 * lo[-1] + 2) / (lo[-1] + 2))
    f.line(X(math.sqrt(2)), 8, X(math.sqrt(2)), 140, "h")
    for i, r in enumerate(lo[1:]):
        y = 20 + 22 * i
        f.line(4, y, X(r) - 4, y); f.raw(f'<circle class="c" cx="{n1(X(r))}" cy="{y}" r="3.6"/>')
        f.line(X(2 / r) + 4, y + 66, 252, y + 66); f.raw(f'<circle class="c" cx="{n1(X(2 / r))}" cy="{y + 66}" r="3.6"/>')
    f.text(66, 166, "below 4/3, 7/5, …", size=12); f.text(196, 166, "above 3/2, 10/7, …", size=12)

with Fig("halving", 138) as f:
    pts = [.03, .1, .2, .31, .39, .44, .52, .545, .566, .578, .585, .59, .594, .597, .6, .603, .607, .613, .623, .64, .68, .77, .93]
    a, b = 0.0, 1.0
    for i in range(5):
        y = 16 + 25 * i
        X = lambda t: 12 + 232 * t
        f.box(X(a), y - 8, X(b) - X(a), 16, "wash", r=3)
        for t in pts:
            if a <= t <= b:
                f.dot(X(t), y, "a", 1.9)
        m = (a + b) / 2
        a, b = (a, m) if .6 < m else (m, b)

with Fig("creep", 92) as f:
    f.line(14, 58, 244, 58)
    for a, b, k in ((6, 62, "l"), (48, 104, "l"), (92, 148, "l"), (132, 206, "l")):
        f.path(f"M{a} 58C{a} {58 - 30} {b} {58 - 30} {b} 58", k)
    f.dot(14, 58, "a", 4); f.dot(140, 58, "a", 4); f.dot(168, 58, "b", 4.6); f.dot(190, 58, "c", 4)
    f.text(14, 82, "_a_"); f.text(168, 82, "_s_"); f.text(244, 82, "_b_")

with Fig("umbrellas", 74) as f:
    X = lambda t: 18 + 220 * t
    f.line(8, 56, 248, 56)
    w = 34.0
    for p, q in ((0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (1, 5), (2, 5), (3, 5), (4, 5)):
        x, h = X(p / q), 9 + w * .55
        f.path(f"M{n1(x - w / 2)} {n1(56 - h)}Q{n1(x)} {n1(56 - h - w * .75)} {n1(x + w / 2)} {n1(56 - h)}Z", "wash")
        f.path(f"M{n1(x - w / 2)} {n1(56 - h)}Q{n1(x)} {n1(56 - h - w * .75)} {n1(x + w / 2)} {n1(56 - h)}Z", "l")
        f.line(x, 56, x, 56 - h, "h")
        w *= .74

with Fig("last", 92) as f:
    f.line(14, 56, 244, 56)
    for a, b in ((4, 74), (58, 128), (112, 176)):
        f.path(f"M{a} 56C{a} 26 {b} 26 {b} 56", "h")
    f.path("M158 56C158 18 252 18 252 56", "l")
    f.dot(20, 56, "a", 4); f.dot(238, 56, "a", 4); f.dot(158, 56, "c", 4)
    f.text(20, 80, "_a_"); f.text(158, 80, "_u_"); f.text(236, 80, "_b_"); f.text(252, 80, "_v_")


# ---------------------------------------------------------------- What if points come closer and closer, and there is nothing where they should meet?
reading("dev.ana.near.nested.nowhere-to-meet")

with Fig("ramps", 150) as f:
    X, Y = lambda t: 16 + 228 * t, lambda v: 120 - 96 * v
    ramp = lambda n: [(0, 0), (.5, 0), (.5 + 1 / (n + 1), 1), (1, 1)]
    way = lambda P: "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in P)
    f.path("M" + way([(.5, 0), (1, 1), (5 / 6, 1)]) + "Z", "wash")
    f.line(X(0), Y(0), X(1), Y(0), "h")
    for n in (1, 2, 4, 11):
        f.path("M" + way(ramp(n)), "l")
    f.text(X(.5), 142, "8:00", size=12); f.text(X(0) + 8, 142, "7:30", size=12); f.text(X(1) - 8, 142, "8:30", size=12)

with Fig("tails", 150) as f:
    P = [(128 + 104 * .66 ** k * math.cos(2.1 * k + 2.6), 76 + 74 * .66 ** k * math.sin(2.1 * k + 2.6)) for k in range(9)]
    for n in (1, 3, 5):
        q, m = P[n:], 14 - 1.6 * n
        x0, x1, y0, y1 = min(x for x, _ in q), max(x for x, _ in q), min(y for _, y in q), max(y for _, y in q)
        f.box(x0 - m, y0 - m, x1 - x0 + 2 * m, y1 - y0 + 2 * m, "wash", r=8)
        f.box(x0 - m, y0 - m, x1 - x0 + 2 * m, y1 - y0 + 2 * m, "l", r=8)
    for x, y in P:
        f.dot(x, y, "a", 3)
    f.dot(128, 76, "b", 3)

with Fig("hesitate", 128) as f:
    X = lambda t: 16 + 224 * t
    s, y = 0.0, 14
    f.line(X(math.log(2)), 4, X(math.log(2)), 124, "h")
    f.dot(X(0), y, "a", 3)
    for n in range(1, 11):
        t = s + (1 if n % 2 else -1) / n
        f.line(X(s), y, X(t), y); f.line(X(t), y, X(t), y + 11, "h"); f.dot(X(t), y, "a", 2.4)
        s, y = t, y + 11

with Fig("wall", 150) as f:
    O, b1, b2 = (40, 122), (62, 0), (24, -32)
    for k in range(4):
        x, y = O[0] + k * b2[0], O[1] + k * b2[1]
        f.line(6, y, 250, y, "l" if k == 0 else "h")
    f.line(*O, O[0] + b1[0], O[1]); f.line(*O, O[0] + 3 * b2[0], O[1] + 3 * b2[1])
    for k in (1, 2, 3):
        f.dot(O[0] + k * b2[0], O[1] + k * b2[1], "a", 3.4)
    f.dot(O[0] + b1[0], O[1], "a", 3.4); f.dot(*O, "c", 3.4)
    f.line(208, O[1], 208, O[1] - 32); f.line(204, O[1] - 32, 212, O[1] - 32)
    f.text(222, O[1] - 12, "_δ_"); f.text(O[0] + b1[0], O[1] + 20, "_b_₁"); f.text(O[0] + b2[0] - 14, O[1] - 38, "_b_₂")

with Fig("squeeze", 74) as f:
    X = lambda u: 128 + 112 * u
    f.line(X(-1), 34, X(1), 34)
    for x in range(-14, 15):
        f.line(X(x / (1 + abs(x))), 27, X(x / (1 + abs(x))), 41, "l" if abs(x) < 6 else "h")
    for x in (-2, -1, 0, 1, 2):
        f.text(X(x / (1 + abs(x))), 60, str(x).replace("-", "−"), size=12)
    for u in (-1, 1):
        f.raw(f'<circle class="c" cx="{n1(X(u))}" cy="34" r="3.6"/>')


# ---------------------------------------------------------------- Can what is missing be added?
reading("dev.ana.near.completion.the-horizon")

with Fig("road", 176) as f:
    H, U = 52, 104
    N = (232, H)
    f.line(6, H, 250, H, "h")
    f.line(20, H + U, *N)
    for n in range(1, 25):
        x, y = N[0] - 212 / n, H + U / n
        f.line(x, y, x, y - 1.35 * U / n)
        if n < 9:
            f.dot(x, y - 1.35 * U / n, "a", max(1, 4.2 / n ** .7))
    f.raw(f'<circle class="c" cx="{N[0]}" cy="{H}" r="3.6"/>')
    for n in (1, 2, 3):
        f.text(N[0] - 212 / n + 10, H + U / n + 12, str(n), size=12)

with Fig("same", 120) as f:
    f.raw('<circle class="c" cx="128" cy="60" r="4"/>')
    for k in range(9):
        r = .7 ** k
        f.dot(128 - 112 * r, 60 - 40 * r, "a", 3); f.dot(128 + 108 * r, 60 + 44 * r, "b", 3)

with Fig("beside", 120) as f:
    P = [(128 + 108 * .68 ** k * math.cos(1.9 * k + 2.9), 60 + 50 * .68 ** k * math.sin(1.9 * k + 2.9)) for k in range(7)]
    for k, (x, y) in enumerate(P):
        r = 17 / (k + 1)
        f.dot(x, y, "b", 4.4 if k < 4 else 3)
        a, b = x + r * math.cos(k), y + r * math.sin(k)
        f.line(x, y, a, b, "h"); f.dot(a, b, "a", 2)
        if k < 4:
            f.text(x + (11 if k != 3 else 9), y + (13 if y > 60 else -7), str(k + 1), size=11)
    f.raw('<circle class="c" cx="128" cy="60" r="3.6"/>')

with Fig("tents", 130) as f:
    X, Y = lambda t: 128 + 22 * t, lambda v: 106 - 22 * v
    f.line(6, Y(0), 250, Y(0), "h")
    for c, k in ((-1.2, "l"), (.8, "l")):
        f.path(f"M{n1(X(c - 4.3))} {n1(Y(4.3))}L{n1(X(c))} {n1(Y(0))}L{n1(X(c + 4.3))} {n1(Y(4.3))}", k)
    f.line(X(.8), Y(0), X(.8), Y(2), "h"); f.dot(X(.8), Y(2), "b", 3); f.dot(X(-1.2), Y(0), "a", 3.4); f.dot(X(.8), Y(0), "a", 3.4)
    f.text(X(-1.2), 126, "_x_"); f.text(X(.8), 126, "_x_′")

with Fig("ends", 190) as f:
    X = lambda u: 128 + 112 * u
    f.line(X(-1), 18, X(1), 18)
    for x in range(-12, 13):
        f.line(X(x / (1 + abs(x))), 13, X(x / (1 + abs(x))), 23)
    for u in (-1, 1):
        f.raw(f'<circle class="c" cx="{n1(X(u))}" cy="18" r="3.6"/>')
    S = 92.0
    C = lambda u, v: (128 + S * u, 164 - S * v)
    f.line(4, 164, 252, 164)
    f.raw(f'<circle class="l" cx="128" cy="{n1(164 - S / 2)}" r="{n1(S / 2)}"/>')
    for x in (-1, 0, 1, 2, 3, 5, 8, -2, -3, -5, -8):
        f.dot(*C(x / (1 + x * x), x * x / (1 + x * x)), "a", 2.2)
    f.line(*C(0, 1), *C(1.2, 0), "h"); f.dot(*C(1.2, 0), "b", 3); f.dot(*C(1.2 / 2.44, 1.44 / 2.44), "b", 3)
    f.raw(f'<circle class="c" cx="128" cy="{n1(164 - S)}" r="3.6"/>')
    f.text(128, 60, "_N_"); f.text(C(1.2, 0)[0], 182, "_x_")


# ---------------------------------------------------------------- Does it matter which limit is taken first?
reading("dev.ana.exchange.limits.syrup-and-water")

# The table m/(m + n), row m at the height 1/m above the lower edge, column n at 1/n from the right edge.
with Fig("square", 236) as f:
    x0, y0, s = 22, 6, 210
    X, Y = lambda n: x0 + s * (1 - .9 / n), lambda m: y0 + s * (1 - .9 / m)
    cell = lambda k, P: (P(k) - s * .9 / (k * (k + 1)) * .5, s * .9 / (k * (k + 1)) * .92)
    N = 14
    for m in range(1, N):
        for n in range(1, N):
            u, v = (P(k) + s * .9 / k * 0 for k, P in ((n, X), (m, Y)))
            w, h = (s * .9 / (k * (k + 1)) for k in (n, m))
            f.raw(f'<rect class="a" style="stroke:none;fill-opacity:{m / (m + n):.2f}" x="{n1(u)}" y="{n1(v)}" width="{n1(w * .94)}" height="{n1(h * .94)}"/>')
    f.line(x0 + s, y0 + s * .1, x0 + s, y0 + s - 5, "h")
    f.line(x0 + s * .1, y0 + s, x0 + s - 5, y0 + s)
    f.raw(f'<circle class="c" cx="{x0 + s}" cy="{y0 + s}" r="4"/>')
    f.text(x0 + s + 12, y0 + s * .45, "0"); f.text(x0 + s * .45, y0 + s + 17, "1"); f.text(x0 + s + 13, y0 + s + 15, "?")

with Fig("powers", 200) as f:
    X, Y = lambda x: 26 + 200 * x, lambda y: 176 - 160 * y
    f.line(X(0), Y(0), X(1.06), Y(0), "h"); f.line(X(0), Y(0), X(0), Y(1.06), "h")
    for k in range(7):
        curve(f, lambda x: x ** 2 ** k, X, Y, 0, 1, "h" if k < 6 else "l", 200)
    f.dot(X(1), Y(1), "b", 4); f.raw(f'<circle class="c" cx="{X(1)}" cy="{Y(0)}" r="3.6"/>')
    f.text(X(1), Y(0) + 18, "1"); f.text(X(0), Y(0) + 18, "0"); f.text(X(0) - 12, Y(1) + 5, "1")

# The square of the three steps.
with Fig("round", 178) as f:
    A, B, C, D_ = (52, 34), (204, 34), (52, 130), (204, 130)
    f.path(f"M{A[0] + 10} {A[1]}L{B[0] - 10} {B[1]}", "h")
    for p, q in ((A, C), (C, D_), (D_, B)):
        f.line(*p, *q)
    for p, k in ((A, "b"), (C, "a"), (D_, "a"), (B, "b")):
        f.dot(*p, k, 4)
    f.text(A[0], 20, "_f_(_x_)"); f.text(B[0], 20, "_L_"); f.text(C[0], 156, "_f_ₙ(_x_)"); f.text(D_[0], 156, "_L_ₙ"); f.text(128, 28, "?")

with Fig("strip", 112) as f:
    X, Y = lambda x: 14 + 228 * x, lambda y: 62 - 34 * y
    g = lambda x: math.sin(4.6 * x + .3)
    P = [i / 60 for i in range(61)]
    f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(g(x) + .42))}" for x in P) + "L" + "L".join(f"{n1(X(x))} {n1(Y(g(x) - .42))}" for x in reversed(P)) + "Z", "wash")
    curve(f, g, X, Y, 0, 1, "h", 60)
    curve(f, lambda x: g(x) + .3 * math.sin(19 * x + 1), X, Y, 0, 1, "l", 120)

with Fig("tents-pass", 92) as f:
    X, Y2 = lambda x: 14 + 228 * x, lambda y: 82 - 70 * y
    f.box(X(0), Y2(.42), 228, Y2(-.0) - Y2(.42), "wash", r=0)
    f.line(X(0), Y2(0), X(1), Y2(0), "h")
    for n in (2, 4, 8, 16):
        f.path(f"M{n1(X(0))} {n1(Y2(0))}L{n1(X(1 / n))} {n1(Y2(1))}L{n1(X(2 / n))} {n1(Y2(0))}", "l" if n == 16 else "h")

with Fig("waves", 150) as f:
    for i, n in enumerate((1, 2, 4)):
        X, Y = lambda x: 10 + 236 * x / 6.2832, lambda y: 32 + 48 * i - 22 * y
        f.line(X(0), Y(0), X(6.2832), Y(0), "h")
        curve(f, lambda x: math.sin(n * n * x) / n, X, Y, 0, 6.2832, "l", 320)


# ---------------------------------------------------------------- When is a linear map continuous?
reading("dev.ana.operators.bounded.hairs-breadth")

hill = lambda x: .55 + .4 * math.sin(3.6 * x - .4)
ending = lambda s, n: lambda x: hill(x) + s * x ** n / n
hill_slope = .4 * 3.6 * math.cos(3.2)

# The curve, made flat at the end, and the same with the slope 4.5 there.
with Fig("hair", 160) as f:
    X, Y = lambda x: 14 + 228 * x, lambda y: 150 - 130 * y
    f.line(X(0), Y(0), X(1), Y(0), "h")
    curve(f, ending(-hill_slope, 26), X, Y, 0, 1, "h", 200)
    curve(f, ending(4.5 - hill_slope, 26), X, Y, 0, 1, "l", 200)

with Fig("flat", 160) as f:
    X, Y = lambda x: 14 + 228 * x, lambda y: 150 - 130 * y
    g = lambda x: .25 + .55 * x ** 2
    f.line(X(0), Y(0), X(1), Y(0), "h")
    curve(f, g, X, Y, 0, 1, "h", 200)
    curve(f, lambda x: g(x) - 1.1 * x ** 14 / 14, X, Y, 0, 1, "l", 200)
    f.line(X(.93), Y(g(1) - 1.1 / 14), X(1.04), Y(g(1) - 1.1 / 14), "h")

# x = (2.4, 1.2) and a quarter of it; their images under the matrix (0.4 1.1; 0.9 -0.5), drawn at the same scale.
with Fig("shrink", 150) as f:
    u = 30
    for ox, (a, b), name in ((40, (2.4, 1.2), "_x_"), (150, (.4 * 2.4 + 1.1 * 1.2, .9 * 2.4 - .5 * 1.2), "_Tx_")):
        oy = 120
        f.line(ox - 16, oy, ox + 92, oy, "h"); f.line(ox, oy + 16, ox, oy - 78, "h")
        f.line(ox, oy, ox + u * a, oy - u * b); f.dot(ox + u * a, oy - u * b, "a", 3.6)
        f.dot(ox + u * a / 4, oy - u * b / 4, "b", 3.6)
        f.text(ox + u * a + 4, oy - u * b - 9, name)
    f.raw(f'<circle class="h" cx="40" cy="120" r="{n1(30 * math.hypot(2.4, 1.2) / 4)}"/>')

with Fig("image", 236) as f:
    u = 15
    P = lambda x, y: f"{n1(128 + u * x)} {n1(118 - u * y)}"
    A = lambda s, t: (s + 2 * t, 3 * s - 4 * t)
    C = [(1, 1), (1, -1), (-1, -1), (-1, 1)]
    f.path("M" + "L".join(P(7 * a, 7 * b) for a, b in C) + "Z", "h")
    f.path("M" + "L".join(P(*A(a, b)) for a, b in C) + "Z", "wash")
    f.path("M" + "L".join(P(*A(a, b)) for a, b in C) + "Z", "l")
    f.path("M" + "L".join(P(a, b) for a, b in C) + "Z", "l")
    x, y = A(1, -1)
    f.dot(128 + u, 118 + u, "b", 3.6); f.dot(128 + u * x, 118 - u * y, "b", 3.6)

with Fig("spikes", 150) as f:
    X, Y = lambda x: 14 + 228 * x, lambda y: 140 - 126 * y
    f.line(X(0), Y(0), X(1), Y(0), "h"); f.line(X(1), Y(0), X(1), Y(1), "h")
    for n in (2, 6, 18, 54):
        curve(f, lambda x: x ** n, X, Y, 0, 1, "l" if n == 54 else "h", 200)
    f.dot(X(1), Y(1), "b", 3.6)


# ---------------------------------------------------------------- What is the length of a vector if a subspace counts as zero?
reading("dev.ana.operators.quotient.free-rides")

# The house at (1, 3), the line through (0, 0) and (2, 1), and the balls that touch the line: radius sqrt 5, and 5/2 for |a| + |b|.
with Fig("walk", 336) as f:
    u = 24
    for oy, r in ((142, 5 ** .5), (312, 2.5)):
        X, Y = (lambda a: 84 + u * a), (lambda b, oy=oy: oy - u * b)
        for c in (0, 1.25, 2.5):
            f.line(X(-3), Y(-1.5 + c), X(6.5), Y(3.25 + c), "h" if c else "l")
        if r < 2.4:
            f.raw(f'<circle class="h" cx="{X(1)}" cy="{Y(3)}" r="{n1(u * r)}"/>'); foot = (2, 1)
        else:
            f.path(f"M{n1(X(1 - r))} {Y(3)}L{X(1)} {n1(Y(3 + r))}L{n1(X(1 + r))} {Y(3)}L{X(1)} {n1(Y(3 - r))}Z", "h"); foot = (1, .5)
        f.line(X(1), Y(3), X(foot[0]), Y(foot[1]))
        f.dot(X(0), Y(0), "a", 3.8); f.dot(X(1), Y(3), "b", 4.2); f.dot(X(foot[0]), Y(foot[1]), "c", 3.8)

# A list whose size comes back to 1 again and again.
with Fig("fade", 130) as f:
    X, Y = lambda n: 12 + 232 * (n / 47) , lambda v: 66 - 22 * v
    f.box(X(0) - 6, Y(1), 244, Y(-1) - Y(1), "wash", r=0)
    f.line(X(0) - 6, Y(0), X(47) + 6, Y(0), "h")
    for n in range(48):
        size = [1, .3, .8, .1][n % 4] * (1 + 1.9 * math.exp(-n / 9)) * (1 if n % 3 else -1)
        f.dot(X(n), Y(max(-2.6, min(2.6, size))), "a", 2)


# ---------------------------------------------------------------- How can one see whether an infinite sum has a value?
reading("dev.ana.series.blocks.over-the-edge")

# Four books of length 1. The right end of the k-th from the top is 1/(2k) farther out than that of the next.
with Fig("pile", 150) as f:
    unit, edge, top, thick = 104, 132, 24, 17
    end = [sum(1 / (2 * j) for j in range(k, 5)) for k in range(1, 5)]
    for k, e in enumerate(end):
        f.box(edge + unit * (e - 1), top + thick * k, unit, thick, "wash" if k == 0 else "l", r=2, digits=3)
        if k == 0:
            f.box(edge + unit * (e - 1), top, unit, thick, "l", r=2, digits=3)
    y = top + 4 * thick
    f.path(f"M4 {y}H{edge}V{y + 46}", "l")
    f.line(edge, top - 14, edge, y, "h")

# The terms 1/n as columns, and in each block of doubled length a rectangle of area 1/2.
with Fig("blocks", 150) as f:
    wide, high, x0, y0 = 15, 118, 8, 138
    for k in range(4):
        f.box(x0 + wide * 2 ** k, y0 - high / 2 ** (k + 1), wide * 2 ** k, high / 2 ** (k + 1), "wash", r=0, digits=3)
    for n in range(1, 17):
        f.box(x0 + wide * (n - 1), y0 - high / n, wide, high / n, "l", r=0, digits=3)


# ---------------------------------------------------------------- May the terms of an infinite sum be moved?
reading("dev.ana.series.rearrangement.the-head-start")

# The partial sums of 1 - 1/2 + 1/3 - ... from top to bottom, with the value ln 2 as a pale line.
with Fig("zigzag", 176) as f:
    X, Y = lambda s: 18 + 220 * s, lambda k: 14 + 17 * k
    f.line(X(math.log(2)), 4, X(math.log(2)), 172, "h")
    s, old = 0, (X(0), Y(0))
    for k in range(1, 10):
        s += (-1) ** (k + 1) / k
        new = (X(s), Y(k)); f.line(*old, *new); f.dot(*new, "a" if k % 2 else "b", 3); old = new
    f.dot(X(0), Y(0), "c", 3.4); f.text(X(0), 34, "0", size=12); f.text(X(1), 18, "1", size=12)

# Steering to 2: the partial sums, step by step.
with Fig("steer", 150) as f:
    plus, minus, s, sums = 1, 2, 0, [0]
    for _ in range(40):
        if s <= 2:
            s += 1 / plus; plus += 2
        else:
            s -= 1 / minus; minus += 2
        sums.append(s)
    X, Y = lambda k: 10 + 236 * k / 40, lambda s: 142 - 57 * s
    f.line(X(0), Y(2), X(40), Y(2), "h")
    f.path("M" + "L".join(f"{n1(X(k))} {n1(Y(v))}" for k, v in enumerate(sums)), "l")
    for k, v in enumerate(sums):
        f.dot(X(k), Y(v), "a" if v <= 2 else "b", 2)

# The table of products: a square, and in it the triangle of the diagonals.
with Fig("table", 172) as f:
    n, u, x0, y0 = 6, 24, 56, 14
    for i in range(n):
        for k in range(n):
            f.box(x0 + u * i, y0 + u * k, u, u, "wash" if i + k < n else "h", r=0)
    for m in range(n):
        f.line(x0 + u * (m + .5), y0 + u * .5, x0 + u * .5, y0 + u * (m + .5), "h")
        for i in range(m + 1):
            f.dot(x0 + u * (i + .5), y0 + u * (m - i + .5), "a", 2)
    f.box(x0, y0, u * n, u * n, "l", r=0)


# ---------------------------------------------------------------- What is e?
reading("dev.ana.series.e.the-generous-bank")

# The heaps 1, 1, 1/2, 1/6, ... on top of each other, with their sizes.
with Fig("heap", 236) as f:
    u, y0, y = 80, 230, 230
    for k in range(6):
        h = u / math.factorial(k)
        f.box(70, y - h, 74, h, "wash" if k % 2 else "l", r=0)
        if k % 2:
            f.box(70, y - h, 74, h, "l", r=0)
        if k < 4:
            f.text(156, y - h / 2 + 4, ["1", "1", "1/2", "1/6"][k], "start", 12)
        y -= h
    f.line(56, y0, 158, y0)


# ---------------------------------------------------------------- May one add infinitely many numbers in any order?
reading("dev.ana.exchange.double-sum.coins-and-debts")

# Coins on the diagonal, debts directly to the right of them.
with Fig("table", 200) as f:
    c = 31
    for i in range(6):
        f.line(8, 8 + i * c, 8 + 6 * c, 8 + i * c, "h")
        f.line(8 + i * c, 8, 8 + i * c, 8 + 6 * c, "h")
    for i in range(6):
        disc(f, 8 + (i + 0.5) * c, 8 + (i + 0.5) * c, 10, "wash")
        disc(f, 8 + (i + 0.5) * c, 8 + (i + 0.5) * c, 10, "l")
        if i < 5:
            f.line(8 + (i + 1.25) * c, 8 + (i + 0.5) * c, 8 + (i + 1.75) * c, 8 + (i + 0.5) * c, "x")

# The staircase: the number 1/2^n stands n times in row n.
with Fig("stairs", 176) as f:
    c = 34
    for n in range(1, 6):
        for k in range(n):
            f.box(12 + k * c, 6 + (n - 1) * 30, c, 30, "wash" if k == 0 else "l", r=0)
            f.box(12 + k * c, 6 + (n - 1) * 30, c, 30, "l", r=0)
            f.text(12 + (k + 0.5) * c, 6 + (n - 1) * 30 + 19, f"1/{2 ** n}", "middle", 11)

# The curve of corners: first sums, and the sum of ten.
with Fig("takagi", 176) as f:
    def takagi(m):
        def s(x):
            return abs(x - round(x))
        return lambda x: sum(s(2**k * x) / 2**k for k in range(m))
    X, Y = (lambda x: 8 + 204 * x), (lambda y: 160 - 210 * y)
    f.line(8, 160, 212, 160)
    for m in (1, 2, 3):
        curve(f, takagi(m), X, Y, 0, 1, "h", n=64)
    curve(f, takagi(10), X, Y, 0, 1, "l", n=1024)


# ---------------------------------------------------------------- What does a power series do at its border?
reading("dev.ana.series.abel.fading-weights")

# The borders of the sums of z^n, z^n/n, z^n/n^2.
with Fig("circles", 100) as f:
    for i, s in enumerate(["1", "1/_n_", "1/_n_²"]):
        x, y, r = 44 + 84 * i, 42, 32
        disc(f, x, y, r, "wash")
        if i == 0:
            disc(f, x, y, r, "h")
        else:
            f.raw(f'<circle class="l" cx="{x}" cy="{y}" r="{r}" style="stroke-width:3"/>')
        if i == 1:
            f.dot(x + r, y, "c")
        f.text(x, 94, s, size=12)

# Equal weights for ten terms, and the weights (1-x)x^n for x = 0.7, 0.8, 0.9.
with Fig("weights", 150) as f:
    X, Y = (lambda k: 54 + 6.7 * k), (lambda w: 138 - 420 * w)
    f.box(X(-0.5), Y(0.1), 67, 42, "wash", r=0)
    f.line(48, 138, 250, 138, "h")
    for x in (0.7, 0.8, 0.9):
        curve(f, lambda k: (1 - x) * x ** k, X, Y, 0, 29, "l", n=29)
        f.text(X(0) - 7, Y(1 - x) + 4, f"_x_ = {x}", "end", 11)


# ---------------------------------------------------------------- How far can a divergent series be summed?
reading("dev.ana.tauberian.methods.doubling-for-ever")

# Three methods inside each other, with one series for each ring.
with Fig("reach", 176) as f:
    f.raw('<ellipse class="wash" cx="128" cy="88" rx="122" ry="84" style="opacity:.45"/>')
    f.raw('<ellipse class="wash" cx="128" cy="104" rx="94" ry="60" style="opacity:.6"/>')
    f.raw('<ellipse class="wash" cx="128" cy="124" rx="66" ry="36"/>')
    for cy, rx, ry in ((88, 122, 84), (104, 94, 60), (124, 66, 36)):
        f.raw(f'<ellipse class="l" cx="128" cy="{cy}" rx="{rx}" ry="{ry}"/>')
    f.text(128, 30, "1 − 2 + 3 − 4 + …", size=12)
    f.text(128, 72, "1 − 1 + 1 − 1 + …", size=12)
    f.text(128, 128, "1 + ½ + ¼ + …", size=12)

# The weights e^-t t^n / n! for three values of t.
with Fig("hump", 140) as f:
    X, Y = (lambda n: 12 + 5.9 * n), (lambda w: 126 - 540 * w)
    f.line(8, 126, 250, 126, "h")
    for t in (4, 12, 24):
        g = lambda n: math.exp(-t + n * math.log(t) - math.lgamma(n + 1))
        curve(f, g, X, Y, 0, 40, "l", n=40)
        f.text(X(t) + 2, Y(g(t)) - 7, f"_t_ = {t}", "middle", 11)


# ---------------------------------------------------------------- How does one calculate with slopes, and what do they force?
reading("dev.ana.deriv.mean-value.two-cameras")

# One graph around the point 1/2, magnified by 4 and by 16.
with Fig("zoom", 96) as f:
    g, p = lambda x: 0.9 * math.sin(1.5 * x), 0.5
    for i in range(3):
        w, x0 = 1.9 / 4 ** i, 5 + 85 * i
        X, Y = (lambda x: x0 + 38 + 38 * (x - p) / w), (lambda y: 48 - 38 * (y - g(p)) / w)
        f.box(x0, 10, 76, 76, "wash", r=0)
        # only the part inside the window
        run = [p + w * k / 200 for k in range(-200, 201) if abs(g(p + w * k / 200) - g(p)) <= w]
        curve(f, g, X, Y, run[0], run[-1], "l", n=60)
        f.dot(x0 + 38, 48, "c")

# The rectangle f times g grows by two strips and a corner.
with Fig("strips", 150) as f:
    x, y, a, b, p, q = 44, 34, 132, 86, 26, 18
    f.box(x, y, a, b, "wash", r=0)
    f.box(x + a, y, p, b, "wash", r=0); f.box(x, y - q, a, q, "wash", r=0)
    f.box(x, y - q, a + p, b + q, "l", r=0)
    f.line(x + a, y - q, x + a, y + b); f.line(x, y, x + a + p, y)
    f.text(x + a / 2, y + b + 18, "_f_"); f.text(x - 14, y + b / 2 + 5, "_g_")
    f.text(x + a + p / 2, y + b + 18, "_f_ ′_h_", size=12); f.text(x - 6, y - q / 2 + 4, "_g_′_h_", "end", 12)

# h^2 sin(pi/h) between the parabolas.
with Fig("wiggle", 150) as f:
    X, Y = (lambda x: 128 + 200 * x), (lambda y: 75 - 190 * y)
    f.line(8, 75, 248, 75, "h")
    curve(f, lambda x: x * x, X, Y, -0.6, 0.6, "h")
    curve(f, lambda x: -x * x, X, Y, -0.6, 0.6, "h")
    # equal steps in 1/h, so that no swing is lost
    for s in (1, -1):
        us = [1 / 0.6 + (24 - 1 / 0.6) * i / 700 for i in range(701)]
        f.path("M" + "L".join(f"{n1(X(s / u))} {n1(Y(math.sin(math.pi * s * u) / u ** 2))}" for u in us), "l")

# The way of the car against the time, its chord, and the two parallel tangents.
with Fig("road", 176) as f:
    s = lambda t: t + 1.5 * t * (1 - t) * (t - 0.4)
    X, Y = (lambda t: 20 + 216 * t), (lambda w: 160 - 146 * w)
    f.line(X(0), Y(0), X(1), Y(1), "h")
    curve(f, s, X, Y, 0, 1)
    f.dot(X(0), Y(0)); f.dot(X(1), Y(1))
    for e in (-1, 1):
        t = (2.8 + e * math.sqrt(2.8 ** 2 - 4.8)) / 6
        f.line(X(t - 0.13), Y(s(t) - 0.13), X(t + 0.13), Y(s(t) + 0.13), "x")
        f.dot(X(t), Y(s(t)), "c")


# ---------------------------------------------------------------- What does the sign of a slope say?
reading("dev.ana.deriv.sign.under-your-feet")

# The path among the fractions: 0 where x^2 < 2, and 1 where x^2 > 2. Dots at the fractions k/24.
with Fig("step", 110) as f:
    X = lambda x: 14 + 114 * x
    for k in range(0, 49):
        x = k / 24
        f.raw(f'<circle class="i" cx="{n1(X(x))}" cy="{86 if x * x < 2 else 26}" r="1.9"/>')
    f.text(X(0), 106, "0", size=12); f.text(X(1), 106, "1", size=12); f.text(X(2), 106, "2", size=12)

# A convex curve with a chord and a tangent.
with Fig("bend", 150) as f:
    g = lambda x: math.exp(x)
    X, Y = (lambda x: 128 + 78 * x), (lambda y: 142 - 28 * y)
    curve(f, g, X, Y, -1.45, 1.5)
    f.line(X(-1.1), Y(g(-1.1)), X(1.3), Y(g(1.3)), "h")
    f.line(X(-0.95), Y(1 - 0.95), X(1.4), Y(1 + 1.4), "x")
    f.dot(X(-1.1), Y(g(-1.1))); f.dot(X(1.3), Y(g(1.3))); f.dot(X(0), Y(1), "c")

# x + 2x^2 sin(1/x) near 0, between x - 2x^2 and x + 2x^2; heights are measured from the line y = x/2.
with Fig("wobble", 170) as f:
    X, Y = (lambda x: 128 + 700 * x), (lambda y: 85 - 420 * y)
    for s in (1, -1):
        curve(f, lambda x: x + 2 * s * x * x, X, Y, -0.17, 0.17, "h")
    for s in (1, -1):
        us = [1 / 0.17 + (110 - 1 / 0.17) * i / 900 for i in range(901)]
        f.path("M" + "L".join(f"{n1(X(s / u))} {n1(Y(s / u + 2 * math.sin(s * u) / u ** 2))}" for u in us), "l")
    f.dot(X(0), Y(0), "c")

# From the tangent at the left end to the tangent at the right end, by chords.
with Fig("chord", 160) as f:
    g = lambda x: 0.85 * x ** 3 + 0.05 * x
    d = lambda x: 2.55 * x * x + 0.05
    X, Y = (lambda x: 26 + 190 * x), (lambda y: 144 - 118 * y)
    a, b = 0.0, 1.0
    for x in (0.35, 0.6, 0.8):
        f.line(X(a), Y(g(a)), X(x), Y(g(x)), "h")
    for x in (0.0, 0.3, 0.6):
        f.line(X(x), Y(g(x)), X(b), Y(g(b)), "h")
    curve(f, g, X, Y, a, b)
    for p in (a, b):
        f.line(X(p - 0.1), Y(g(p) - 0.1 * d(p)), X(p + 0.1), Y(g(p) + 0.1 * d(p)), "x")
        f.dot(X(p), Y(g(p)))


# ---------------------------------------------------------------- Why are area and slope inverse to each other?
reading("dev.ana.integral.fundamental-one.broken-milometer")

# A rising speed, lower and upper boxes, and the differences pushed into one column.
with Fig("stack", 160) as f:
    g = lambda x: 0.5 * x + 0.5 * x * x * (3 - 2 * x)
    n, w = 7, 26
    X, Y = (lambda x: 10 + n * w * x), (lambda y: 146 - 126 * y)
    for i in range(n):
        lo, hi = g(i / n), g((i + 1) / n)
        if lo > 0:
            f.box(X(i / n), Y(lo), w, 126 * lo, "wash", r=0); f.box(X(i / n), Y(lo), w, 126 * lo, "h", r=0)
        for x in (X(i / n), 218):
            f.box(x, Y(hi), w, 126 * (hi - lo), "l", r=0)
    curve(f, g, X, Y, 0, 1, "x")
    f.line(6, 146, 250, 146, "h")

# The area up to x, and the strip from x to x + h with the box over it.
with Fig("strip", 160) as f:
    g = lambda x: 0.42 + 0.55 * x * x * (1.9 - x)
    X, Y = (lambda x: 14 + 220 * x), (lambda y: 134 - 118 * y)
    p, h = 0.58, 0.16
    area = lambda a, b: "M" + f"{n1(X(a))} 134L" + "L".join(f"{n1(X(a + (b - a) * i / 40))} {n1(Y(g(a + (b - a) * i / 40)))}" for i in range(41)) + f"L{n1(X(b))} 134Z"
    f.path(area(0, p + h), "wash")
    f.box(X(p), Y(g(p)), 220 * h, 118 * g(p), "l", r=0)
    curve(f, g, X, Y, 0, 1)
    f.line(8, 134, 250, 134, "h")
    f.text(X(p), 152, "_x_"); f.text(X(p + h) + 6, 152, "_x_ + _h_")
    f.text(X(0.33), 104, "_F_(_x_)")


# ---------------------------------------------------------------- Which areas can be calculated?
reading("dev.ana.integral.gaussian.under-the-bell")

# Integration by parts: a rising path of the point (u, v) between two corners.
with Fig("parts", 176) as f:
    X, Y = (lambda u: 40 + 190 * u), (lambda v: 150 - 134 * v)
    v = lambda u: 0.3 + 0.7 * ((u - 0.25) / 0.75) ** 1.8
    us = [0.25 + 0.75 * i / 60 for i in range(61)]
    path = "L".join(f"{n1(X(u))} {n1(Y(v(u)))}" for u in us)
    f.path(f"M{n1(X(0.25))} 150L{path}L{n1(X(1))} 150Z", "wash")
    f.path(f"M{n1(X(0))} {n1(Y(0.3))}L{path}L{n1(X(0))} {n1(Y(1))}Z", "h")
    f.box(X(0), Y(1), 190, 134, "l", r=0)
    f.box(X(0), Y(0.3), 190 * 0.25, 134 * 0.3, "l", r=0)
    f.path("M" + path, "x")
    f.text(X(0.68), Y(0.18), "∫ _v_ d_u_"); f.text(X(0.34), Y(0.74), "∫ _u_ d_v_")
    f.text(X(0.25), 168, "_u_(_a_)", size=12); f.text(X(1), 168, "_u_(_b_)", size=12)
    f.text(34, Y(0.3) + 4, "_v_(_a_)", "end", 12); f.text(34, Y(1) + 4, "_v_(_b_)", "end", 12)

# The round hill from above: slices on the left, rings on the right.
with Fig("hill", 124) as f:
    for x in (66, 190):
        for k in range(9):
            r = 56 * (1 - k / 9)
            f.raw(f'<circle class="wash" cx="{x}" cy="62" r="{n1(r)}" style="opacity:.28"/>')
    for i in range(-4, 5):
        d = 12 * i
        s = math.sqrt(56 ** 2 - d ** 2)
        f.line(66 + d, 62 - s, 66 + d, 62 + s)
    for k in range(1, 6):
        disc(f, 190, 62, 56 * k / 5, "l")

# The square with side X, a strip at its edge, and rays from the corner.
with Fig("rays", 176) as f:
    x0, y0, a, d = 50, 158, 120, 20
    f.box(x0, y0 - a, a, a, "wash", r=0)
    f.box(x0, y0 - a - d, a + d, a + d, "l", r=0)
    f.line(x0 + a, y0, x0 + a, y0 - a); f.line(x0, y0 - a, x0 + a, y0 - a)
    f.line(x0, y0, x0 + a + d, y0 - a - d)
    for s in (0.25, 0.5, 0.75):
        f.line(x0, y0, x0 + a + d, y0 - s * (a + d), "h")
    f.dot(x0 + a, y0 - 0.5 * a, "c")
    f.text(x0 + a, 174, "_X_", size=12); f.text(x0 + a + d + 6, y0 - 0.5 * (a + d) + 4, "slope _s_", "start", 12)

# The staircase over 1/x, with the pieces above the curve pushed into the first box.
with Fig("staircase", 160) as f:
    w, H, n = 32, 132, 7
    X, Y = (lambda x: 8 + w * x), (lambda y: 148 - H * y)
    def piece(k, at):
        pts = [(at + i / 20, 1 / (k + i / 20)) for i in range(21)]
        return "M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in pts) + f"L{n1(X(at + 1))} {n1(Y(1 / k))}Z"
    for k in range(1, n):
        f.path(piece(k, k), "wash"); f.path(piece(k, 0), "wash")
        f.path(piece(k, 0), "h")
        f.box(X(k), Y(1 / k), w, H / k, "l", r=0)
    f.box(X(0), Y(1), w, H, "h", r=0)
    curve(f, lambda x: 1 / x, X, Y, 1, n, "x")
    f.line(4, 148, 250, 148, "h")
    for k in range(1, n + 1):
        f.text(X(k), 160, str(k), size=11)


# ---------------------------------------------------------------- How well does a polynomial follow a function?
reading("dev.ana.deriv.taylor.wandering-centre")

# The sine and its first four polynomials at 0; each is drawn until it leaves the frame.
with Fig("sine", 150) as f:
    X, Y = (lambda x: 14 + 33 * x), (lambda y: 76 - 40 * y)
    f.line(8, 76, 254, 76, "h"); f.line(X(0), 8, X(0), 144, "h")
    def poly(n):
        return lambda x: sum((-1) ** (k // 2) * x ** k / math.factorial(k) for k in range(1, n + 1, 2))
    for n in (1, 3, 5, 7):
        p, e = poly(n), 0.0
        while e < 7.1 and abs(p(e + 0.02)) < 1.6:
            e += 0.02
        curve(f, p, X, Y, 0, e, "l")
        f.text(X(e) + (4 if n % 4 == 1 else 3), Y(p(e)) + (2 if p(e) > 0 else 4), str(n), "start", 12)
    curve(f, math.sin, X, Y, 0, 7.1, "x")

# One curve, three centres that walk to x, and what their tangents say about the height over x.
with Fig("walk", 172) as f:
    g = lambda x: 0.12 + 0.88 * x ** 2.2
    d = lambda x: 0.88 * 2.2 * x ** 1.2
    X, Y = (lambda x: 24 + 196 * x), (lambda y: 150 - 132 * y)
    x = 1.0
    f.line(12, 150, 250, 150, "h"); f.line(X(x), 150, X(x), Y(g(x)), "h")
    for i, t in enumerate((0.3, 0.55, 0.78)):
        guess = g(t) + d(t) * (x - t)
        f.line(X(t), Y(g(t)), X(x), Y(guess))
        f.line(X(t), Y(g(t)), X(t), 150, "h")
        xx = X(x) + 5 + 8 * i
        f.line(xx, Y(guess), xx, Y(g(x)), "x")
        f.line(X(x), Y(guess), xx, Y(guess), "h")
        f.dot(X(t), Y(g(t)))
    curve(f, g, X, Y, 0.0, x)
    f.dot(X(x), Y(g(x)))
    f.text(X(0.3), 166, "_a_"); f.text(X(0.55), 166, "_t_"); f.text(X(x), 166, "_x_")

# The function that is flat at 0 in every order.
with Fig("flat", 116) as f:
    X, Y = (lambda x: 130 + 40 * x), (lambda y: 96 - 84 * y)
    f.line(X(-3), Y(0), X(3), Y(0), "h"); f.line(X(-3), Y(1), X(3), Y(1), "h")
    curve(f, lambda x: math.exp(-1 / (x * x)) if abs(x) > 0.05 else 0.0, X, Y, -3, 3, "x")
    f.dot(X(0), Y(0)); f.text(X(0), 112, "0"); f.text(X(3) + 6, Y(1) + 4, "1", "start")


# ---------------------------------------------------------------- How is a sum compared with an integral?
reading("dev.ana.series.stirling.pack-of-cards")

# The logarithm with its chords between whole numbers; the slivers are filled.
with Fig("chords", 158) as f:
    X, Y = (lambda x: -86 + 104 * x), (lambda y: 142 - 116 * y)
    n = 3
    f.path(f"M{n1(X(1))} {n1(Y(0))}" + "".join(f"L{n1(X(k))} {n1(Y(math.log(k)))}" for k in range(1, n + 1)) + f"L{n1(X(n))} {n1(Y(0))}Z", "wash")
    for k in range(1, n):
        f.line(X(k), Y(math.log(k)), X(k + 1), Y(math.log(k + 1)))
        f.line(X(k + 1), Y(0), X(k + 1), Y(math.log(k + 1)), "h")
    curve(f, math.log, X, Y, 1, n + 0.05, "x")
    f.line(X(1) - 8, Y(0), X(n) + 12, Y(0), "h")
    for k in range(1, n + 1):
        f.dot(X(k), Y(math.log(k))); f.text(X(k), 156, str(k), size=12)

# The saw, the function q with this slope and 0 at whole numbers, and the one with average 0 after it.
with Fig("saw", 190) as f:
    X = lambda x: 40 + 68 * x
    rows = ((34, 48, lambda u: u - 0.5, "_s_"), (92, 200, lambda u: u * (u - 1) / 2, "_q_"), (156, 200, lambda u: u * (u - 1) / 2 + 1 / 12, "_b_₂"))
    for y0, k, g, name in rows:
        f.line(X(0) - 6, y0, X(3) + 6, y0, "h")
        for i in range(3):
            curve(f, lambda x: g(x - i), X, lambda v: y0 - k * v, i, i + 1, "x")
        if name:
            f.text(22, y0 + 4, name)
    for i in range(4):
        f.line(X(i), 8, X(i), 176, "h"); f.text(X(i), 189, str(i), size=12)

# Twenty throws of a coin: the chance of each number of heads.
with Fig("throws", 136) as f:
    N = 20
    for k in range(3, 18):
        p = math.comb(N, k) / 2 ** N
        h = 108 * p / 0.1762
        f.box(12 + 16 * (k - 3), 118 - h, 14, h, "m" if k == 10 else "wash", r=0)
    f.line(6, 118, 256, 118, "h")
    for k in (5, 10, 15):
        f.text(19 + 16 * (k - 3), 133, str(k), size=12)


# ---------------------------------------------------------------- May one differentiate a limit?
reading("dev.ana.exchange.derivative.stairs-and-diagonal")

# Stairs with two, four and sixteen steps along the diagonal of a square.
with Fig("stairs", 92) as f:
    for i, n in enumerate((2, 4, 16)):
        x0, y0, a = 10 + 85 * i, 84, 72
        f.box(x0, y0 - a, a, a, "l", r=0)
        f.line(x0, y0, x0 + a, y0 - a, "h")
        d = "M" + f"{n1(x0)} {n1(y0)}"
        for k in range(n):
            d += f"L{n1(x0 + a * (k + 1) / n)} {n1(y0 - a * k / n)}L{n1(x0 + a * (k + 1) / n)} {n1(y0 - a * (k + 1) / n)}"
        f.path(d, "x")

# The hyperbolas above the corner, and their slopes below.
with Fig("corner", 200) as f:
    X, Y = (lambda x: 130 + 70 * x), (lambda y: 100 - 48 * y)
    f.line(X(-1.7), Y(0), X(1.7), Y(0), "h")
    Z = lambda y: 154 - 32 * y
    f.line(X(-1.7), Z(0), X(1.7), Z(0), "h")
    for n in (1, 2, 4, 8):
        curve(f, lambda x: math.sqrt(x * x + 1 / n ** 2), X, Y, -1.7, 1.7, "l")
        curve(f, lambda x: x / math.sqrt(x * x + 1 / n ** 2), X, Z, -1.7, 1.7, "l")
    f.path(f"M{n1(X(-1.7))} {n1(Y(1.7))}L{n1(X(0))} {n1(Y(0))}L{n1(X(1.7))} {n1(Y(1.7))}", "x")
    f.line(X(-1.7), Z(-1), X(0), Z(-1), "x"); f.line(X(0), Z(1), X(1.7), Z(1), "x")
    # At 0 the limit of the slopes is 0, and not -1 or 1.
    for y in (-1, 1):
        f.raw(f'<circle class="c" style="stroke:var(--miss)" cx="{n1(X(0))}" cy="{n1(Z(y))}" r="2.6"/>')
    f.raw(f'<circle style="fill:var(--miss)" cx="{n1(X(0))}" cy="{n1(Z(0))}" r="2.6"/>')
    f.text(X(1.7) + 4, Z(1) + 4, "1", "start", 12); f.text(X(-1.7) - 4, Z(-1) + 4, "−1", "end", 12)


# ---------------------------------------------------------------- What can one do in a space whose points are maps?
reading("dev.ana.operators.exponential.carousel")

# The velocity on a carousel: the place itself, turned by a quarter, drawn at three tenths of its length.
with Fig("ride", 196) as f:
    cx, cy = 128, 98
    for r in (30, 60, 90):
        f.raw(f'<circle cx="{cx}" cy="{cy}" r="{r}" class="h" fill="none"/>')
    f.dot(cx, cy, "a", 2.6)
    for r, m in ((30, 4), (60, 8), (90, 12)):
        for i in range(m):
            w = 2 * math.pi * i / m + 0.2
            x, y = r * math.cos(w), r * math.sin(w)
            f.arrow(cx + x, cy - y, cx + x - 0.42 * y, cy - y - 0.42 * x, cut=(0, 0), k="x" if (r, i) == (90, 1) else "l")
    w = 2 * math.pi / 12 + 0.2
    f.line(cx, cy, cx + 90 * math.cos(w), cy - 90 * math.sin(w), "x")

# The exponential series of a quarter turn as a way with right angles.
with Fig("steps", 190) as f:
    t, R, ox, oy = 1.2, 125, 50, 172
    f.path(f"M{n1(ox + R)} {n1(oy)}A{R} {R} 0 0 0 {n1(ox)} {n1(oy - R)}", "h")
    p, d, l = [0, 0], [1, 0], 1.0
    pts = [(0, 0)]
    for k in range(9):
        p = [p[0] + l * d[0], p[1] + l * d[1]]
        pts.append(tuple(p)); d = [-d[1], d[0]]; l = l * t / (k + 1)
    f.path("M" + "L".join(f"{n1(ox + R * x)} {n1(oy - R * y)}" for x, y in pts), "l")
    f.line(ox, oy, ox + R * math.cos(t), oy - R * math.sin(t), "x")
    f.dot(ox, oy, "a", 2.6); f.dot(ox + R * math.cos(t), oy - R * math.sin(t), "x", 3.2)
    f.text(ox + R / 2, oy + 14, "1", "middle", 12); f.text(ox + R + 6, oy - R * t / 2, "_t_", "start", 12)


# ---------------------------------------------------------------- Do measurements see all of a vector?
reading("dev.ana.operators.dual-norm.stick-in-the-dark")

# One stick and its shadows on three rails.
with Fig("shadow", 118) as f:
    a = math.radians(35); L = 46
    for i, w in enumerate((90, 0, 35)):
        w = math.radians(w)
        cx, cy = 44 + 84 * i, 46
        u = (math.cos(w), math.sin(w)); m = (-u[1], u[0])
        if m[1] > 0 or (m[1] == 0 and m[0] < 0): m = (-m[0], -m[1])
        if i == 0: m = (1, 0)
        k = (30, 38, 26)[i]  # one factor for both directions, so that the rays meet the rail at a right angle
        wall = (cx + k * m[0], cy - k * m[1])
        P = lambda s: (cx + s * math.cos(a), cy - s * math.sin(a))
        Q = lambda s: (wall[0] + s * u[0], wall[1] - s * u[1])
        c = math.cos(w - a) * L / 2
        f.line(*Q(-34), *Q(34), "h")
        for s in (-1, 1):
            f.line(*P(s * L / 2), *Q(s * c), "h")
        f.line(*Q(-c), *Q(c), "x")
        f.line(*P(-L / 2), *P(L / 2), "l")

# The ball for the largest entry, a vector, and the line where an honest measurement shows 1.
with Fig("touch", 170) as f:
    cx, cy, r = 112, 100, 52
    f.box(cx - r, cy - r, 2 * r, 2 * r, "l", r=0)
    f.line(cx - 92, cy - r, cx + 116, cy - r, "x")
    k = 1.7
    f.arrow(cx, cy, cx + 0.45 * r * k, cy - r * k, cut=(0, 0))
    f.dot(cx + 0.45 * r, cy - r, "x", 3.2); f.dot(cx, cy, "a", 2.6)
    f.text(cx + 0.45 * r * k + 8, cy - r * k + 6, "_x_", "start"); f.text(cx + 118, cy - r + 16, "_f_ = 1", "end", 12)


# ---------------------------------------------------------------- What takes the place of the slope?
reading("dev.ana.linearise.derivative.step-that-vanished")

# A net of squares, its image under the complex square, and in red the image under the linear approximation.
with Fig("grid", 150) as f:
    a, s, n = complex(1.0, 0.55), 0.11, 2
    A = lambda z: (52 + 150 * (z - a).real, 82 - 150 * (z - a).imag)
    B = lambda w: (182 + 88 * (w - a * a).real, 82 - 88 * (w - a * a).imag)
    rng = range(-n, n + 1)
    for i in rng:
        f.line(*A(a + complex(i, -n) * s), *A(a + complex(i, n) * s)); f.line(*A(a + complex(-n, i) * s), *A(a + complex(n, i) * s))
        for g in (lambda u: complex(i, u), lambda u: complex(u, i)):
            pts = [B((a + g(-n + 2 * n * k / 24) * s) ** 2) for k in range(25)]
            f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l")
            L = lambda h: B(a * a + 2 * a * h)
            f.line(*L(g(-n) * s), *L(g(n) * s), "x")
    f.dot(*A(a), "a", 2.8); f.dot(*B(a * a), "a", 2.8)
    f.arrow(88, 24, 134, 24, bend=-8, cut=(0, 0)); f.text(111, 14, "_f_", "middle", 12)

# The wall over the parabola and lines through 0.
with Fig("ridge", 150) as f:
    X, Y = (lambda x: 128 + 76 * x), (lambda y: 130 - 76 * y)
    f.line(X(-1.5), Y(0), X(1.5), Y(0), "h")
    curve(f, lambda x: x * x, X, Y, -1.25, -0.045, "x")  # the point 0 is left out: a gap as wide as the ring
    curve(f, lambda x: x * x, X, Y, 0.045, 1.25, "x")
    for m in (1.0, 0.6, 0.3):
        f.line(X(-0.2 / max(m, .5)), Y(-0.2 * m / max(m, .5)), X(1.3), Y(1.3 * m), "l")
        f.dot(X(m), Y(m * m), "a", 3)
    f.raw(f'<circle cx="{n1(X(0))}" cy="{n1(Y(0))}" r="3.4" class="x" fill="none"/>')


# ---------------------------------------------------------------- How far apart can two maps with the same derivative be?
reading("dev.ana.linearise.antiderivatives.two-altimeters")

# The cut plane: two near points, and the way round 0.
with Fig("ramp", 140) as f:
    cx, cy, r = 138, 70, 62
    f.line(20, cy, cx, cy, "x"); f.dot(cx, cy, "x", 3)
    pts = [(cx + r * math.cos(math.radians(t)), cy - r * math.sin(math.radians(t))) for t in range(-170, 171, 5)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l")
    for s in (-1, 1):
        t = math.radians(170 * s)
        f.dot(cx + r * math.cos(t), cy - r * math.sin(t), "a", 3)
    f.text(cx + 8, cy + 4, "0", "start", 12)
    f.text(cx + r * math.cos(math.radians(170)) - 8, cy - 16, "_θ_ ≈ π", "end", 12)
    f.text(cx + r * math.cos(math.radians(170)) - 8, cy + 24, "_θ_ ≈ −π", "end", 12)

# One curve and its shifts on an interval; two pieces with shifts of their own.
with Fig("shifts", 150) as f:
    g = lambda x: 0.5 * math.sin(2.2 * x) + 0.25 * x
    for c, k in ((-0.75, "l"), (-0.25, "x"), (0.25, "l"), (0.75, "l")):
        curve(f, lambda x: g(x) + c, lambda x: 14 + 44 * x, lambda y: 84 - 42 * y, 0, 2.2, k)
    X, Y = (lambda x: 200 + 24 * x), (lambda y: 78 - 21 * y)
    f.line(X(0), 14, X(0), 140, "h")
    for c, d, k in ((0.0, 1.3, "x"), (1.3, 0.2, "l")):
        curve(f, lambda x: math.log(-x) + c, X, Y, -2.6, -0.12, k)
        curve(f, lambda x: math.log(x) + d, X, Y, 0.12, 2.6, k)


# ---------------------------------------------------------------- Is it enough to know how a map changes along the axes?
reading("dev.ana.linearise.partials.fog-on-the-mountain")

# Level lines of xy/(x^2 + y^2): rays through 0, with their heights.
with Fig("rays", 172) as f:
    cx, cy, r = 130, 86, 64
    for k in range(24):
        t = math.radians(15 * k); v = math.sin(2 * t)
        f.line(cx + 5 * math.cos(t), cy - 5 * math.sin(t), cx + r * math.cos(t), cy - r * math.sin(t), "h" if abs(v) < 0.01 else "l" if v > 0 else "x")
    for t, s in ((0, "0"), (45, "½"), (90, "0"), (135, "−½"), (180, "0"), (225, "½"), (270, "0"), (315, "−½")):
        a = math.radians(t)
        f.text(cx + (r + 13) * math.cos(a), cy - (r + 13) * math.sin(a) + 4, s, "middle", 12)
    f.dot(cx, cy, "a", 3)

# The box with the two edges.
with Fig("edges", 128) as f:
    f.box(66, 24, 124, 72, "h", r=0)
    f.arrow(66, 96, 190, 96, cut=(4, 4)); f.arrow(190, 96, 190, 24, cut=(4, 4))
    f.dot(66, 96, "a", 3); f.dot(190, 96, "a", 3); f.dot(190, 24, "a", 3)
    f.text(60, 116, "(_a_, _b_)", "middle", 12); f.text(128, 112, "_h_", "middle", 12); f.text(200, 64, "_k_", "start", 12)
    f.text(182, 16, "(_a_ + _h_, _b_ + _k_)", "middle", 12)


# ---------------------------------------------------------------- Does it matter in which direction one differentiates first?
reading("dev.ana.linearise.symmetric.four-corners")

# A parallelogram twice, with the signs at its corners; in red the sides along which one subtracts first.
with Fig("corners", 122) as f:
    for i in (0, 1):
        ox, oy = 26 + 126 * i, 92
        P = [(ox, oy), (ox + 58, oy - 8), (ox + 20, oy - 62), (ox + 78, oy - 70)]
        for a, b, along in ((0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 1)):
            f.line(*P[a], *P[b], "x" if along == i else "h")
        for (x, y), s, dy in zip(P, "+−−+", (18, 18, -10, -10)):
            f.dot(x, y, "a", 3); f.text(x, y + dy, s, "middle", 15)
    for ox in (26, 152):
        f.text(ox - 6, 95, "_a_", "end", 12); f.text(ox + 29, 102, "_h_", "middle", 12); f.text(ox + 5, 58, "_k_", "end", 12)


# ---------------------------------------------------------------- How does a volume begin to change?
reading("dev.ana.linearise.determinant.percents-add")

# The unit square, its image under 1 + tH, and in red the two strips that count.
with Fig("strips", 150) as f:
    ox, oy, s = 74, 128, 92
    P = lambda x, y: (ox + s * x, oy - s * y)
    a, b, c, d = 0.17, 0.10, 0.06, 0.2
    f.path("M{} {}L{} {}L{} {}L{} {}Z".format(*(n1(v) for q in (P(0, 0), P(1 + a, c), P(1 + a + b, 1 + c + d), P(b, 1 + d)) for v in q)), "l")
    f.box(*P(0, 1), s, s, "h", r=0)
    f.box(*P(1, 1), s * a, s, "x", r=0); f.box(*P(0, 1 + d), s, s * d, "x", r=0)
    f.text(*P(0.5, 0.45), "1", "middle", 12)

# A square carried by the stream x' = Ax with A = (1 0.8; 0 -1), at three times; all areas are equal.
with Fig("drop", 118) as f:
    for i, t in enumerate((0, 0.5, 1.0)):
        ox, oy, s = (8, 50, 124)[i], 84, 31
        e, g = math.exp(t), math.exp(-t); k = 0.8 * (e - g) / 2
        P = lambda x, y: (ox + s * (e * x + k * y), oy - s * g * y)
        f.path("M{} {}L{} {}L{} {}L{} {}Z".format(*(n1(v) for q in (P(0, 0), P(1, 0), P(1, 1), P(0, 1)) for v in q)), "x" if i == 2 else "l")
