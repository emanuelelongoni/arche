"""Draw the figures of the readings on loops (inquiry loops-first).

Every point is computed, and what a caption says is checked where it can be. Run `python3 tools/reading_figures_loops.py`.
"""
import cmath
import math

import drill_figures as df
from reading_figures_pieces import curve, dashed, disc, reading, ring

Fig, n1 = df.Fig, df.n1
TAU = math.tau


def e(t):
    return cmath.exp(1j * TAU * t)


def head(f, x, y, u, v, k="l", size=6):
    """An arrow from (x, y) to (u, v)."""
    a = math.atan2(v - y, u - x)
    wing = [(u - size * math.cos(a + s), v - size * math.sin(a + s)) for s in (.5, -.5)]
    f.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}M{n1(wing[0][0])} {n1(wing[0][1])}L{n1(u)} {n1(v)}L{n1(wing[1][0])} {n1(wing[1][1])}", k)


def turns(pts):
    """How often a closed list of complex numbers turns around 0."""
    s = sum(cmath.phase(b / a) for a, b in zip(pts, pts[1:] + pts[:1]))
    return round(s / TAU)


# ---------------------------------------------------------------- How does one measure the angle along a path?
reading("dev.top.loops.degree-homotopy.four-bearings")

with Fig("short", 160) as f:
    c, r = (128, 80), 60
    ring(f, *c, r, "l")
    t = .17
    z = e(t)
    P = (c[0] + r * z.real, c[1] - r * z.imag)
    f.line(c[0] - r, c[1], c[0] + r, c[1], "h"); f.line(*c, *P); f.line(c[0] - r, c[1], *P, "h")
    curve(f, [(c[0] + 24 * math.cos(TAU * t * k / 20), c[1] - 24 * math.sin(TAU * t * k / 20)) for k in range(21)])
    f.dot(c[0] - r, c[1], "c", 5); f.dot(*P, "a", 4.5); f.dot(c[0] + r, c[1], "b", 4)
    f.text(c[0] - r - 18, c[1] + 5, "−1"); f.text(c[0] + r + 12, c[1] + 5, "1"); f.text(P[0] + 12, P[1] - 4, "_z_")
    assert abs(math.atan(z.imag / (1 + z.real)) / math.pi - t) < 1e-12

with Fig("staircase", 214) as f:
    X = lambda s: 128 + 62 * math.cos(TAU * s)
    Z = lambda s: 16 * math.sin(TAU * s)
    H = lambda s: 150 - 44 * s
    ring_pts = [(X(k / 60), 188 + Z(k / 60)) for k in range(61)]
    curve(f, ring_pts, "l")
    curve(f, [(X(k / 60), H(k / 60) + Z(k / 60)) for k in range(-6, 166)], "h")
    curve(f, [(X(k / 60), H(k / 60) + Z(k / 60)) for k in range(0, 121)], "l")
    f.dot(X(0), 188, "a", 5); f.dot(X(0), H(0), "a", 5); f.dot(X(0), H(2), "b", 5)
    dashed(f, X(0), H(0) + 6, X(0), 182, "h")
    f.text(X(0) + 16, H(0) + 5, "0"); f.text(X(0) + 16, H(2) + 5, "2")

# ---------------------------------------------------------------- What can a turning number prove?
reading("dev.top.turns.zero-inside.dog-at-the-tree")

with Fig("images", 250) as f:
    p = lambda z: z ** 5 + z + 1
    for (cx, cy), r, want in zip(((66, 58), (190, 58), (66, 176), (190, 176)), (3, 1.2, .9, .3), (5, 5, 1, 0)):
        pts = [p(r * e(k / 720)) for k in range(720)]
        assert turns(pts) == want
        m = max(max(abs(q.real), abs(q.imag)) for q in pts)
        curve(f, [(cx + 48 * q.real / m, cy - 48 * q.imag / m) for q in pts + pts[:1]])
        f.dot(cx, cy, "b", 4); f.text(cx, cy + 66, f"{r}")

with Fig("ray", 168) as f:
    c, r = (128, 84), 66
    disc(f, *c, r); ring(f, *c, r, "l")
    a, b = (.1, -.45), (-.2, .15)
    d = math.dist(a, b); u = ((a[0] - b[0]) / d, (a[1] - b[1]) / d)
    dot = a[0] * u[0] + a[1] * u[1]
    lam = -dot + math.sqrt(1 - a[0] ** 2 - a[1] ** 2 + dot ** 2)
    q = (a[0] + lam * u[0], a[1] + lam * u[1])
    assert abs(math.hypot(*q) - 1) < 1e-12
    S = lambda v: (c[0] + r * v[0], c[1] - r * v[1])
    f.line(*S(b), *S(q))
    f.dot(*S(b), "c", 5); f.dot(*S(a), "a", 5); f.dot(*S(q), "b", 5)
    f.text(S(b)[0] - 22, S(b)[1] + 2, "_f_(_x_)"); f.text(S(a)[0] - 13, S(a)[1] + 6, "_x_"); f.text(S(q)[0] + 20, S(q)[1] + 12, "_r_(_x_)")

# ---------------------------------------------------------------- What is certain about the weather on the whole earth?
reading("dev.top.loops.borsuk-ulam.equally-warm")

with Fig("pairs", 150) as f:
    f.line(24, 14, 24, 126, "h"); f.line(24, 126, 244, 126, "h")
    # a fold in the middle: to the right, back, and on to the right; the way up goes on all the time
    fold = [(24 + 220 * (10 * (t - .5) ** 3 - 1.5 * (t - .5) + .5), 112 - 88 * t) for t in [k / 200 for k in range(201)]]
    assert min(q[0] for q in fold) >= 24 and max(q[0] for q in fold) <= 244.01
    curve(f, fold)
    k = next(i for i in range(200) if fold[i + 1][0] < fold[i][0])
    f.dot(*fold[k], "a", 5)
    j = next(i for i in range(k + 2, 201) if fold[i][0] > fold[k][0])
    dashed(f, fold[k][0], fold[k][1] - 6, fold[j][0], fold[j][1] + 5); f.dot(*fold[j], "c", 5)

with Fig("wind", 140) as f:
    for cx, sign in ((68, -1), (188, 1)):
        ring(f, cx, 70, 38, "l")
        for k in range(8):
            z = e(k / 8)
            a = (cx + 38 * z.real, 70 - 38 * z.imag)
            head(f, *a, a[0] + sign * 20 * z.real, a[1] - sign * 20 * z.imag, "l", 5)

# ---------------------------------------------------------------- Why do loops form a group?
reading("dev.top.loops.group.forget-the-timetable")

with Fig("strips", 184) as f:
    x0, y0, s = 58, 158, 134
    P = lambda a, t: (x0 + s * a, y0 - s * t)
    f.path("M" + "L".join(f"{n1(u)} {n1(v)}" for u, v in (P(.25, 0), P(.5, 0), P(.75, 1), P(.5, 1))) + "Z", "wash")
    f.box(x0, y0 - s, s, s)
    f.line(*P(.25, 0), *P(.5, 1)); f.line(*P(.5, 0), *P(.75, 1))
    for a, t in ((.18, "α"), (.5, "β"), (.82, "γ")):
        f.text(*P(a, .47), t)
    f.text(P(.25, 0)[0], y0 + 20, "¼"); f.text(P(.5, 0)[0], y0 + 20, "½"); f.text(P(.5, 1)[0], y0 - s - 6, "½"); f.text(P(.75, 1)[0], y0 - s - 6, "¾")

with Fig("lasso", 132) as f:
    way = [(40 + 1.18 * k, 88 - 26 * math.sin(k / 100 * 3.6)) for k in range(101)]
    curve(f, way, "h")
    ax, ay = way[-1]
    curve(f, [(ax + 34 - 34 * math.cos(TAU * k / 60), ay - 22 * math.sin(TAU * k / 60) * (1 + .25 * math.sin(TAU * k / 60))) for k in range(61)])
    f.dot(*way[0], "a", 5); f.dot(ax, ay, "a", 5)
    f.text(way[0][0], way[0][1] + 24, "_b_"); f.text(ax - 6, ay + 24, "_a_"); f.text(ax + 36, ay + 5, "α"); f.text(92, 54, "γ")

# ---------------------------------------------------------------- What does a loop not notice?
reading("dev.top.turns.moebius-rim.which-strip")

with Fig("glue", 112) as f:
    f.box(34, 24, 188, 60, "wash", 0); f.box(34, 24, 188, 60, "l", 0); dashed(f, 34, 54, 222, 54, "h")
    head(f, 34, 78, 34, 34); head(f, 222, 30, 222, 74)

with Fig("eight", 132) as f:
    for cx, d in ((88, -1), (168, 1)):
        ring(f, cx, 66, 40, "l"); f.dot(cx, 66, "c", 5)
        for k in range(8):
            z = e(k / 8)
            head(f, cx + 14 * z.real, 66 - 14 * z.imag, cx + 34 * z.real, 66 - 34 * z.imag, "h", 5)
            if abs(z.imag) > .5 or z.real * d > .5:
                head(f, cx + 62 * z.real, 66 - 62 * z.imag, cx + 46 * z.real, 66 - 46 * z.imag, "h", 5)

with Fig("square", 168) as f:
    x, y, s = 72, 30, 104
    f.box(x, y, s, s, "wash", 0)
    head(f, x, y + s, x + s, y + s); head(f, x, y, x + s, y); head(f, x, y + s, x, y); head(f, x + s, y + s, x + s, y)
    f.text(x + s / 2, y + s + 22, "_f_ ∘ α"); f.text(x + s / 2, y - 10, "_g_ ∘ α"); f.text(x - 14, y + s / 2 + 5, "γ"); f.text(x + s + 14, y + s / 2 + 5, "γ")

# ---------------------------------------------------------------- Does a loop remember anything on a sphere?
reading("dev.top.loops.sphere.touch-everything")


def hilbert(n):
    """The cells of a square board with 2^n columns in the order of Hilbert's curve."""
    out = []
    for d in range(4 ** n):
        x = y = 0
        t, s = d, 1
        while s < 2 ** n:
            rx = 1 & (t // 2); ry = 1 & (t ^ rx)
            if ry == 0:
                if rx:
                    x, y = s - 1 - x, s - 1 - y
                x, y = y, x
            x += s * rx; y += s * ry
            t //= 4; s *= 2
        out.append((x, y))
    return out


with Fig("everything", 168) as f:
    cells = hilbert(4)
    assert len(set(cells)) == 256 and all(abs(a - c) + abs(b - d) == 1 for (a, b), (c, d) in zip(cells, cells[1:]))
    s = 136 / 16
    f.box(60, 14, 136, 136, "wash", 0)
    curve(f, [(60 + s * (x + .5), 150 - s * (y + .5)) for x, y in cells])

with Fig("projection", 172) as f:
    cx, cy, r = 128, 64, 44
    ring(f, cx, cy, r, "l"); f.line(16, cy + r, 244, cy + r, "h")
    q = (cx, cy - r)
    for a, lab in ((-.28, "a"), (.62, "b")):
        p = (cx + r * math.cos(a * math.pi), cy - r * math.sin(a * math.pi)) if a < 0 else (cx + r * math.cos(math.pi * 1.12), cy - r * math.sin(math.pi * 1.12))
        t = (cy + r - q[1]) / (p[1] - q[1])
        g = (q[0] + t * (p[0] - q[0]), cy + r)
        f.line(*q, *g, "h"); f.dot(*p, "a", 4.5); f.dot(*g, "b", 4.5)
        if a < 0:
            f.text(p[0] + 14, p[1] - 4, "_p_"); f.text(g[0], g[1] + 24, "_p_′")
    f.dot(*q, "c", 5); f.text(q[0] + 16, q[1] - 4, "_q_")


def ball(v):
    """A point of the sphere, seen from the front and a little from above."""
    x, y, z = v
    a = .35
    return x, z * math.cos(a) - (-y) * math.sin(a) * -1, -y * math.cos(a) + z * math.sin(a)


def unit(v):
    n = math.sqrt(sum(c * c for c in v))
    return tuple(c / n for c in v)


def arc(p, q, m=24):
    w = math.acos(max(-1, min(1, sum(a * b for a, b in zip(p, q)))))
    return [tuple((math.sin((1 - k / m) * w) * a + math.sin(k / m * w) * b) / math.sin(w) for a, b in zip(p, q)) for k in range(m + 1)]


with Fig("thin", 172) as f:
    cx, cy, r = 128, 86, 72
    disc(f, cx, cy, r); ring(f, cx, cy, r, "l")
    wild = lambda s: unit((.62 * math.cos(TAU * s) + .1 * math.cos(TAU * 7 * s), -.72, .55 * math.sin(TAU * s) + .09 * math.sin(TAU * 9 * s)))
    S = lambda v: (cx + r * v[0], cy - r * v[2])
    curve(f, [S(wild(k / 300)) for k in range(301)], "h")
    cuts = [wild(k / 5) for k in range(6)]
    for k in range(5):
        assert max(math.dist(wild((k + j / 40) / 5), cuts[k]) for j in range(41)) < 1
        curve(f, [S(v) for v in arc(cuts[k], cuts[(k + 1) % 5])]); f.dot(*S(cuts[k]), "a", 4.5)

with Fig("holes", 128) as f:
    # without a plane, without a line, without a point
    f.path("M14 78L44 54H86L56 78Z", "wash"); f.path("M14 78L44 54H86L56 78Z", "h"); f.dot(50, 28, "a", 4.5); f.dot(50, 104, "a", 4.5)
    f.line(128, 14, 128, 118, "h")
    f.raw('<ellipse class="l" fill="none" cx="128" cy="66" rx="30" ry="10"/>')
    disc(f, 212, 66, 32); ring(f, 212, 66, 32, "l"); f.dot(212, 66, "c", 5)

# ---------------------------------------------------------------- Does it matter which loop comes first?
reading("dev.top.turns.two-nails.picture-on-two-nails")

with Fig("cord", 196) as f:
    A, B = (92, 56), (164, 56)
    # around A, around B, back around A, back around B; the later rounds are wider
    def loop(c, r, way):
        return [(c[0] + r * math.sin(way * TAU * k / 12), c[1] + r * math.cos(way * TAU * k / 12)) for k in range(3, 10)]
    stops = [(96, 150)] + loop(A, 13, -1) + [(128, 92)] + loop(B, 13, -1) + [(134, 112)] + loop(A, 25, 1) + [(118, 112)] + loop(B, 25, 1) + [(160, 150)]
    route = []
    for p0, p1, p2, p3 in zip([stops[0]] + stops, stops, stops[1:], stops[2:] + stops[-1:]):
        # the curve of Catmull and Rom with times that grow with the square root of the distance, so without kinks
        T = [0.0]
        for u, v in ((p0, p1), (p1, p2), (p2, p3)):
            T.append(T[-1] + max(math.dist(u, v), 1e-6) ** .5)
        mix = lambda u, v, a, b, t: tuple(((b - t) * c + (t - a) * d) / (b - a) for c, d in zip(u, v))
        for k in range(10):
            t = T[1] + (T[2] - T[1]) * k / 10
            a1, a2, a3 = mix(p0, p1, T[0], T[1], t), mix(p1, p2, T[1], T[2], t), mix(p2, p3, T[2], T[3], t)
            route.append(mix(mix(a1, a2, T[0], T[2], t), mix(a2, a3, T[1], T[3], t), T[1], T[2], t))
    route.append(stops[-1])
    for c in (A, B):
        assert abs(sum(cmath.phase(complex(q[0] - c[0], q[1] - c[1]) / complex(p[0] - c[0], p[1] - c[1])) for p, q in zip(route, route[1:]))) < 2.5
    curve(f, route)
    f.dot(*A, "a", 5); f.dot(*B, "a", 5)
    f.box(84, 150, 88, 38, "wash", 2); f.box(84, 150, 88, 38, "l", 2)

with Fig("squares", 128) as f:
    for x, full in ((28, True), (144, False)):
        f.box(x, 24, 78, 78, "wash", 0)
        if not full:
            f.raw(f'<circle class="c" cx="{x + 39}" cy="63" r="13"/>')
        head(f, x, 102, x + 78, 102); head(f, x, 24, x + 78, 24); head(f, x, 102, x, 24); head(f, x + 78, 102, x + 78, 24)
        f.text(x + 39, 122, "α" if full else "_a_"); f.text(x - 12, 68, "β" if full else "_b_")

with Fig("walk", 190) as f:
    N = 2000
    roots = [0, math.sqrt(3), -math.sqrt(3)]
    trail = [[r + 0j] for r in roots]
    for k in range(1, N + 1):
        w = 2 - 2 * e(k / N)
        for t in trail:
            z = t[-1]
            for _ in range(8):
                z -= (z ** 3 - 3 * z - w) / (3 * z * z - 3)
            assert abs(z - t[-1]) < .05
            t.append(z)
    ends = [t[-1] for t in trail]
    assert abs(ends[0] + math.sqrt(3)) < 1e-6 and abs(ends[1] - math.sqrt(3)) < 1e-6 and abs(ends[2]) < 1e-6
    S = lambda z: (126 + 52 * z.real, 92 - 52 * z.imag)
    assert min(z.real for z in trail[1]) > 1 > max(z.real for z in trail[0] + trail[2])
    f.line(12, 92, 244, 92, "h"); dashed(f, *S(1 + 1.5j), *S(1 - 1.5j))
    for t in trail:
        curve(f, [S(z) for z in t[::10] + t[-1:]])
        k = N // 4
        head(f, *S(t[k]), *S(t[k + 20]), "l", 7)
    for r, s in zip(roots, ("0", "√3", "−√3")):
        f.dot(*S(r + 0j), "a", 5); f.text(S(r + 0j)[0] + {"0": 11, "√3": -12, "−√3": -18}[s], 92 + (-9 if s == "−√3" else 20), s)
