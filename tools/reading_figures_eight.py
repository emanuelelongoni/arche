"""Draw the figures of the readings on the densest packing in eight dimensions, and tabulate the two functions behind
its proof for the web page. Positions are computed from the mathematics.

    python3 tools/reading_figures_eight.py [name of a reading, or a part of it]
"""
import math
import sys
from fractions import Fraction

import drill_figures as df

ROOT = df.HERE.parents[2]
DEVS = ROOT / "library/developments"
Fig, n1 = df.Fig, df.n1
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""
pi, exp = math.pi, math.exp
CONSTANT = 36 / pi**2  # the only good mixture of the two functions


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


def polyline(points):
    return "M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in points)


# ── The two functions f+ and f- of s = |x|^2 ────────────────────────────────────────────────────────────────────
# By geo.eight.double-zeros, f = 4 sin^2(pi s/2) times the integral of Phi(it) e^{-pi s t}. The part of Phi that grows
# is integrated by hand, which also gives the values for s <= 2 (the proof of geo.eight.magic).
M = 40


def sigma(k, n):
    return sum(d**k for d in range(1, n + 1) if n % d == 0)


def times(a, b):
    out = [0] * M
    for i, x in enumerate(a):
        if x:
            for j in range(M - i):
                out[i + j] += x * b[j]
    return out


def inverse(a):
    out = [Fraction(1, a[0])]
    for n in range(1, M):
        out.append(-sum(a[k] * out[n - k] for k in range(1, n + 1)) / a[0])
    return out


def power_series():
    """phi/q, P, q Q in powers of q, and psi, p^2 Phi_- in powers of p, exactly."""
    e4 = [1] + [240 * sigma(3, n) for n in range(1, M)]
    a = [720 * (n + 1) * sigma(3, n + 1) for n in range(M)]
    delta = [1] + [0] * (M - 1)
    for n in range(1, M):
        for _ in range(24):
            delta = [delta[i] - (delta[i - n] if i >= n else 0) for i in range(M)]
    over = inverse(delta)
    v = [1] + [8 * sum(d for d in range(1, n + 1) if n % d == 0 and d % 4) for n in range(1, M)]
    w = [(-1) ** n * x for n, x in enumerate(v)]
    u1 = [16 * sigma(1, n + 1) if n % 2 == 0 else 0 for n in range(M)]
    u = [0] + u1[:-1]
    add = lambda x, y, s=1: [i + s * j for i, j in zip(x, y)]
    first = times(add(v, w), inverse(times(u1, u1)))
    second = times(add(w, u, -1), inverse(times(v, v)))
    minus = [128 * x for x in add(first, [0, 0] + second[:-2])]
    psi = [128 * x for x in add(times(add(u, v), inverse(times(w, w))), times(add(u, w, -1), inverse(times(v, v))))]
    return [[float(x) for x in y] for y in (times(times(a, a), over), times(times(a, e4), over), times(times(e4, e4), over), psi, minus)]


PHI, P, Q, PSI, MINUS = power_series()


def series(a, x):
    out = 0.0
    for c in reversed(a):
        out = out * x + c
    return out


def phi(t):
    """phi(it) for t >= 1."""
    return exp(-2 * pi * t) * series(PHI, exp(-2 * pi * t))


def psi(t):
    return series(PSI, exp(-pi * t))


def rest(t):
    """Phi_+ and Phi_- at it, without the terms that do not tend to 0."""
    if t == 0:
        return CONSTANT + 18144 / pi**2, -145.0
    if t < 1:
        return (-t * t * phi(1 / t) + CONSTANT * exp(2 * pi * t) - 8640 / pi * t + 18144 / pi**2,
                t * t * psi(1 / t) - exp(2 * pi * t) - 144)
    p, q = exp(-pi * t), exp(-2 * pi * t)
    return (-t * t * phi(t) + 12 / pi * t * q * series(P[1:], q) - CONSTANT * q * series(Q[2:], q), p * series(MINUS[3:], p))


def gauss(a, b, n=40):
    """The nodes and weights of Gauss and Legendre from a to b."""
    out = []
    for i in range(n):
        x = math.cos(pi * (i + 0.75) / (n + 0.5))
        for _ in range(60):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            slope = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / slope
        out.append(((a + b) / 2 + (b - a) / 2 * x, (b - a) / ((1 - x * x) * slope**2)))
    return out


ENDS = (0, 0.15, 0.5, 1, 2.5, 5, 12)
NODES = [(t, w, *rest(t)) for a, b in zip(ENDS, ENDS[1:]) for t, w in gauss(a, b)]


def eigenfunctions(s):
    """f+ and f- at a point with |x|^2 = s."""
    if abs(s) < 1e-9:
        return 8640 / pi, 0.0
    if abs(s - 2) < 1e-9:
        return 0.0, 0.0
    a = b = 0.0
    for t, w, x, y in NODES:
        e = w * exp(-pi * s * t)
        a, b = a + x * e, b + y * e
    square = 4 * math.sin(pi * s / 2) ** 2
    return (square * (-CONSTANT / (pi * (s - 2)) + 8640 / pi / (pi * s) ** 2 - 18144 / pi**2 / (pi * s) + a),
            square * (1 / (pi * (s - 2)) + 144 / (pi * s) + b))


STEP, LAST = 0.05, 9
TABLE = [(i * STEP, *(exp(2 * i * STEP) * x for x in eigenfunctions(i * STEP))) for i in range(round(LAST / STEP) + 1)]
for s, g, g_hat in ((2.5, -2.854607, 0.766932), (3, -0.998302, 0.462963)):  # library/evidence/replays/packing-eight.py
    a, b = eigenfunctions(s)
    assert abs(a - CONSTANT * b - g) < 1e-5 and abs(a + CONSTANT * b - g_hat) < 1e-5, s

if WANTED in "values":
    rows = lambda k: "[" + ", ".join(f"{r[k]:.2f}".rstrip("0").rstrip(".").replace("-0.00", "0") or "0" for r in TABLE) + "]"
    (ROOT / "web/components/study/hands/geo-eight/values.ts").write_text(
        "// Made by tools/reading_figures_eight.py; change it there.\n"
        "/** The values of f₊ and f₋ at |x|² = 0, 0.05, 0.1, …, 9, each multiplied by e^(2|x|²). */\n"
        f"export const STEP = {STEP};\nexport const PLUS = {rows(1)};\nexport const MINUS = {rows(2)};\n")

# ── The figures ─────────────────────────────────────────────────────────────────────────────────────────────────
DASH = ' stroke-dasharray="3 4"'

if reading("dev.geo.eight.bound.counted-twice"):
    with Fig("ring", 210) as f:
        # A ring of the length 6 with cars of the length 1, two of which overlap by 1/4.
        cx, cy, r = 128, 104, 66
        at = lambda u, r: (cx + r * math.sin(2 * pi * u / 6), cy - r * math.cos(2 * pi * u / 6))
        f.raw(f'<circle class="h" fill="none" cx="{cx}" cy="{cy}" r="{r}"/>')
        for mid, r2, k in ((0, r, "a"), (1.5, r, "a"), (2.25, r + 11, "b"), (4.3, r, "a")):
            f.path(polyline(at(mid - .5 + i / 24, r2) for i in range(25)), "l", ' fill="none" style="stroke-width:7;stroke-linecap:round;opacity:.45"')
            f.dot(*at(mid, r2), k, 4)
        f.text(cx, cy + 5, "length 6")
        f.text(*at(1.875, r + 34), "¼", size=13)

    with Fig("tent", 176) as f:
        X = lambda x: 128 + 74 * x
        f.path("M18 150H238", "h")
        f.path(f"M{X(0)} 150V46", "h")
        f.path(polyline([(X(-1.4), 150), (X(-1), 150), (X(0), 60), (X(1), 150), (X(1.4), 150)]), "l", ' fill="none"')
        for x in (-1, 0, 1):
            f.text(X(x), 168, str(x).replace("-", "−"))
        d = 0.6
        f.dot(X(d), 150 - 90 * (1 - d), "a", 4)
        f.path(f"M{n1(X(d))} 150V{n1(150 - 90 * (1 - d))}", "x")
        f.text(X(d) + 9, 150 - 90 * (1 - d) - 5, "overlap 1 − _d_", "start", 13)
        f.box(X(0) - 37, 14, 74, 12, "wash", 6); f.box(X(d) - 37, 24, 74, 12, "wash", 6)
        f.dot(X(0), 20, "a", 3.4); f.dot(X(d), 30, "b", 3.4)

    with Fig("arrows", 150) as f:
        # e^{2 pi i y p} for y = 1 on a ring of the length 6, for five cars; the arrows are laid head to tail.
        places = (0, 1, 2.1, 3.2, 5)
        x, y, unit = 74, 96, 44
        start = (x, y)
        for p in places:
            a = 2 * pi * p / 6
            u, v = x + unit * math.cos(a), y - unit * math.sin(a)
            f.arrow(x, y, u, v, 0, cut=(0, 1))
            x, y = u, v
        f.arrow(*start, x, y, 0, "x", cut=(0, 1))
        f.dot(*start, "a", 3.4)
        f.text(start[0] - 6, start[1] + 26, "the sum _S_")

    with Fig("repeat", 178) as f:
        base = [(0.2, 0.2), (0.6, 0.16), (0.42, 0.5), (0.82, 0.5), (0.2, 0.8), (0.65, 0.84)]
        for i in range(3):
            for j in range(2):
                f.path(f"M{20 + 72 * i} {16 + 72 * j}h72v72h-72Z", "h")
                for a, b in base:
                    f.raw(f'<circle class="{"wash" if (i, j) != (1, 0) else "m"}" cx="{n1(20 + 72 * i + 72 * a)}" cy="{n1(16 + 72 * j + 72 * b)}" r="11"/>')
        f.text(128, 174, "one piece, again and again", size=13)

    with Fig("lens", 132) as f:
        x1, x2, y, r, up = 98, 158, 62, 44, math.sqrt(44**2 - 30**2)
        for x in (x1, x2):
            f.raw(f'<circle class="l" fill="none" cx="{x}" cy="{y}" r="{r}"/>')
        f.path(f"M128 {n1(y - up)}A{r} {r} 0 0 1 128 {n1(y + up)}A{r} {r} 0 0 1 128 {n1(y - up)}Z", "wash")
        f.dot(x1, y, "a", 3.6); f.dot(x2, y, "b", 3.6)
        f.text(128, 126, "their common part", size=13)

if reading("dev.geo.eight.perfect.nothing-lost"):
    sinc = lambda x: 1 if abs(x) < 1e-9 else (math.sin(pi * x) / (pi * x)) ** 2
    with Fig("hits", 214) as f:
        X = lambda x: 128 + 36 * x
        f.path("M14 84H242", "h"); f.path("M14 188H242", "h")
        f.path(polyline([(X(-3.1), 84), (X(-1), 84), (X(0), 20), (X(1), 84), (X(3.1), 84)]), "l", ' fill="none"')
        f.path(polyline((X(i / 30), 188 - 64 * sinc(i / 30)) for i in range(-93, 94)), "l", ' fill="none"')
        for n in range(-3, 4):
            f.dot(X(n), 84 if n else 20, "a" if n == 0 else "b", 3.8)
            f.dot(X(n), 188 if n else 124, "a" if n == 0 else "b", 3.8)
        f.text(X(0), 104, "the tent at the integers", size=13); f.text(X(0), 208, "its transform at the integers", size=13)

    with Fig("lengths", 172) as f:
        # 240 sigma_3(m) vectors of the squared length 2m.
        X = lambda s: 24 + 20 * s
        f.path("M18 132H240", "h")
        most = 240 * sigma(3, 5)
        for m in range(1, 6):
            n = 240 * sigma(3, m)
            y = 132 - 92 * n / most
            f.path(f"M{X(2 * m)} 132V{n1(y)}", "l", ' style="stroke-width:5"')
            f.text(X(2 * m), y - 7, f"{n:,}".replace(",", " "), size=12)
            f.text(X(2 * m), 150, str(2 * m), size=13)
        f.dot(X(0), 132, "a", 4); f.text(X(0), 150, "0", size=13)
        f.text(124, 169, "|_x_|² for the vectors of _E_₈", size=13)

    with Fig("crossing", 118) as f:
        for x, g, words in ((66, lambda u: -24 * u - 4 * u * u, "simple"), (190, lambda u: -26 * u * u, "double")):
            f.path(f"M{x - 48} 48H{x + 48}", "h")
            f.path(polyline((x + 40 * u / 20, 48 - g(u / 14)) for u in range(-20, 21)), "l", ' fill="none"')
            f.dot(x, 48, "a", 4); f.text(x, 110, words, size=13)

    with Fig("magic", 300, 760) as f:
        # Both functions times e^{2|x|^2}, which moves no zero and changes no sign.
        X = lambda s: 40 + 78 * s
        Y = lambda v: 160 - 0.19 * v
        f.path("M30 160H750", "h")
        for k, name in ((-1, "l"), (1, "x")):
            pts = [(X(s), Y(a + k * CONSTANT * b)) for s, a, b in TABLE if 8 < Y(a + k * CONSTANT * b) < 292]
            f.path(polyline(pts), name, ' fill="none"' + (' style="stroke-width:2.2"'))
        for m in range(1, 5):
            f.dot(X(2 * m), 160, "a", 4.4)
            f.text(X(2 * m) + (0 if m > 1 else 18), 184 if m > 1 else 146, f"√{2 * m}" if m != 2 else "2", size=16)
        f.text(X(3), 104, "_f̂_", size=20); f.text(X(3.1), 262, "_f_", size=20)

    with Fig("parts", 156) as f:
        X = lambda s: 22 + 25 * s
        Y = lambda v: 76 - 0.105 * v
        f.path("M14 76H250", "h")
        for col, k, scale in ((1, "l", 1), (2, "x", -CONSTANT)):
            pts = [(X(r[0]), Y(scale * r[col])) for r in TABLE if 8 < Y(scale * r[col]) < 150]
            f.path(polyline(pts), k, ' fill="none"')
        for m in range(1, 5):
            f.dot(X(2 * m), 76, "a", 3.4)
        f.text(X(1.75), 22, "_a_", "start", 15); f.text(X(0.95), 32, "_b_", "end", 15)

    with Fig("hole", 160) as f:
        for i in range(-3, 4):
            for j in range(-2, 3):
                x, y = 120 + 32 * i + 16 * (j % 2), 76 - 27.7 * j
                if (i, j) == (1, 0):
                    f.raw(f'<circle class="h" fill="none" cx="{x}" cy="{n1(y)}" r="16"{DASH}/>')
                else:
                    f.raw(f'<circle class="wash" cx="{x}" cy="{n1(y)}" r="15.4"/>')
        f.dot(120, 76, "a", 3.6)

if reading("dev.geo.eight.paths.four-ways-to-i"):
    with Fig("bells", 150) as f:
        X = lambda x: 128 + 42 * x
        f.path("M12 122H244", "h")
        for t, k in ((3, "l"), (1 / 3, "x")):
            f.path(polyline((X(i / 20), 122 - 92 * exp(-pi * t * (i / 20) ** 2)) for i in range(-54, 55)), k, ' fill="none"')
        f.text(146, 40, "narrow", "start", 13); f.text(180, 88, "wide", "start", 13)
        f.text(128, 143, "the heights are not to scale", size=12)

    class Half:
        """A window on the upper half-plane."""

        def __init__(self, f, cx, base, unit):
            self.f, self.cx, self.base, self.unit = f, cx, base, unit

        def at(self, z):
            z = complex(z)
            return self.cx + self.unit * z.real, self.base - self.unit * z.imag

        def way(self, points, k="l", more=""):
            self.f.path(polyline(map(self.at, points)), k, ' fill="none"' + more)

        def head(self, z, w, k="l"):
            (x, y), (u, v) = self.at(z), self.at(w)
            m = ((x + u) / 2, (y + v) / 2)
            d = math.hypot(u - x, v - y)
            self.f.arrow(m[0] - (u - x) / d * 5, m[1] - (v - y) / d * 5, m[0] + (u - x) / d * 5, m[1] + (v - y) / d * 5, 0, k, (0, 0), 6)

    with Fig("rays", 330, 760) as f:
        BOLD = ' style="stroke-width:2.2"'
        for cx, after in ((190, False), (570, True)):
            h = Half(f, cx, 276, 104)
            f.path(f"M{cx - 160} 276H{cx + 160}", "h")
            if not after:
                for a in (-1, 0, 1):
                    h.way([a, a + 2.4j], "l", BOLD); h.head(a + .5j, a + 1.1j)
            else:
                for a, k in ((-1, "l"), (1, "l"), (0, "x")):
                    h.way([a, 1j], k, BOLD); h.head(a, 1j, k)
                h.way([1j, 2.4j], "x", BOLD); h.head(1.2j, 2.2j, "x")
                f.dot(*h.at(1j), "a", 6); f.text(h.at(1j)[0] + 16, h.at(1j)[1] - 8, "_i_", size=20)
            for a in (-1, 0, 1):
                f.dot(*h.at(a), "b", 4.4); f.text(h.at(a)[0], 304, str(a).replace("-", "−"), size=17)

    with Fig("swap", 178) as f:
        h = Half(f, 128, 150, 62)
        f.path("M10 150H246", "h")
        h.way([-1, 1j], "l")
        # The image of the segment from -1 to i under -1/z.
        pts = [-1 / complex(-1 + (1 + 1j) * i / 40) for i in range(0, 41)]
        h.way(pts, "x")
        for t in (.25, .5, .75):
            z = -1 + (1 + 1j) * t
            f.dot(*h.at(z), "a", 3.4); f.dot(*h.at(-1 / z), "b", 3.4)
        f.dot(*h.at(1j), "a", 4.6); f.text(128, 78, "_i_", size=15)
        f.text(66, 168, "−1", size=13); f.text(190, 168, "1", size=13)

    with Fig("letters", 172) as f:
        at = {"U": (62, 40), "V": (128, 138), "W": (194, 40)}
        f.arrow(*at["U"], *at["W"], -12, "l", (16, 16)); f.arrow(*at["W"], *at["U"], -12, "l", (16, 16))
        f.arrow(*at["V"], *at["W"], 12, "x", (18, 18)); f.arrow(*at["W"], *at["V"], 12, "x", (18, 18))
        for n, (x, y) in at.items():
            f.text(x, y + 6, f"_{n}_", size=20)
        f.text(128, 20, "−1/_z_", size=14); f.text(188, 104, "_z_ + 1", "start", 14)

if reading("dev.geo.eight.sign.it-only-falls"):
    def quotient(t):
        if t >= 1:
            return phi(t) / psi(t)
        # phi and psi at it from the values at i/t: Phi_+(i/t) = -phi(it)/t^2 and Phi_-(i/t) = psi(it)/t^2.
        u = 1 / t
        a, b = rest(u)
        return -(a - CONSTANT * exp(2 * pi * u) + 8640 / pi * u - 18144 / pi**2) / (b + exp(2 * pi * u) + 144)

    with Fig("falls", 176) as f:
        X = lambda t: 34 + 96 * t
        Y = lambda v: 146 - 30 * v
        f.path("M28 146H244M34 152V16", "h")
        f.path(f"M34 {n1(Y(CONSTANT))}H244", "h", DASH)
        f.path(polyline([(X(0), Y(CONSTANT))] + [(X(i / 40), Y(quotient(i / 40))) for i in range(8, 87)]), "l", ' fill="none"')
        f.raw(f'<circle class="b" cx="34" cy="{n1(Y(CONSTANT))}" r="4"/>')
        f.text(238, Y(CONSTANT) - 7, "36/π²", "end", 14)
        f.text(X(1), 166, "1", size=13); f.text(X(2), 166, "2", size=13); f.text(240, 138, "_t_", size=15)

    with Fig("jump", 150) as f:
        for cx, sign, words in ((66, -1, "_c_ too small"), (190, 1, "_c_ too large")):
            f.path(f"M{cx - 54} 70H{cx + 54}", "h")
            # Near 2 the transform is a small multiple of (s - 2) and a square.
            g = lambda u: sign * 26 * u + 40 * u * u
            f.path(polyline((cx + 46 * u / 20, 70 - g(u / 20)) for u in range(-20, 21) if g(u / 20) < 60), "l", ' fill="none"')
            f.dot(cx, 70, "a", 4); f.text(cx + (-9 if sign < 0 else 9), 92, "√2", "end" if sign < 0 else "start", 13); f.text(cx, 128, words, size=14)

    with Fig("share", 150) as f:
        best = ((1, 1), (2, pi / math.sqrt(12)), (3, pi / math.sqrt(18)), (8, pi**4 / 384), (24, pi**12 / math.factorial(12)))
        for i, (n, d) in enumerate(best):
            x = 26 + 51 * i
            f.path(f"M{x - 13} 16h26v96h-26Z", "h", ' fill="none"')
            f.box(x - 13, 112 - 96 * d, 26, 96 * d, "wash", 0)
            f.text(x, 134, str(n), size=14)
