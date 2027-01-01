"""Draw the figures of the readings on complex numbers, on growing and turning, and on tables of four numbers. What they state is computed.

    python3 tools/reading_figures_ground.py
"""
import cmath
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"


class Fig(df.Fig):
    def text(self, x, y, s, at="middle", size=None):
        """In the wide figures the letters are larger, the italic ones too: on a phone the figure shrinks to half."""
        super().text(x, y, s, at, size and round(size * (1.2 if self.w > 256 else 1)))
        if size:
            self.out[-1] = self.out[-1].replace('<tspan class="i">', f'<tspan class="i" style="font-size:{round(size * (1.26 if self.w > 256 else 1.05))}px">')


SOFT = ' style="fill:var(--moss-soft);fill-opacity:.8;stroke:none"'
PALE = ' style="fill:var(--ink-5);fill-opacity:.3;stroke:none"'
BOLD = ' style="stroke:var(--canopy);stroke-width:1.9"'
RED = ' style="stroke:var(--other);stroke-width:1.9"'


def folder(name):
    df.HERE = READINGS / f"dev.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def way(ps, closed=False):
    return "M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in ps) + ("Z" if closed else "")


def arrow(f, p, q, more=BOLD, head=8, k="l"):
    """A straight arrow that ends exactly in q."""
    d = math.dist(p, q)
    u, v = (q[0] - p[0]) / d, (q[1] - p[1]) / d
    f.path(way([p, q]), k, more)
    f.path(way([(q[0] - head * (u + s * .42 * v), q[1] - head * (v - s * .42 * u)) for s in (1,)] + [q] + [(q[0] - head * (u - .42 * v), q[1] - head * (v + .42 * u))]), k, more)


def arc(f, c, r, a, b, k="l", more=""):
    """From the angle a to the angle b in degrees, to the left."""
    P = lambda t: (c[0] + r * math.cos(math.radians(t)), c[1] - r * math.sin(math.radians(t)))
    f.path(way([P(a + (b - a) * i / 40) for i in range(41)]), k, more)


def plane(cx, cy, s):
    return lambda z: (cx + complex(z).real * s, cy - complex(z).imag * s)


# ================================================================ complex numbers: the field
folder("set.complex.field.two-quarter-turns")
with Fig("quarter", 150) as f:
    P = plane(128, 128, 88)
    f.line(14, 128, 242, 128, "h")
    for z, n in ((1, "1"), (1j, "_i_"), (-1, "−1")):
        arrow(f, P(0), P(z))
    f.text(224, 146, "1"); f.text(32, 146, "−1"); f.text(146, 42, "_i_"); f.text(128, 146, "0")
    arc(f, P(0), 58, 8, 80); arc(f, P(0), 58, 98, 170)
with Fig("mirror", 226) as f:
    P = plane(62, 112, 24)
    f.line(8, 112, 248, 112, "h")
    for z in (3 + 4j, 3 - 4j):
        arrow(f, P(0), P(z), BOLD if z.imag > 0 else RED)
    f.path(way([P(3 + 4j), P(3 - 4j)]), "h", ' style="stroke-dasharray:3 4"')
    f.text(P(3)[0] + 16, 24, "_w_ = 3 + 4_i_", "start"); f.text(P(3)[0] + 16, 210, "3 − 4_i_", "start")
    f.text(P(0)[0] - 10, 130, "0")
    f.text(74, 56, "5")

w, z = 3 + 2j, 1.5 + .5j
f_ = Fig("recipe", 330, 720)
with f_ as f:
    P = plane(210, 286, 53)
    f.line(30, 286, 700, 286, "h"); f.line(210, 20, 210, 316, "h")
    q = 3 * z
    for along in (False, True):  # the squared paper of z, cut at the edges of the drawing
        for n in range(-8, 9):
            line = [P(z * (complex(t / 40, n) if along else complex(n, t / 40))) for t in range(-400, 401)]
            line = [(x, y) for x, y in line if 30 <= x <= 700 and 8 <= y <= 322]
            if len(line) > 1:
                f.path(way([line[0], line[-1]]), "h", ' style="stroke:var(--canopy);stroke-opacity:.4"')
    arrow(f, P(0), P(1j * z), ' style="stroke:var(--ink-4);stroke-width:1.8"', 11)
    for i in range(3):
        arrow(f, P(i * z), P((i + 1) * z), ' style="stroke:var(--canopy);stroke-width:3"', 13)
    for i in range(2):
        arrow(f, P(q + i * 1j * z), P(q + (i + 1) * 1j * z), ' style="stroke:var(--other);stroke-width:3"', 13)
    f.path(way([P(0), P(w * z)]), "l", ' style="stroke-dasharray:4 6"')
    f.dot(*P(w * z), "a", 7)
    f.text(P(z)[0] * .5 + P(0)[0] * .5 + 20, P(z)[1] * .5 + P(0)[1] * .5 + 20, "_z_", size=24)
    f.text(P(1j * z)[0] - 24, P(1j * z)[1] + 8, "_iz_", size=24)
    f.text(P(q)[0] + 18, P(q)[1] + 26, "3_z_", "start", 24)
    f.text(P(q + 1j * z)[0] + 18, P(q + 1j * z)[1] + 8, "+ 2_iz_", "start", 24)
    f.text(P(w * z)[0] - 16, P(w * z)[1] - 12, "(3 + 2_i_)_z_", "end", 24)

with Fig("four-squares", 240) as f:
    P = plane(74, 138, 17)
    c = [0, 5 + .4j, 3.9 + 2.9j, .7 + 2.1j]
    mid = []
    for p, q in zip(c, c[1:] + c[:1]):
        out = -1j * (q - p)
        f.path(way([P(p), P(q), P(q + out), P(p + out)], True), "h")
        mid.append((p + q) / 2 + out / 2)
    f.path(way([P(p) for p in c], True), "l")
    assert abs(mid[3] - mid[1] - 1j * (mid[2] - mid[0])) < 1e-12 or abs(mid[3] - mid[1] + 1j * (mid[2] - mid[0])) < 1e-12
    f.path(way([P(mid[0]), P(mid[2])]), "l", BOLD); f.path(way([P(mid[1]), P(mid[3])]), "l", RED)
    for m in mid:
        f.dot(*P(m), "a", 4)

# ================================================================ angles
folder("set.complex.turn.three-squares")
with Fig("squares", 104) as f:
    s = 78
    for i in range(3):
        f.path(way([(11 + s * i, 90), (11 + s * i + s, 90), (11 + s * i + s, 90 - s), (11 + s * i, 90 - s)], True), "h")
    for i in (1, 2, 3):
        f.path(way([(11, 90), (11 + s * i, 90 - s)]), "l", BOLD)
w, z = 1.6 + .9j, 1.05 + .85j
with Fig("cross", 330, 720) as f:
    for cx, base, n1, n2, n3 in ((52, 1, "1", "_i_", "_w_"), (430, z, "_z_", "_iz_", "_wz_")):
        P = plane(cx, 296, 118)
        cell = [0, w.real * base, w * base, w.imag * 1j * base]
        f.path(way([P(c) for c in cell], True), "wash", SOFT)
        arrow(f, P(0), P(base), ' style="stroke:var(--ink-3);stroke-width:2.4"', 12)
        arrow(f, P(0), P(1j * base), ' style="stroke:var(--ink-3);stroke-width:2.4"', 12)
        f.path(way([P(base), P(w.real * base)]), "h")
        arrow(f, P(0), P(w * base), ' style="stroke:var(--canopy);stroke-width:3"', 13)
        a = math.degrees(cmath.phase(base))
        arc(f, P(0), 50, a, a + math.degrees(cmath.phase(w)), more=' style="stroke:var(--canopy);stroke-width:1.8"')
        if base == 1:
            f.text(P(1)[0], P(1)[1] + 28, n1, size=24); f.text(P(1j)[0] - 20, P(1j)[1] + 8, n2, size=24); f.text(P(w)[0] + 16, P(w)[1] - 6, n3, "start", 24)
        else:
            f.text(P(base)[0] + 18, P(base)[1] + 22, n1, size=24); f.text(P(1j * base)[0] - 24, P(1j * base)[1] + 4, n2, size=24); f.text(P(w * base)[0] + 18, P(w * base)[1] + 4, n3, "start", 24)

with Fig("on-paper", 330, 720) as f:
    P, z = plane(190, 300, 54), 2 + 1j
    assert z * (3 + 1j) == 5 + 5j
    for n in range(-1, 8):
        f.path(way([P(n), P(n + 5j)]), "h")
    for n in range(6):
        f.path(way([P(-1 + 1j * n), P(7 + 1j * n)]), "h")
    f.path(way([P(c) for c in (0, 3 * z, 5 + 5j, 1j * z)], True), "wash", SOFT)
    f.path(way([P(0), P(5 + 5j)]), "l", ' style="stroke:var(--canopy);stroke-width:2.4;stroke-dasharray:5 6"')
    for i in range(3):
        arrow(f, P(i * z), P((i + 1) * z), ' style="stroke:var(--canopy);stroke-width:3"', 13)
    arrow(f, P(3 * z), P(5 + 5j), ' style="stroke:var(--other);stroke-width:3"', 13)
    b = math.degrees(cmath.phase(z))
    arc(f, P(0), 80, 0, b, more=' style="stroke:var(--ink-3);stroke-width:2"'); arc(f, P(0), 92, b, 45, more=' style="stroke:var(--ink-3);stroke-width:2"')
    f.dot(*P(5 + 5j), "a", 7)
    f.text(P(z)[0] + 4, P(z)[1] + 30, "2 + _i_", "start", 22)
    f.text(P(3 * z)[0] + 14, P(3 * z)[1] + 8, "3(2 + _i_)", "start", 22)
    f.text(P(5 + 5j)[0] + 16, P(5 + 5j)[1] + 10, "5 + 5_i_", "start", 22)

# ================================================================ roots
folder("set.complex.roots.five-steps-home")
with Fig("walks", 150) as f:
    for k, x0, y0, s in ((1, 35, 126, 56), (2, 145, 86, 96)):
        u, p, pts = cmath.exp(2j * math.pi * k / 5), 0, [0]
        for i in range(5):
            p += u ** i
            pts.append(p)
        assert abs(p) < 1e-9
        P = plane(x0, y0, s)
        if k == 2:
            ys = [q.imag for q in pts]; P = plane(x0, 78 + (max(ys) + min(ys)) / 2 * s, s)
        for a, b in zip(pts, pts[1:]):
            arrow(f, P(a), P(b), ' style="stroke-width:1.4"', 7)
        f.dot(*P(0), "a", 4.6)
with Fig("same-circle", 196) as f:
    u = (3 + 4j) / 5
    c, r = 1 / (1 - u), 5 ** .5 / 2
    assert abs(c - (.5 + 1j)) < 1e-12
    P = plane(128 - .5 * 76, 98 + 76, 76)
    f.raw(f'<circle class="h" cx="{P(c)[0]:.1f}" cy="{P(c)[1]:.1f}" r="{r * 76:.1f}"/>')
    p = 0
    for i in range(5):
        q = p + u ** i
        assert abs(abs(q - c) - r) < 1e-12
        f.path(way([P(c), P(p)]), "h")
        arrow(f, P(p), P(q), BOLD, 8)
        p = q
    f.dot(*P(c), "b", 4); f.dot(*P(0), "a", 4.6)
    f.text(P(c)[0] + 12, P(c)[1] - 6, "_c_"); f.text(P(0)[0] - 12, P(0)[1] + 8, "0")
w = cmath.rect(2.2, math.radians(65))
with Fig("five-roots", 330, 720) as f:
    for cx, r0, a0, ends in ((175, 1, 0, False), (530, 2.2 ** .2, 13, True)):
        P = plane(cx, 165, 118)
        f.line(cx - 160, 165, cx + 172, 165, "h"); f.line(cx, 8, cx, 322, "h")
        f.raw(f'<circle class="h" cx="{cx}" cy="165" r="{118 * r0:.1f}"/>')
        c = [cmath.rect(r0, math.radians(a0 + 72 * i)) for i in range(5)]
        for q in c:
            f.path(way([P(0), P(q)]), "l")
        f.path(way([P(q) for q in c], True), "l", ' style="stroke:var(--canopy);stroke-width:2.2"')
        for i, q in enumerate(c):
            f.dot(*P(q), "b" if i else "a", 7)
        if ends:
            assert all(abs(q ** 5 - w) < 1e-9 for q in c)
            v = cmath.rect(1.33, math.radians(65))
            f.text(P(c[0])[0] + 14, P(c[0])[1] - 6, "_z_₀", "start", 23)
            arc(f, P(0), 40, 0, 13, more=' style="stroke:var(--canopy);stroke-width:2"')
        else:
            f.text(P(1)[0] + 12, P(1)[1] - 10, "1", "start", 23)
            f.text(P(c[1])[0] + 10, P(c[1])[1] - 8, "_ζ_", "start", 23)
with Fig("pentagon", 190) as f:
    P = plane(146, 95, 74)
    f.line(14, 95, 250, 95, "h")
    f.raw('<circle class="h" cx="146" cy="95" r="74"/>')
    c = [cmath.exp(2j * math.pi * i / 5) for i in range(5)]
    for a, b in ((1, 4), (2, 3)):
        f.path(way([P(c[a]), P(c[b])]), "l", ' style="stroke-dasharray:3 4"')
    for i, q in enumerate(c):
        f.dot(*P(q), "a" if i == 0 else "b" if i in (1, 4) else "c", 5)
    for i, (q, n) in enumerate(zip(c, ["1", "_ζ_", "_ζ_²", "_ζ_³", "_ζ_⁴"])):
        x, y = P(q * 1.17)
        f.text(x + (6 if i == 0 else 0), y + (16 if i == 0 else 5), n, size=15)
    for t, n in ((2 * c[1].real, "_x_"), (2 * c[2].real, "_y_")):
        f.line(P(t)[0], 89, P(t)[0], 101)
        f.text(P(t)[0], 118, n, size=15)

# ================================================================ growing and turning
folder("ana.exp.powers.lilies-at-noon")
with Fig("wild", 330, 720) as f:
    X, Y = lambda x: 50 + 210 * x, lambda y: 290 - 33 * y
    f.line(28, 290, 708, 290, "h"); f.line(50, 14, 50, 302, "h")
    f.path(way([(X(3 * i / 120), Y(2 ** (3 * i / 120))) for i in range(121)]), "l", ' style="stroke:var(--canopy);stroke-width:3"')
    for n in range(-40, 41):
        for m in range(-60, 61):  # with the value 3 at √2 the time m + n√2 has the value 2^m · 3^n
            x, y = m + n * math.sqrt(2), 2.0 ** m * 3.0 ** n
            if 0 <= x <= 3 and y < 8.2:
                f.dot(X(x), Y(y), "b", 3)
    for n in range(4):
        f.text(X(n), 320, str(n), size=20)
    for n in (1, 2, 4, 8):
        f.text(36, Y(n) + 6, str(n), "end", 20)
folder("ana.exp.logarithm.two-strips")
with Fig("stretch", 330, 720) as f:
    X, Y = lambda x: 40 + 98 * x, lambda y: 290 - 240 * y
    f.line(28, 290, 708, 290, "h"); f.line(40, 20, 40, 302, "h")
    for a, b in ((1, 2), (3, 6)):
        xs = [a + (b - a) * i / 60 for i in range(61)]
        f.path(way([(X(x), Y(1 / x)) for x in xs] + [(X(b), Y(0)), (X(a), Y(0))], True), "wash", SOFT)
        f.line(X(a), Y(0), X(a), Y(1 / a)); f.line(X(b), Y(0), X(b), Y(1 / b))
        assert abs(math.log(b / a) - math.log(2)) < 1e-12
    f.path(way([(X(.9 + 5.9 * i / 200), Y(1 / (.9 + 5.9 * i / 200))) for i in range(201)]), "l", ' style="stroke:var(--canopy);stroke-width:3"')
    for n in range(1, 7):
        f.text(X(n), 320, str(n), size=22)
    f.text(X(1.72), Y(1 / 1.72) - 24, "1/_x_", "start", 23)
folder("ana.exp.circle.no-circle-inside")
with Fig("velocity", 210) as f:
    P, q = plane(118, 122, 82), cmath.exp(.62j)
    f.line(14, 122, 244, 122, "h"); f.line(118, 20, 118, 206, "h")
    f.raw('<circle class="h" cx="118" cy="122" r="82"/>')
    arrow(f, P(0), P(1j * q)); arrow(f, P(0), P(q)); arrow(f, P(q), P(q + 1j * q), RED)
    arc(f, P(0), 30, 0, math.degrees(.62))
    f.text(P(.55 * q)[0] - 7, P(.55 * q)[1] - 7, "1"); f.text(P(0)[0] + 41, P(0)[1] - 7, "_t_")
    f.dot(*P(q), "a", 5)
folder("ana.exp.euler.imaginary-interest")
with Fig("heaps", 200) as f:
    P, p = plane(30, 172, 150), 0
    f.line(8, 172, 250, 172, "h"); f.line(30, 8, 30, 194, "h")
    arc(f, P(0), 150, 0, 90, "h")
    for k in range(6):
        q = p + 1j ** k / math.factorial(k)
        if k < 4:
            arrow(f, P(p), P(q), RED if k % 2 else BOLD, 8 if k < 3 else 6)
        else:
            f.line(*P(p), *P(q))
        p = q
    assert abs(p - cmath.exp(1j)) < .002
    f.dot(*P(cmath.exp(1j)), "a", 4)
    f.text(104, 190, "1"); f.text(194, 100, "_i_"); f.text(146, 16, "−½")

# ================================================================ tables
LETTER = [[(0, 0), (0, 3), (2, 3)], [(0, 2), (1, 2)]]


def move(t, p):
    (a, b), (c, d) = t
    return complex(a * p[0] + b * p[1], c * p[0] + d * p[1])


def after(s, t):
    """First t, then s."""
    return [[sum(s[i][k] * t[k][j] for k in (0, 1)) for j in (0, 1)] for i in (0, 1)]


def letter(f, P, t, width=6, size=1):
    for s in LETTER:
        f.path(way([P(size * move(t, p)) for p in s]), "l", f' style="stroke:var(--ink);stroke-width:{width};stroke-linecap:round;stroke-linejoin:round"')


STILL, SHEET, TURN, MIRROR = [[1, 0], [0, 1]], [[2, -1], [1, 1]], [[0, -1], [1, 0]], [[-1, 0], [0, 1]]
folder("lin.plane.tables.letter-on-rubber")
with Fig("given", 340, 720) as f:
    for cx, cy, s, t in ((62, 276, 74, STILL), (452, 276, 74, SHEET)):
        P = plane(cx, cy, s)
        if t is STILL:
            for n in range(4):
                f.path(way([P(min(n, 2)), P(complex(min(n, 2), 3))]), "h"); f.path(way([P(1j * n), P(2 + 1j * n)]), "h")
        f.path(way([P(move(t, p)) for p in ((0, 0), (1, 0), (1, 1), (0, 1))], True), "wash", SOFT)
        if t is STILL:
            letter(f, P, t, 8)
            f.text(P(2 + 3j)[0] + 12, P(3j)[1] + 7, "(2, 3)", "start", 20)
        arrow(f, P(0), P(move(t, (1, 0))), ' style="stroke:var(--canopy);stroke-width:3.4"', 14)
        arrow(f, P(0), P(move(t, (0, 1))), ' style="stroke:var(--other);stroke-width:3.4"', 14)
        u, v = move(t, (1, 0)), move(t, (0, 1))
        say = lambda z: f"({z.real:.0f}, {z.imag:.0f})".replace("-", "−")
        f.text(P(u)[0] + 12, P(u)[1] + (28 if t is STILL else 6), say(u), "start", 20)
        if t is SHEET:
            f.text(P(v)[0] - 12, P(v)[1] + 2, say(v), "end", 20)
        f.dot(*P(0), "a", 6)
with Fig("letter", 214) as f:
    P = plane(112, 196, 34)
    for n in range(4):
        f.path(way([P(move(SHEET, (min(n, 2), 0))), P(move(SHEET, (min(n, 2), 3)))]), "h"); f.path(way([P(move(SHEET, (0, n))), P(move(SHEET, (2, n)))]), "h")
    f.path(way([P(move(SHEET, p)) for p in ((0, 0), (1, 0), (1, 1), (0, 1))], True), "wash", SOFT)
    letter(f, P, SHEET, 5)
    arrow(f, P(0), P(move(SHEET, (1, 0))), ' style="stroke:var(--canopy);stroke-width:2.6"', 10)
    arrow(f, P(0), P(move(SHEET, (0, 1))), ' style="stroke:var(--other);stroke-width:2.6"', 10)
    f.text(P(1 + 5j)[0] + 9, P(5j)[1] + 4, "(1, 5)", "start")
with Fig("bend", 190) as f:
    P = plane(118, 130, 42)
    for n in (-1, 0, 1):
        f.path(way([P(complex(n, -1 + n * n)), P(complex(n, min(3, 2 + n * n)))]), "h")
    for m in (-1, 0, 1, 2):
        pts = [(x / 20, m + (x / 20) ** 2) for x in range(-44, 45)]
        f.path(way([P(complex(x, y)) for x, y in pts if y < 3]), "l")
    f.dot(*P(0), "a", 4.6)
with Fig("slides", 250, 720) as f:
    p, q = 2 + 1j, -1 + 1j
    r = q + p / 2
    e = p - r * 2 / 3
    assert abs(r - 1.5j) < 1e-9 and abs(e - 2) < 1e-9
    for cx, (u, v), old in ((88, (p, q), None), (322, (p, r), (p, q)), (572, (e, r), (p, r))):
        P = plane(cx, 196, 58)
        if old:
            f.path(way([P(z) for z in (0, old[0], sum(old), old[1])], True), "wash", PALE)
        f.path(way([P(z) for z in (0, u, u + v, v)], True), "wash", SOFT)
        f.path(way([P(u), P(u + v), P(v)]), "l")
        arrow(f, P(0), P(u), ' style="stroke:var(--canopy);stroke-width:3.2"', 13)
        arrow(f, P(0), P(v), ' style="stroke:var(--other);stroke-width:3.2"', 13)
        f.dot(*P(0), "a", 5)
    P = plane(572, 196, 58)
    f.text(P(1)[0], 224, "2", size=19); f.text(P(0)[0] - 14, P(.75j)[1] + 7, "1½", "end", 19)
folder("lin.plane.product.mirror-then-turn")
with Fig("orders", 370, 720) as f:
    for row, (s, t) in enumerate(((MIRROR, TURN), (TURN, MIRROR))):
        y = 92 + 186 * row
        for i, m in enumerate((STILL, t, after(s, t))):
            P = plane(118 + 242 * i, y, 42)
            f.path(way([P(-2.1), P(2.1)]), "h"); f.path(way([P(-1.95j), P(1.95j)]), "h")
            if row and i == 2:
                f.text(P(-.6 - .5j)[0], P(-.6 - .5j)[1] + 12, "?", size=44)
            else:
                letter(f, P, m, 7, .62)
        for i in (0, 1):
            x = 239 + 242 * i
            arrow(f, (x - 22, y), (x + 22, y), ' style="stroke:var(--canopy);stroke-width:2.4"', 12)
            f.text(x, y - 16, ("turn", "mirror")[(i + row) % 2], size=17)
    assert after(MIRROR, TURN) == [[-v for v in r] for r in after(TURN, MIRROR)]
with Fig("half-turn", 190) as f:
    P = plane(128, 95, 42)
    f.path(way([P(-2.6), P(2.6)]), "h"); f.path(way([P(-2j), P(2j)]), "h")
    letter(f, P, after(MIRROR, TURN), 5, .62); letter(f, P, after(TURN, MIRROR), 5, .62)
    arc(f, P(0), 70, 50, 213, "l", BOLD)
    z = P(0)[0] + 70 * math.cos(math.radians(213)), P(0)[1] - 70 * math.sin(math.radians(213))
    w = math.radians(213 - 8)
    arrow(f, (P(0)[0] + 70 * math.cos(w), P(0)[1] - 70 * math.sin(w)), z, BOLD, 9)
with Fig("buses", 150) as f:
    town = {1: (50, 75), 2: (200, 32), 3: (200, 118)}
    for i, j, bow in ((1, 2, 9), (2, 1, 9), (2, 3, 0), (3, 1, -10)):
        (x, y), (u, v) = town[i], town[j]
        d = math.dist((x, y), (u, v)); g, h = (u - x) / d, (v - y) / d
        arrow(f, (x + 17 * g - bow * h, y + 17 * h + bow * g), (u - 17 * g - bow * h, v - 17 * h + bow * g), BOLD, 9)
    for n, (x, y) in town.items():
        f.text(x, y + 6, str(n), size=17)
folder("lin.plane.scalar.shopping-list")
with Fig("baskets", 370, 720) as f:
    P = plane(150, 330, 46)
    f.line(40, 330, 690, 330, "h"); f.line(150, 8, 150, 352, "h")
    for c in (6, 12, 18):
        f.path(way([P(complex(c / 3, 0)), P(complex(max(0, (c - 14) / 3), min(7, c / 2)))]), "l", ' style="stroke:var(--canopy);stroke-width:3"' if c == 12 else "")
        for k in range(8):
            x, y = (c - 2 * k) / 3, k
            if x == int(x) and x >= 0:
                f.dot(*P(complex(x, y)), "b" if c != 12 else "a", 6)
        x, y = P(complex((c - 9) / 3, 4.5) if c > 6 else 2 / 3 + 2j)
        f.text(0, 0, f"{c} coins", size=20)
        f.out[-1] = f.out[-1].replace("<text", f'<text transform="translate({x + 7:.1f} {y - 5:.1f}) rotate({math.degrees(math.atan2(3, 2)):.1f})"', 1)
    for n in (2, 4, 6):
        f.text(P(n)[0], 358, str(n), size=20)
    for n in (3, 6):
        f.text(138, P(1j * n)[1] + 8, str(n), "end", 20)
    f.text(P(6.7)[0], 358, "pounds of apples", "start", 20)
    f.text(138, P(4.7j)[1], "pounds", "end", 20); f.text(138, P(4.7j)[1] + 27, "of pears", "end", 20)
    arrow(f, P(0), P(3 + 2j), ' style="stroke:var(--other);stroke-width:3.4"', 15)
    f.text(P(3 + 2j)[0] + 9, P(3 + 2j)[1] + 25, "(3, 2)", "start", 20)
    f.text(P(4.9)[0], 120, "a basket is a point,", "start", 18); f.text(P(4.9)[0], 146, "the prices are an arrow", "start", 18)
with Fig("wall", 206) as f:
    P = plane(40, 178, 32)
    f.path(way([P(-.6), P(6.4)]), "h"); f.path(way([P(-.6j), P(5.2j)]), "h")
    f.path(way([P(4.35 - .525j), P(.6 + 5.1j)]), "l", BOLD)
    q = 5 + 4j
    foot = q - 11 / 13 * (3 + 2j)
    assert abs(3 * foot.real + 2 * foot.imag - 12) < 1e-9
    f.path(way([P(q), P(foot)]), "l", ' style="stroke:var(--ink-3);stroke-dasharray:4 4"')
    arrow(f, P(0), P(3 + 2j), RED)
    f.dot(*P(q), "a", 4.6)
    f.text(P(q)[0] + 4, P(q)[1] - 10, "(5, 4)"); f.text(P(1.2 + .8j)[0] + 8, P(1.2 + .8j)[1] + 16, "_p_")
