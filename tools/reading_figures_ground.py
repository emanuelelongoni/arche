"""Draw the figures of the readings on complex numbers, on growing and turning, and on tables of four numbers. What they state is computed.

    python3 tools/reading_figures_ground.py
"""
import cmath
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig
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
    P = plane(210, 286, 58)
    f.line(30, 286, 700, 286, "h"); f.line(210, 20, 210, 316, "h")
    q = 3 * z
    arrow(f, P(0), P(1j * z), ' style="stroke:var(--ink-4);stroke-width:1.8"', 11)
    for i in range(3):
        arrow(f, P(i * z), P((i + 1) * z), ' style="stroke:var(--canopy);stroke-width:3"', 13)
    for i in range(2):
        arrow(f, P(q + i * 1j * z), P(q + (i + 1) * 1j * z), ' style="stroke:var(--other);stroke-width:3"', 13)
    f.path(way([P(0), P(w * z)]), "l", ' style="stroke-dasharray:4 6"')
    f.dot(*P(w * z), "a", 7)
    f.text(P(z)[0] - 4, P(z)[1] + 32, "_z_", size=24)
    f.text(P(1j * z)[0] - 24, P(1j * z)[1] + 8, "_iz_", size=24)
    f.text(P(q)[0] + 18, P(q)[1] + 26, "3_z_", "start", 24)
    f.text(P(q + 1j * z)[0] + 18, P(q + 1j * z)[1] + 8, "+ 2_iz_", "start", 24)
    f.text(P(w * z)[0] - 16, P(w * z)[1] - 12, "(3 + 2_i_)_z_", "end", 24)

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
        for t in (1, 2):
            pass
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
with Fig("pentagon", 214) as f:
    P = plane(118, 107, 88)
    f.line(8, 107, 248, 107, "h")
    f.raw('<circle class="h" cx="118" cy="107" r="88"/>')
    c = [cmath.exp(2j * math.pi * i / 5) for i in range(5)]
    for a, b in ((1, 4), (2, 3)):
        f.path(way([P(c[a]), P(c[b])]), "l", ' style="stroke-dasharray:3 4"')
    for i, q in enumerate(c):
        f.dot(*P(q), "a" if i == 0 else "b" if i in (1, 4) else "c", 5)
    names = ["1", "_ζ_", "_ζ_²", "_ζ_³", "_ζ_⁴"]
    for i, q in enumerate(c):
        x, y = P(q * 1.17)
        f.text(x + (8 if i == 0 else 0), y + (16 if i == 0 else 5), names[i], size=15)
    for t, n in ((2 * c[1].real, "_x_"), (2 * c[2].real, "_y_")):
        if abs(t) < 1.45:
            f.line(P(t)[0], 101, P(t)[0], 113); f.text(P(t)[0], 130, n, size=15)
