"""Draw the figures of the readings on choices of representatives. Positions are computed from the numbers they show.

    python3 tools/reading_figures_cocycle.py
"""
import cmath
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def page(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def root(angle):
    """The angle of the chosen root, for an angle in degrees."""
    a = (angle + 180) % 360 - 180
    return (180 if a == -180 else a) / 2


# ---------------------------------------------------------------- what does a section fail by
page("dev.grp.sections.cocycle.square-roots")

# Numbers on a circle, and their chosen roots on a smaller one.
with Fig("halve", 216) as f:
    ox, oy, R, r = 124, 108, 88, 50
    at = lambda q, a: (ox + q * math.cos(math.radians(a)), oy - q * math.sin(math.radians(a)))
    f.path(f"M{ox - R} {oy}a{R} {R} 0 1 0 {2 * R} 0a{R} {R} 0 1 0 {-2 * R} 0", "h")
    f.path(f"M{ox} {oy + r}A{r} {r} 0 0 0 {ox} {oy - r}")
    f.path(f"M{ox} {oy + r}A{r} {r} 0 0 1 {ox} {oy - r}", "h")
    for a in (60, 180, -110):
        assert -90 < root(a) <= 90 and abs(cmath.rect(1, math.radians(root(a))) ** 2 - cmath.rect(1, math.radians(a))) < 1e-9
        x, y = at(R, a)
        u, v = at(r, root(a))
        f.arrow(x, y, u, v, 0, k="h", cut=(8, 8))
        f.dot(x, y, "a", 5)
        f.dot(u, v, "c", 5)
    x, y = at(R, 0)
    f.dot(x, y, "a", 3.4)
    f.text(x + 11, y + 5, "1")
    x, y = at(R, 180)
    f.text(x - 15, y + 5, "−1")
    x, y = at(r, 90)
    f.text(x + 9, y - 8, "_i_")

# Where the angles add up to too much or too little.
with Fig("square", 222) as f:
    ox, oy, h = 134, 100, 84
    X = lambda a: ox + h * a / 180
    Y = lambda a: oy - h * a / 180
    f.raw(f'<path class="wash" d="M{X(0)} {Y(180)}L{X(180)} {Y(180)}L{X(180)} {Y(0)}Z"/>')
    f.raw(f'<path class="wash" d="M{X(-180)} {Y(0)}L{X(-180)} {Y(-180)}L{X(0)} {Y(-180)}Z"/>')
    f.line(X(-180), Y(0), X(180), Y(0), "h")
    f.line(X(0), Y(-180), X(0), Y(180), "h")
    f.path(f"M{X(0)} {Y(180)}L{X(180)} {Y(0)}", "l", ' stroke-dasharray="4 4"')
    f.line(X(-180), Y(0), X(0), Y(-180))
    for a, b, u, v in ((-180, -180, 180, -180), (180, -180, 180, 180), (180, 180, -180, 180), (-180, 180, -180, -180)):
        f.line(X(a), Y(b), X(u), Y(v), "h")
    for a, b in ((40, 60), (180, 180)):
        bad = root(a) + root(b) != root(a + b)
        assert bad == (not -180 < a + b <= 180)
        f.dot(X(a), Y(b), "c" if bad else "a", 5)
    for a in (-180, 0, 180):
        f.text(X(a), Y(-180) + 18, str(a).replace("-", "−"), size=12)
        f.text(X(-180) - 8, Y(a) + 4, str(a).replace("-", "−"), "end", size=12)
    f.text(X(0), Y(-180) + 34, "angle of _x_", size=12.5)

# The dial, and the double of each odd position.
with Fig("dial", 212) as f:
    ox, oy, R = 128, 106, 80
    P = [(ox + R * math.sin(math.radians(36 * k)), oy - R * math.cos(math.radians(36 * k))) for k in range(10)]
    f.path(f"M{ox - R} {oy}a{R} {R} 0 1 0 {2 * R} 0a{R} {R} 0 1 0 {-2 * R} 0", "h")
    good = [k for k in range(1, 10, 2) if 2 * k % 10 == 0]
    assert good == [5]
    for k in (3, 5):
        m = 2 * k % 10
        f.arrow(*P[k], *P[m], 0, k="l" if k in good else "h", cut=(8, 8))
    for k, (x, y) in enumerate(P):
        f.dot(x, y, "c" if k % 2 else "a", 5.5)
        f.text(ox + (x - ox) * 1.2, oy + (y - oy) * 1.2 + 5, str(k))

# Two ways to bracket three representatives.
with Fig("brackets", 214) as f:
    f.text(128, 20, "_s_(_x_) _s_(_y_) _s_(_z_)")
    f.text(62, 106, "_s_(_xy_) _s_(_z_)")
    f.text(196, 106, "_s_(_x_) _s_(_yz_)")
    f.text(128, 196, "_s_(_xyz_)")
    for a, b, words, tx, ty, at in (
        ((112, 28), (66, 88), "_f_(_x_, _y_)", 78, 58, "end"), ((144, 28), (190, 88), "_x_ · _f_(_y_, _z_)", 178, 58, "start"),
        ((66, 114), (112, 180), "_f_(_xy_, _z_)", 78, 152, "end"), ((190, 114), (144, 180), "_f_(_x_, _yz_)", 178, 152, "start")):
        f.arrow(*a, *b, 0, cut=(2, 2))
        f.text(tx, ty, words, at, size=13)

# ---------------------------------------------------------------- which tables come from a group
page("dev.grp.extensions.group-from-cocycle.one-equation-is-enough")

# All products of the pairs with a sign and a carry; a prime marks the pairs with t.
with Fig("table", 232) as f:
    P = [(a, x) for x in (0, 1) for a in range(3)]

    def times(p, q):
        return (p[0] + (-q[0] if p[1] else q[0]) + (p[1] and q[1])) % 3, p[1] ^ q[1]

    name = lambda p: str(p[0]) + "′" * p[1]
    for p in P:
        assert len({times(p, q) for q in P}) == 6 == len({times(q, p) for q in P})
    u = (0, 1)
    assert times(times(u, u), u) == (1, 1) and times(u, times(u, u)) == (2, 1)
    X = lambda k: 62 + 30 * k
    for i, p in enumerate(P):
        f.text(X(i), 24, name(p), size=13)
        f.text(28, 54 + 30 * i, name(p), size=13)
        for j, q in enumerate(P):
            if times(p, q)[1]:
                f.box(X(j) - 14, 35 + 30 * i, 28, 28, r=4)
            f.text(X(j), 54 + 30 * i, name(times(p, q)))
    f.line(44, 32, 228, 32, "h")
    f.line(44, 32, 44, 216, "h")

# A homomorphism that is the identity on both ends.
with Fig("ends", 176) as f:
    A, G, H, Q = (30, 88), (128, 34), (128, 142), (226, 88)
    for (x, y), word in ((A, "_A_"), (G, "_G_"), (H, "_G_′"), (Q, "_Q_")):
        f.text(x, y + 5, word)
    for a, b in ((A, G), (A, H), (G, Q), (H, Q)):
        f.arrow(*a, *b, 0, cut=(17, 17))
    f.arrow(*G, *H, 0, k="x", cut=(17, 17))
    f.text(138, 93, "θ", "start")

# The same group twice, over the two generators of the quotient.
with Fig("nine", 150) as f:
    for ox, sign, bottom in ((66, 1, "3"), (190, -1, "6")):
        oy, R = 62, 42
        at = lambda k, r=R: (ox + r * math.sin(2 * math.pi * k / 9), oy - r * math.cos(2 * math.pi * k / 9))
        over = [k for k in range(9) if sign * k % 3 == 1]
        assert {3 * k % 9 for k in over} == {int(bottom)}
        f.path(f"M{ox - R} {oy}a{R} {R} 0 1 0 {2 * R} 0a{R} {R} 0 1 0 {-2 * R} 0", "h")
        for k in range(9):
            if k % 3 == 0:
                f.dot(*at(k), "a", 5)
            elif k in over:
                f.dot(*at(k), "c", 5)
            else:
                f.dot(*at(k), "a", 2)
            x, y = at(k, R + 14)
            f.text(x, y + 4, str(k), size=12)
        f.text(ox, 142, f"_u_³ is {bottom}", size=13)
