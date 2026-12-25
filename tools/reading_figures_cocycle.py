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
