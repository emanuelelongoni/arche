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
