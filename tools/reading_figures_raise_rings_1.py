"""Draw the figures of the raised readings of the lane rings-1. Positions are computed from the maps themselves.

    python3 tools/reading_figures_raise_rings_1.py
"""
import drill_figures as df

DEV = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = DEV / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def grid(f, at, w, h):
    """Hairlines of squared paper through all points with |a| <= w and |b| <= h."""
    for a in range(-w, w + 1):
        f.line(*at(a, -h), *at(a, h), "h")
    for b in range(-h, h + 1):
        f.line(*at(-w, b), *at(w, b), "h")


# ---------------------------------------------------------------- What else becomes zero?
folder("dev.ring.quotient.kill.what-else-is-zero")

# The remainder of a + 2b after division by 5 at the point a + bi.
with Fig("digits", 352, 570) as f:
    u, W, H = 50, 5, 3
    at = lambda a, b: (285 + u * a, 176 - u * b)
    value = lambda a, b: (a + 2 * b) % 5
    for a in range(-W, W + 1):
        for b in range(-H, H + 1):
            x, y = at(a, b)
            if value(a, b) == 0:
                # Exactly the multiples of i - 2: (a + bi)(-2 - i)/5 has whole coordinates.
                assert (-2 * a + b) % 5 == 0 and (-a - 2 * b) % 5 == 0
                f.dot(x, y, "a", 17)
                f.raw(f'<text x="{x}" y="{y + 7.5}" text-anchor="middle" style="font-size:23px;fill:var(--air)">0</text>')
            else:
                assert (-2 * a + b) % 5 or (-a - 2 * b) % 5
                f.text(x, y + 7.5, str(value(a, b)), size=23)
    # The squares of the net around the point 0.
    for p, q in (((0, 0), (-2, 1)), ((0, 0), (1, 2)), ((-2, 1), (-1, 3)), ((1, 2), (-1, 3))):
        assert (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2 == 5
        (x, y), (s, t) = at(*p), at(*q)
        d = 5 ** .5 * u
        f.line(x + (s - x) * 21 / d, y + (t - y) * 21 / d, s - (s - x) * 21 / d, t - (t - y) * 21 / d)

# The product of a + u and b + v as an area.
with Fig("area", 150) as f:
    f.path("M160 28H232V132H40V96H160Z", "wash")
    f.path("M40 28H232V132H40ZM160 28V132M40 96H232")
    for x, y, s in ((100, 18, "b"), (196, 18, "v"), (24, 66, "a"), (24, 118, "u"), (100, 66, "ab"), (196, 66, "av"), (100, 118, "ub"), (196, 118, "uv")):
        f.text(x, y, f"_{s}_")

# Only the integer multiples of i - 2. The points i and 2 differ by one of them, their squares do not.
with Fig("line", 128) as f:
    u, W, H = 22, 5, 2
    at = lambda a, b: (128 + u * a, 58 - u * b)
    grid(f, at, W, H)
    on = [(-2 * m, m) for m in range(-2, 3)]
    f.line(*at(*on[0]), *at(*on[-1]))
    for p in on:
        f.dot(*at(*p), "a")
    f.path("M{} {}L{} {}".format(*at(0, 1), *at(2, 0)), "l", ' stroke-dasharray="2 3"')
    for p in ((0, 1), (2, 0), (-1, 0), (4, 0)):
        assert p not in on
        f.dot(*at(*p), "c")
    assert (0 - 2, 1 - 0) in on and (-1 - 4, 0) not in on
    f.text(at(0, 1)[0] + 9, at(0, 1)[1] - 6, "_i_"); f.text(at(2, 0)[0] + 9, at(2, 0)[1] - 6, "2")
    f.text(at(-1, 0)[0] - 1, at(-1, 0)[1] + 17, "−1"); f.text(at(4, 0)[0] + 9, at(4, 0)[1] - 6, "4")

# What becomes zero if i is 2, and if i is -2.
with Fig("both", 222) as f:
    u, N = 20, 5
    at = lambda a, b: (128 + u * a, 108 - u * b)
    grid(f, at, N, N)
    for a in range(-N, N + 1):
        for b in range(-N, N + 1):
            one, two = (a + 2 * b) % 5 == 0, (a - 2 * b) % 5 == 0
            assert (one and two) == (a % 5 == 0 and b % 5 == 0)
            if one and two:
                f.dot(*at(a, b), "a", 7)
            elif one:
                f.dot(*at(a, b), "b", 4.4)
            elif two:
                f.dot(*at(a, b), "c", 4.4)
