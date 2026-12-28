"""Draw the figures of the readings on solutions at every prime. Positions are computed from the numbers they show.

    python3 tools/reading_figures_places.py
"""
import math
from fractions import Fraction

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def page(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def exponent(p, x):
    """How often p divides the fraction x."""
    x, v = Fraction(x), 0
    a, b = x.numerator, x.denominator
    while a % p == 0:
        a, v = a // p, v + 1
    while b % p == 0:
        b, v = b // p, v - 1
    return v


# ---------------------------------------------------------------- how many ways to say how large a fraction is
page("dev.nt.places.approximation.who-pays")

with Fig("balance", 206) as f:
    x = Fraction(1024, 1025)
    size = {"∞": abs(float(x)), **{str(p): float(p) ** -exponent(p, x) for p in (2, 3, 5, 41)}}
    assert abs(math.prod(size.values()) - 1) < 1e-12
    zero, unit = 72, 8.6
    f.line(18, zero, 240, zero, "h")
    for i, (name, s) in enumerate(size.items()):
        cx, h = 40 + 44 * i, unit * math.log2(s)
        if abs(h) > .5:
            f.box(cx - 11, zero - max(h, 0), 22, abs(h), "wash", r=1)
            f.line(cx - 11, zero - h, cx + 11, zero - h, "l")
        else:
            f.line(cx - 11, zero, cx + 11, zero, "l")
        f.text(cx, 194, name)
        value = {"∞": "≈ 1", "2": "1/1024", "3": "1", "5": "25", "41": "41"}[name]
        f.text(cx, zero - h + (15 if h < -.5 else -6), value, size=11.5)

with Fig("rays", 222) as f:
    X = lambda n: 24 + 52 * math.log2(n)
    for zero, val in ((84, lambda n: math.log2(n) * 17), (142, lambda n: -17 * exponent(2, n))):
        f.line(24, zero, 238, zero, "h")
        for n in range(1, 17):
            f.dot(X(n), zero - val(n), "a" if zero < 100 else "b", 2.8)
    f.line(24, 84, X(16), 84 - 68, "l")
    for n in (1, 2, 4, 8, 16):
        f.text(X(n), 101, str(n), size=11)
    f.text(24, 130, "size at 2", "start", 12); f.text(24, 24, "a power of the usual size", "start", 12)


# ---------------------------------------------------------------- when an approximate root becomes a root
page("dev.nt.padic.hensel.what-will-last")

with Fig("stem", 262) as f:
    lives, x, y = 1, 128, 236
    f.dot(x, y, "a", 3.4); f.text(x + 12, y + 4, "1", "start", 13); f.text(16, y + 4, "mod 8", "start", 11)
    for n in range(4, 9):
        m, up = 2 ** n, y - 42
        pair = [lives, lives + m // 2]
        assert all((r * r - 17) % m == 0 for r in pair)
        good = [r for r in pair if (r * r - 17) % (2 * m) == 0]
        assert len(good) == 1
        for i, r in enumerate(pair):
            to = x + (-26 if i == 0 else 26)
            f.line(x, y, to, up, "l" if r in good else "h")
            if r in good:
                f.dot(to, up, "a", 3.4); nxt = to
            else:
                f.line(to - 3.5, up - 3.5, to + 3.5, up + 3.5, "l"); f.line(to - 3.5, up + 3.5, to + 3.5, up - 3.5, "l")
            f.text(to + (-10 if i == 0 else 10), up + 4, str(r), "end" if i == 0 else "start", 13)
        f.text(16, up + 4, f"mod {m}", "start", 11)
        lives, x, y = good[0], nxt, up


# ---------------------------------------------------------------- when z^2 = ax^2 + by^2 has only the solution zero
page("dev.nt.quadratic.formulas.every-second-number")


def symbol(a, b, p):
    """(a, b)_p for integers other than 0, by the formulas."""
    i, j = exponent(p, a), exponent(p, b)
    u, w = a // p ** i, b // p ** j
    if p == 2:
        e, o = (lambda n: n % 4 != 1), (lambda n: n % 8 not in (1, 7))
        return (-1) ** (e(u) * e(w) + i * o(w) + j * o(u))
    square = lambda n: 1 if pow(n % p, (p - 1) // 2, p) == 1 else -1
    return (-1) ** (i * j * (p - 1) // 2) * square(u) ** j * square(w) ** i


with Fig("tables", 328) as f:
    for p, top, side, classes in ((3, 22, 21, (1, -1, 3, -3)), (2, 136, 23, (1, 5, -1, -5, 2, 10, -2, -10))):
        left = 48
        for i, a in enumerate(classes):
            f.text(left + side * i + side / 2, top - 5, str(a).replace("-", "−"), size=11)
            f.text(left - 8, top + side * i + side / 2 + 4, str(a).replace("-", "−"), "end", 11)
            assert sum(symbol(a, b, p) == -1 for b in classes) in ((0,) if i == 0 else (len(classes) // 2,))
            for j, b in enumerate(classes):
                x, y = left + side * j + 1, top + side * i + 1
                f.raw(f'<rect x="{x}" y="{y}" width="{side - 2}" height="{side - 2}" rx="2" class="{"a" if symbol(a, b, p) == -1 else "wash"}"/>')


# ---------------------------------------------------------------- can such an equation fail at just one place
page("dev.nt.quadratic.product.never-alone")

with Fig("board", 214) as f:
    places = ("∞", 2, 3, 5, 7)
    for j, v in enumerate(places):
        f.text(104 + 32 * j, 16, str(v), size=13)
    for i, (a, b) in enumerate(((-1, -1), (-1, 3), (5, 3), (-7, 3), (-1, -3), (3, 7), (5, 7), (2, 7))):
        y = 38 + 23 * i
        f.text(66, y + 4, f"{a}, {b}".replace("-", "−"), "end", 12)
        f.line(88, y, 248, y, "h")
        dots = 0
        for j, v in enumerate(places):
            if (a < 0 and b < 0) if v == "∞" else symbol(a, b, v) == -1:
                f.dot(104 + 32 * j, y, "a", 4.6); dots += 1
        assert dots % 2 == 0

# ---------------------------------------------------------------- is a solution at every place enough
page("dev.nt.quadratic.ternary.down-and-up")

with Fig("stairs", 226) as f:
    pairs, steps = [(46, 59), (46, 6), (6, 3), (6, 1)], [(20, 46, 59, 6), (12, 6, 46, 3), (3, 6, 3, 1)]
    for i, (a, b) in enumerate(pairs):
        x, y = 8 + 38 * i, 26 + 58 * i
        f.line(x, y + 9, x + 104, y + 9, "l")
        f.text(x + 4, y, f"_z_² = {a}_x_² + {'' if b == 1 else b}_y_²", "start", 13)
        if i < 3:
            t, n, m, c = steps[i]
            assert t * t - n == m * c
            f.line(x + 104, y + 9, x + 104, y + 40, "h")
            f.text(x + 110 if i < 2 else x + 98, y + 30, f"{t}² − {n} = {m} · {c}", "start" if i < 2 else "end", 11)

# ---------------------------------------------------------------- what changes with four unknowns
page("dev.nt.quadratic.hasse-minkowski.one-new-prime")

with Fig("places", 118) as f:
    t, places = 10, ("∞", 2, 3, 7, 5)
    X = lambda j: 34 + 42 * j + (20 if j == 4 else 0)
    for j, v in enumerate(places):
        f.text(X(j), 16, str(v), size=13)
    for y, label, (a, b) in ((48, "_x_² + _y_² = 10_s_²", (1, 1)), (98, "3_z_² + 7_w_² = 10_s_²", (3, 7))):
        assert all(symbol(a * t, b * t, v) == 1 for v in places[1:])
        f.text(18, y - 12, label, "start", 12)
        f.line(18, y, 240, y, "h")
        for j in range(4):
            f.dot(X(j), y, "a", 4.6)
        f.raw(f'<circle class="x" cx="{X(4)}" cy="{y}" r="5"/>')

# ---------------------------------------------------------------- where the principle fails
page("dev.nt.places.quartic.one-sign-too-many")

with Fig("signs", 62) as f:
    for j, v in enumerate(("∞", 2, 3, 5, 7, 11, 13, 17, 19)):
        x = 16 + 25 * j
        # every solution at 17 has a remainder y that is not a square; elsewhere 17 is a square or y a unit
        minus = v == 17
        if minus:
            assert all(symbol(y, 17, 17) == -1 for y in range(1, 17) if pow(2 * y * y, 4, 17) == 1)
        f.text(x, 18, str(v), size=13)
        f.raw(f'<rect x="{x - 8}" y="30" width="16" height="16" rx="2" class="{"a" if minus else "wash"}"/>')
    f.text(243, 42, "…", size=13)
