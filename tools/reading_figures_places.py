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
