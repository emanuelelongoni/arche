"""Draw the figures of the reading on the number 163. Positions are computed from the mathematics.

    python3 tools/reading_figures_class_one.py
"""
import math

import drill_figures as df

DEV = "dev.nt.class-one.nine.five-places"
FOLDER = df.HERE.parents[2] / "library/developments" / DEV / "figures"
Fig = df.Fig
DOTTED = ' stroke-dasharray="2 5"'


def turned():
    """The ring for d = 11 and the multiples of w = (1 + sqrt(-11)) / 2, with a cell of each."""
    w = complex(0.5, math.sqrt(11) / 2)
    unit, cx, cy = 25, 128, 118
    at = lambda z: (cx + unit * z.real, cy - unit * z.imag)
    cell = lambda f, a, b, k: f.path("M" + "L".join("{:.1f} {:.1f}".format(*at(z)) for z in (0j, a, a + b, b)) + "Z", k, ' fill="none"')
    inside = lambda x, y: 10 < x < 246 and 10 < y < 212
    with Fig("turned", 222) as f:
        for m in range(-9, 10):
            for n in range(-3, 4):
                x, y = at(m + n * w)
                if inside(x, y):
                    # m + nw = w(k + lw) with w^2 = w - 3 means m = -3l and n = k + l.
                    f.dot(x, y, "a" if m % 3 == 0 else "c", 5 if m % 3 == 0 else 3)
        cell(f, 1 + 0j, w, "l")
        cell(f, w, w * w, "h")


def couples():
    with Fig("couples", 218) as f:
        cx, cy, s = 128, 104, 66
        r = 92
        f.path(f"M{cx - r} {cy}H{cx + r}M{cx} {cy - r}V{cy + r}", "l")
        q = 84
        f.path(f"M{cx - q} {cy - q}L{cx + q} {cy + q}M{cx - q} {cy + q}L{cx + q} {cy - q}", "l", DOTTED)
        for a in (-1, 0, 1):
            for b in (-1, 0, 1):
                f.dot(cx + a * s, cy - b * s, "c" if a == b == 0 else "a" if a * b == 0 else "b")
        f.text(cx + s, cy + 24, "⅓", size=17)
        f.text(cx + 17, cy - s + 5, "_δ_/3", size=15, at="start")


def places():
    guests = [11, 19, 43, 67, 163]
    chairs = ["−32", "−96", "−960", "−5280", "−640320"]
    with Fig("places", 128) as f:
        for i, (p, g) in enumerate(zip(guests, chairs)):
            x = 26 + 51 * i
            f.dot(x, 34, "a", 6)
            f.text(x, 20, str(p), size=15)
            f.box(x - 15, 62, 30, 26, "wash", 6)
            f.text(x, 108 if i % 2 == 0 else 122, g, size=13)


if __name__ == "__main__":
    df.HERE = FOLDER
    turned()
    couples()
    places()
