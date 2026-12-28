"""Draw the figures of the readings on finite abelian groups. Positions are computed from the numbers they show.

    python3 tools/reading_figures_abelian.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def oval(f, x, y, r, s, k="h"):
    f.path(f"M{x - r} {y}a{r} {s} 0 1 0 {2 * r} 0a{r} {s} 0 1 0 {-2 * r} 0", k)


def around(x, y, r, part):
    """The place at this part of a whole turn, from the top and clockwise."""
    a = 2 * math.pi * part
    return x + r * math.sin(a), y - r * math.cos(a)


def powers(a, n):
    out = [1]
    while (x := out[-1] * a % n) != 1:
        out.append(x)
    return out


# ---------------------------------------------------------------- a hundred factors
folder("dev.grp.abelian.exponent.hundred-factors")
three = powers(3, 1000)
assert len(three) == 100 and three[20] == 401 and three[50] == 249
with Fig("hundred", 226) as f:
    for k in range(100):
        f.dot(*around(128, 112, 80, k / 100), "b" if k in (20, 50) else "a" if k == 0 else "h", 5 if k in (0, 20, 50) else 1.7)
    f.text(128, 20, "001")
    f.text(214, 80, "401", "start")
    f.text(128, 218, "249")
    f.text(128, 54, "3⁰", size=14)
    f.text(186, 96, "3²⁰", "end", 14)
    f.text(128, 180, "3⁵⁰", size=14)

with Fig("columns", 272) as f:
    def columns(x, base, heights, kept):
        f.line(x - 38, base, x + 38, base, "h")
        for i, (p, h) in enumerate(heights):
            at = x - 16 + 32 * i
            for k in range(h):
                f.box(at - 10, base - 3 - 17 * (k + 1), 20, 15, "a" if (p in kept) else "wash", 3)
            f.text(at, base + 17, str(p), size=14)
    assert 2 ** 2 * 3 == 12 and 2 ** 3 == 8 and 2 ** 3 * 3 == 24
    columns(66, 82, ((2, 2), (3, 1)), (3,))
    columns(190, 82, ((2, 3), (3, 0)), (2,))
    columns(128, 226, ((2, 3), (3, 1)), (2, 3))
    f.text(66, 122, "12")
    f.text(190, 122, "8")
    f.text(128, 266, "24")

# ---------------------------------------------------------------- a bad partner
folder("dev.grp.abelian.splitting.a-bad-partner")
u, v = powers(3, 16), powers(5, 16)
assert u == [1, 3, 9, 11] and v == [1, 5, 9, 13] and set(u) & set(v) == {1, 9}
assert sorted(u + [-x % 16 for x in u]) == list(range(1, 16, 2))
with Fig("rings", 200) as f:
    def ring(x, y, names, k, r, s, gap=15):
        for i, m in enumerate(names):
            a, b = [(x - r, y), (x, y - s), (x + r, y), (x, y + s)][i]
            f.dot(a, b, k)
            f.text(*[(a - gap, b + 5), (a, b - 10), (a + gap, b + 5), (a, b + 20)][i], str(m), size=14)
    for y, names, k in ((44, u, "a"), (146, [-x % 16 for x in u], "b")):
        oval(f, 58, y, 26, 22)
        ring(58, y, names, k, 26, 22)
    oval(f, 194, 96, 34, 64)
    oval(f, 194, 96, 34, 24)
    ring(194, 96, u, "a", 34, 64)
    for y, m in ((72, v[1]), (120, v[3])):
        f.dot(194, y, "b")
        f.text(194, y + (20 if y < 96 else -9), str(m), size=14)

# ---------------------------------------------------------------- counting solutions
def boxes(f, x, y, rows, w=26, inside=None):
    """Rows of boxes. Those of `inside` are dark."""
    for i, r in enumerate(rows):
        for k in range(r):
            dark = inside is None or (i < len(inside) and k < inside[i])
            f.box(x + k * w, y + i * w, w - 3, w - 3, "a" if dark else "wash", 3)


def partitions(n, top=None):
    top = n if top is None else top
    return [[]] if n == 0 else [[k] + rest for k in range(min(n, top), 0, -1) for rest in partitions(n - k, k)]


folder("dev.grp.abelian.two-lists.counting-solutions")
with Fig("boxes", 142) as f:
    boxes(f, 90, 8, (3, 2, 1), 30)
    for i, m in enumerate((8, 4, 2)):
        f.text(72, 28 + 30 * i, str(m), "end")
    for k, h in enumerate((3, 2, 1)):
        f.text(103.5 + 30 * k, 124, str(h))
assert len(partitions(4)) == 5 and len(partitions(6)) == 11
with Fig("five", 158) as f:
    for (x, y), rows in zip(((10, 12), (110, 12), (194, 12), (50, 84), (166, 84)), partitions(4)):
        boxes(f, x, y, rows, 19)

# ---------------------------------------------------------------- boxes in boxes
folder("dev.grp.abelian.inside.boxes-in-boxes")
with Fig("no-and-yes", 112) as f:
    for x, inner in ((16, (2, 2, 2)), (146, (3, 2, 1))):
        for i, r in enumerate((3, 3, 1)):
            for k in range(r):
                f.box(x + 32 * k, 8 + 32 * i, 29, 29, "c", 4)
        for i, r in enumerate(inner):
            for k in range(r):
                f.box(x + 6 + 32 * k, 14 + 32 * i, 17, 17, "a" if k < (3, 3, 1)[i] else "b", 3)
