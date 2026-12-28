"""Draw the figures of the readings on finite abelian groups. Positions are computed from the numbers they show.

    python3 tools/reading_figures_abelian.py
"""
import itertools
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

# ---------------------------------------------------------------- subgroups of the lattice
folder("dev.grp.abelian.lattices.one-point-in-three")


def patch(f, x, y, step, cols, rows, green, small=1.3, big=3.2, low=0, left=0):
    """Points with whole coordinates; the point (left, low) is at x, y, and the second coordinate goes up."""
    for i in range(cols):
        for j in range(rows):
            g = green(i + left, j + low)
            f.dot(x + step * i, y - step * j, "a" if g else "h", big if g else small)


def halves(e, d, a):
    return lambda x, y: y % d == 0 and (x - a * (y // d)) % e == 0


def triples(n):
    return [(e, n // e, a) for e in range(1, n + 1) if n % e == 0 for a in range(e)]


assert [len(triples(n)) for n in range(1, 7)] == [1, 3, 4, 7, 6, 12]
with Fig("halves", 84) as f:
    for k, t in enumerate(((2, 1, 0), (1, 2, 0), (2, 1, 1))):
        patch(f, 14 + 88 * k, 72, 13, 5, 5, halves(*t))
with Fig("seven", 236) as f:
    for k, t in enumerate(triples(4)):
        row, col = (0, k) if k < 3 else (1, k - 3)
        patch(f, (14 + 88 * col) if row == 0 else (8 + 66 * col), 78 if row == 0 else 200, 13 if row == 0 else 11, 5, 5, halves(*t), 1.2, 3)
with Fig("three-numbers", 168) as f:
    e, d, a = 3, 2, 1
    X, Y = (lambda x: 48 + 32 * x), (lambda y: 128 - 32 * y)
    f.path(f"M{X(-.3)} {Y(-.3)}H{X(e - .7)}V{Y(d - .7)}H{X(-.3)}Z", "wash")
    patch(f, X(-1), Y(-1), 32, 7, 5, halves(e, d, a), 1.8, 4.6, -1, -1)
    f.arrow(X(0), Y(0), X(e), Y(0), 0, cut=(7, 8))
    f.arrow(X(0), Y(0), X(a), Y(d), 0, cut=(7, 8))
    f.text(X(e) + 4, Y(0) + 21, "(_e_, 0)", size=14)
    f.text(X(a) + 6, Y(d) - 9, "(_a_, _d_)", size=14)

# ---------------------------------------------------------------- four friends
folder("dev.grp.abelian.matrix.four-friends")
with Fig("table", 148) as f:
    seats = [(74, 30), (182, 30), (182, 118), (74, 118)]
    for i in range(4):
        for j in range(i):
            f.line(*seats[i], *seats[j], "h")
    for x, y in seats:
        f.dot(x, y, "a", 7)
    for (x, y), m in zip(seats, "ABCD"):
        f.text(x + (-20 if x < 128 else 20), y + 6, f"_{m}_")

# ---------------------------------------------------------------- the subgroups turned over
folder("dev.grp.abelian.turned-over.the-same-from-behind")


def subgroups(m, n):
    out = []
    for d in (d for d in range(1, n + 1) if n % d == 0):
        for e in (e for e in range(1, m + 1) if m % e == 0):
            for a in range(e):
                if n // d * a % e == 0:
                    out.append(frozenset(((i * e + j * a) % m, j * d % n) for i in range(m // e) for j in range(n // d)))
    return out


def diagram(f, m, n, levels, gap, top, step):
    """Rows by order, the trivial subgroup at the bottom."""
    rows = [[h for h in subgroups(m, n) if len(h) == 2 ** k] for k in range(levels)]
    # Rows are ordered so that the lines cross little: a subgroup stands near those that it contains.
    at = {}
    for k, row in enumerate(rows):
        near = lambda h: sum(at[g][0] for g in rows[k - 1] if g < h) / max(1, sum(g < h for g in rows[k - 1])) if k else 0
        row = sorted(row, key=lambda h: (near(h), sorted(h)))
        links = [sum(g < h or h < g for r in rows for g in r) for h in row]
        if links.count(max(links)) == 1:  # the one with the most lines stands in the middle
            hub = row.pop(links.index(max(links)))
            row.insert(len(row) // 2, hub)
        for i, h in enumerate(row):
            at[h] = (128 + (i - (len(row) - 1) / 2) * gap, top + step * (levels - 1 - k))
    for low, high in zip(rows, rows[1:]):
        for g in low:
            for h in high:
                if g < h:
                    f.line(*at[g], *at[h], "h")
    for x, y in at.values():
        f.dot(x, y, "a", 4.6)
    return [len(r) for r in rows]


with Fig("fifteen", 196) as f:
    assert diagram(f, 4, 4, 5, 36, 14, 42) == [1, 3, 7, 3, 1]
with Fig("types", 160) as f:
    assert diagram(f, 4, 2, 4, 56, 14, 44) == [1, 3, 3, 1]

# ---------------------------------------------------------------- one over the number of automorphisms
folder("dev.grp.abelian.random.coin-table")
with Fig("bars", 214) as f:
    sub = "₀₁₂₃₄₅₆₇₈"
    groups = [((), 1), ((2,), 1), ((4,), 2), ((2, 2), 6), ((8,), 4), ((4, 2), 8), ((2, 2, 2), 168)]
    f.line(8, 142, 248, 142, "h")
    for i, (g, symmetries) in enumerate(groups):
        x, h = 25 + 34.5 * i, 112 / symmetries
        f.box(x - 11, 142 - h, 22, h, "a", min(3, h / 2))
        f.text(x, 134 - h, "1" if symmetries == 1 else f"1/{symmetries}", size=13)
        for j, n in enumerate(g or (1,)):
            f.text(x, 162 + 20 * j, ("× " if j else "") + f"_C_{sub[n]}" if g else "1", size=15)

# ---------------------------------------------------------------- the first two cuts
folder("dev.grp.abelian.polynomials.one-formula")


def cuts(shape, r):
    """What is left if r rows lose a box, with the exponents of p. A cut row counts each whole row above it."""
    out = {}
    for rows in itertools.combinations(range(len(shape)), r):
        rest = tuple(sorted((n - (i in rows) for i, n in enumerate(shape) if n > (i in rows)), reverse=True))
        out.setdefault(rest, []).append(sum(i not in rows for j in rows for i in range(j)))
    return out


with Fig("ways", 250) as f:
    def boxes_at(x, y, shape):
        for i, n in enumerate(shape):
            for k in range(n):
                f.box(x + 13 * (k - shape[0] / 2), y + 13 * i, 11, 11, "a", 2)
    name = {(0,): "1", (1,): "p", (2,): "p²", (0, 1): "1 + p"}
    first = cuts((3, 2, 1), 2)
    assert first == {(2, 1, 1): [0], (2, 2): [1], (3, 1): [2]}
    boxes_at(128, 8, (3, 2, 1))
    at = {(2, 1, 1): (44, 96), (2, 2): (128, 96), (3, 1): (212, 96)}
    end = {(1, 1): (82, 204), (2,): (178, 204)}
    for shape, (x, y) in at.items():
        boxes_at(x, y, shape)
        f.line(128 + (x - 128) * 0.24, 52, 128 + (x - 128) * 0.9, 90)
        f.text(128 + (x - 128) * 0.62 + (-13 if x < 128 else 13), 70, f"_{name[tuple(first[shape])]}_" if first[shape] != [0] else "1", size=14)
        for rest, k in cuts(shape, 2).items():
            u, v = end[rest]
            low = y + 13 * len(shape) + 4
            f.line(x + (u - x) * 0.08, low, u - (u - x) * 0.08, v - 6)
            s = {"1": "1", "p²": "_p_²", "1 + p": "1 + _p_"}[name[tuple(k)]]
            t, side = {(44, 82): (0.5, -24), (128, 82): (0.22, 12), (44, 178): (0.72, 13), (212, 178): (0.5, 12)}[x, u]
            f.text(x + (u - x) * t + side, low + (v - low) * t, s, size=14)
    for shape, (x, y) in end.items():
        boxes_at(x, y, shape)
