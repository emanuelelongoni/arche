"""Draw the figures of the readings on the price of choosing. Every position that states something is computed.

    python3 tools/reading_figures_choice.py
"""
import math

import drill_figures as df
from reading_figures_pieces import reading

Fig, n1 = df.Fig, df.n1
turn = lambda x, y, r, k, n, t0=-90: (x + r * math.cos(math.radians(t0 + 360 * k / n)), y + r * math.sin(math.radians(t0 + 360 * k / n)))


# ---------------------------------------------------------------- If one can choose from every pair, can one choose from every three or four?
reading("dev.set.choice.fair-rule.rock-paper-scissors")

def votes(f, at, won, taken=None, r=5, cut=9):
    """An arrow for each pair, from the thing that is left to the one that is taken."""
    for a, b in won:
        f.arrow(*at[b], *at[a], cut=(cut, cut), head=4)
    for i, p in enumerate(at):
        f.dot(*p, "a" if i == taken else "b", r)

CIRCLE = [(0, 1), (1, 2), (2, 0)]
with Fig("types", 236) as f:
    kinds = {"3, 2, 1, 0": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], "3, 1, 1, 1": [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)], "2, 2, 2, 0": [(1, 2), (2, 3), (3, 1), (1, 0), (2, 0), (3, 0)], "2, 2, 1, 1": [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]}
    for k, (name, won) in enumerate(kinds.items()):
        x, y = 66 + 124 * (k % 2), 46 + 118 * (k // 2)
        c = [sum(a == i for a, _ in won) for i in range(4)]
        assert sorted(c, reverse=True) == [int(v) for v in name.split(", ")]
        most = [i for i in range(4) if c[i] == max(c)]
        taken = most[0] if len(most) == 1 else next(a for a, b in won if {a, b} == set(most)) if len(most) == 2 else next(i for i in range(4) if i not in most)
        at = [(x - 32, y - 30), (x + 32, y - 30), (x + 32, y + 30), (x - 32, y + 30)] if k in (0, 3) else [(x, y + 4)] + [turn(x, y + 4, 41, i, 3) for i in range(3)]
        votes(f, at, won, taken)
        f.text(x, y + 58, name, size=14)

with Fig("table", 170) as f:
    f.raw('<circle cx="128" cy="92" r="34" style="fill:var(--moss-soft)"/>')
    at = [turn(128, 92, 62, i, 3) for i in range(3)]
    votes(f, at, CIRCLE, r=6, cut=13)
    f.text(at[0][0], at[0][1] - 13, "rock"); f.text(at[1][0] + 6, at[1][1] + 25, "scissors"); f.text(at[2][0] - 6, at[2][1] + 25, "paper")

with Fig("two", 150) as f:
    for x, t0 in ((66, 0), (190, 180)):
        f.raw(f'<circle cx="{x}" cy="76" r="24" style="fill:var(--moss-soft)"/>')
        votes(f, [turn(x, 76, 44, i, 3, t0 + 60) for i in range(3)], CIRCLE, r=5, cut=11)
    f.arrow(152, 76, 106, 76, cut=(0, 0), head=5)


# ---------------------------------------------------------------- If one can always take one more step, can one walk for ever?
reading("dev.set.choice.dependent.town-without-dead-ends")

with Fig("lanes", 226) as f:
    a = (128, 24)
    for n in range(1, 6):
        x = 26 + 42 * (n - 1)
        pts = [a] + [(x, 62 + 34 * k) for k in range(n)]
        for p, q in zip(pts, pts[1:]):
            f.arrow(*p, *q, cut=(8, 8), head=3.6)
        for p in pts[1:]:
            f.dot(*p, "b", 4)
    f.dot(*a, "a", 5.5); f.text(a[0], a[1] - 11, "_a_")
    f.text(234, 66, "…")

with Fig("town", 236) as f:
    sets = ["ab", "c", "de"]
    rows = [[""]]
    for s in sets:
        rows.append([w + x for w in rows[-1] for x in s])
    at = {}
    for k, r in enumerate(rows):
        for j, w in enumerate(r):
            at[w] = (128 + 232 * ((j + .5) / len(r) - .5), 22 + 62 * k)
    way = ["", "b", "bc", "bcd"]
    for w in at:
        if w:
            on = w in way
            (x, y), (u, v) = at[w[:-1]], at[w]
            if on: f.path(f"M{n1(x)} {n1(y + 9)}L{n1(u)} {n1(v - 18)}", "l", ' style="stroke-width:3.4;stroke:var(--canopy)"')
            else: f.line(x, y + 9, u, v - 18)
    for w, (x, y) in at.items():
        f.text(x, y + 4, "(" + ", ".join(f"_{c}_" for c in w) + ")", size=15)
    f.text(128, 230, "⋮")


# ---------------------------------------------------------------- How does one go on after infinitely many steps?
reading("dev.set.choice.climb.four-numbers-at-most")

def row(f, x0, x1, y, names, k="b"):
    """The first elements of an endless row, which comes nearer and nearer to x1."""
    for i in range(40):
        x = x1 - (x1 - x0) * .74 ** i
        f.dot(x, y, k, max(.7, 5 * .88 ** i))
        if i < len(names): f.text(x, y + 24, names[i])

with Fig("past", 72) as f:
    row(f, 14, 118, 28, ["0", "2", "4"]); row(f, 138, 242, 28, ["1", "3", "5"], "a")
    f.path("M122 12V46", "h")

with Fig("parallel", 128) as f:
    X = [18 + 27 * i for i in range(8)]
    f.raw(f'<rect x="4" y="14" width="{X[4] - 4 + 13}" height="96" rx="14" style="fill:var(--moss-soft)"/>')
    for y, n, name in ((40, 5, "_B_"), (84, 8, "_A_")):
        f.line(X[0], y, X[n - 1], y)
        for i in range(n): f.dot(X[i], y, "b", 5)
        f.text(X[n - 1] + 20, y + 5, name)
    f.text(X[2], 67, "_C_")


# ---------------------------------------------------------------- In how many forms does choice appear?
reading("dev.set.choice.one-function.two-heaps")

with Fig("up", 200) as f:
    P = {"a": (128, 182), "b": (66, 138), "c": (128, 138), "d": (196, 130), "e": (44, 84), "g": (104, 90), "h": (176, 78), "i": (232, 72), "j": (80, 34), "k": (150, 24)}
    up = ["ab", "ac", "ad", "be", "bg", "cg", "ch", "dh", "di", "ej", "gj", "hk"]
    climb = ["a", "c", "h", "k"]
    for x, y in up:
        on = x in climb and y in climb
        (p, q), (u, v) = P[x], P[y]
        if on: f.path(f"M{p} {q}L{u} {v}", "l", ' style="stroke-width:3.4;stroke:var(--canopy)"')
        else: f.line(p, q, u, v, "h")
    for w, p in P.items(): f.dot(*p, "a" if w in climb else "b", 5.5 if w in climb else 4.4)
    f.text(P["a"][0] + 24, P["a"][1] + 5, "_c_(_P_)")

with Fig("circle", 236) as f:
    names = ["choice", "Zorn", "comparing", "well-ordering"]
    at = [(128, 24), (214, 112), (128, 204), (54, 112)]
    for (x, y), t in zip(at, names): f.text(x, y + 5, t, size=16)
    c, r = (128, 112), 80
    for t0, t1, star in ((-62, -14, ""), (14, 62, ""), (118, 166, "∗"), (194, 242, "")):
        p = [(c[0] + r * math.cos(math.radians(t)), c[1] + r * 1.02 * math.sin(math.radians(t))) for t in (t0, t1)]
        f.arrow(*p[0], *p[1], bend=-12, cut=(0, 0), head=4.6)
        if star:
            t = math.radians((t0 + t1) / 2); f.text(c[0] + (r + 26) * math.cos(t), c[1] + (r + 26) * math.sin(t) + 6, star, size=20)


# ---------------------------------------------------------------- Which theorems of other fields are choice in disguise?
reading("dev.set.choice.spanning-tree.railway")

with Fig("hidden", 120) as f:
    X = [18 + 24.5 * i for i in range(10)]
    way = [0, 3, 1, 5, 8]
    for i, x in enumerate(X):
        f.dot(x, 66, "a" if i in way else "b", 5.4 if i in way else 4.2)
    for a, b in zip(way, way[1:]):
        f.arrow(X[a], 66, X[b], 66, bend=-.95 * abs(b - a) * 16 if b > a else -34, cut=(9, 9))
    f.text(X[0], 92, "_s_₀"); f.text(X[1], 92, "_s_₁"); f.text(X[2], 92, "_s_₂"); f.text(252, 70, "…")


# ---------------------------------------------------------------- What does choice make that nobody can show?
reading("dev.set.choice.socks-of-numbers.which-is-the-left-sock")

with Fig("first", 96) as f:
    U = lambda x: 20 + 108 * x
    r = .31
    f.line(10, 46, 248, 46)
    for k in range(3): f.line(U(k), 41, U(k), 51, "h"); f.text(U(k), 88, str(k))
    for k in range(2):
        f.dot(U(k + r), 46, "a", 5.5); f.dot(U(k + 1 - r), 46, "b", 5.5)
    f.text(U(r), 30, "_r_"); f.text(U(1 - r), 30, "1 − _r_")

with Fig("over", 140) as f:
    import random
    random.seed(7)
    x0, w = 24, 200
    gaps = sorted(random.uniform(0, 1) for _ in range(9))
    def strip(x, y, flip, k):
        f.raw(f'<rect x="{n1(x)}" y="{y}" width="{w}" height="30" style="fill:var(--{k})"/>')
        for g in gaps:
            g = 1 - g if flip else g
            f.raw(f'<rect x="{n1(x + w * g - 2.4)}" y="{y}" width="4.8" height="30" style="fill:var(--air)"/>')
    assert 9 * 4.8 / w < .25
    strip(x0, 18, False, "moss-soft"); strip(x0 + 13, 62, True, "canopy")
    f.line(x0, 112, x0 + w, 112); f.line(x0, 107, x0, 117); f.line(x0 + w, 107, x0 + w, 117); f.text(x0 + w / 2, 134, "_I_")
    f.text(x0 - 13, 38, "_A_"); f.text(x0 - 9, 82, "−_A_")


# ---------------------------------------------------------------- Can the past tell what happens now, if there is no law at all?
reading("dev.set.choice.prediction.lamp-without-a-law")

with Fig("gaps", 62) as f:
    f.line(6, 30, 250, 30)
    for a, b in ((16, 104), (104, 172)):
        for i in range(30): f.dot(b - (b - a) * .68 ** i, 30, "a", max(.6, 4.8 * .86 ** i))
    for x in (172, 226): f.dot(x, 30, "a", 4.8)
