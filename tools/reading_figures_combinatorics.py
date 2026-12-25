"""Draw the figures of the readings on combinatorics. Positions that state something are computed.

    python3 tools/reading_figures_combinatorics.py
"""
import itertools as it

import drill_figures as df

ROOT = df.HERE.parents[2] / "library/developments"
Fig, n1, KIND = df.Fig, df.n1, df.KIND


def page(reading):
    """The figures drawn after this belong to this reading."""
    df.HERE = ROOT / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- when have two collections the same number of elements
page("dev.comb.tally.rules.same-number")

# A tournament with six players. Every game (a joint) carries the number of its loser.
GAMES = [(1, 2, 2), (3, 4, 3), (5, 6, 6), (1, 4, 1), (4, 5, 5)]
with Fig("bracket", 176) as f:
    at = {p: (24 + 41.6 * (p - 1), 146) for p in range(1, 7)}
    for p, (x, y) in at.items():
        f.text(x, y + 19, str(p))
    level = {0: 108, 1: 108, 2: 108, 3: 66, 4: 24}
    joints, out = [], set()
    for i, (p, q, loser) in enumerate(GAMES):
        assert not {p, q} & out
        out.add(loser)
        (x, y), (u, v), h = at[p], at[q], level[i]
        f.path(f"M{n1(x)} {n1(y)}V{h}H{n1(u)}V{n1(v)}")
        joints.append(((x + u) / 2, h, loser))
        at[p] = at[q] = ((x + u) / 2, h)
    assert len(out) == len(GAMES) == 5
    for x, y, loser in joints:
        f.dot(x, y, "c", 11); f.text(x, y + 5, str(loser))

# Two counts of three things.
with Fig("counts", 152) as f:
    xs = (56, 128, 200)
    other = (3, 1, 2)
    for i, x in enumerate(xs):
        f.text(x, 16, str(i + 1)); f.text(x, 148, str(i + 1))
        f.arrow(x, 22, x, 76, cut=(2, 11))
        f.arrow(x, 132, xs[other[i] - 1], 76, cut=(3, 11))
    for i, x in enumerate(xs):
        f.dot(x, 76, KIND[i], 6)

# The whole numbers and the numbers from 1 on, matched twice.
with Fig("shift", 196) as f:
    X = lambda n: 22 + 40 * n
    for top, step in ((26, 0), (124, 1)):
        low = top + 44
        for n in range(6):
            f.dot(X(n), top, "c" if step == 0 and n == 0 else "a"); f.text(X(n), top - 11, str(n), size=12)
            if n:
                f.dot(X(n), low, "b"); f.text(X(n), low + 20, str(n), size=12)
            if (n or step) and n + step < 6:
                f.arrow(X(n), top, X(n + step), low)
        f.text(246, top + 4, "…"); f.text(246, low + 4, "…")

# One step of the proof: exchange, then take away.
with Fig("exchange", 222) as f:
    X = lambda n: 60 + 45 * (n - 1)
    first = {1: 2, 2: 1, 3: 3}
    t = {3: 4, 4: 3}
    second = {i: t.get(p, p) for i, p in first.items()}
    third = {i: p for i, p in second.items() if i < 3}
    for k, (g, m, n) in enumerate(((first, 3, 4), (second, 3, 4), (third, 2, 3))):
        top, low = 20 + 76 * k, 58 + 76 * k
        assert len(set(g.values())) == m and all(1 <= p <= n for p in g.values())
        for p in range(1, n + 1):
            f.box(X(p) - 11, low - 9, 22, 18, "wash", r=6); f.text(X(p), low + 5, str(p), size=12)
        for i, p in g.items():
            f.arrow(X(i), top, X(p), low - 8, cut=(9, 3)); f.dot(X(i), top, "a"); f.text(X(i) - 12, top + 1, str(i), size=12)

# The fibres of a map from six things to four values.
with Fig("fibres", 134) as f:
    for i, size in enumerate((3, 1, 0, 2)):
        x = 38 + 60 * i
        f.box(x - 17, 6, 34, 80, "wash", r=16)
        for j in range(size):
            f.dot(x, 72 - 25 * j, "a", 5)
        f.dot(x, 110, "b", 5); f.text(x, 131, f"_{'pqrs'[i]}_")
    f.path("M14 110H242", "h")

# The numbers from 0 to 35, each at its remainders by 4 (rows) and by 9 (columns).
with Fig("thirtysix", 142) as f:
    w, h, x0, y0 = 24, 24, 38, 38
    f.text(x0 + 4.5 * w, 12, "remainder by 9", size=11.5); f.text(12, y0 + 2 * h + 4, "by 4", size=11.5)
    seen = {(n % 4, n % 9): n for n in range(36)}
    assert len(seen) == 36
    for c in range(9):
        f.text(x0 + (c + .5) * w, 30, str(c), size=11)
    for r in range(4):
        f.text(31, y0 + (r + .5) * h + 4, str(r), size=11)
    f.box(x0, y0, 9 * w, 4 * h, "wash", r=6)
    for (r, c), n in seen.items():
        f.text(x0 + (c + .5) * w, y0 + (r + .5) * h + 5, str(n), size=13)

# ---------------------------------------------------------------- in how many ways can one choose
page("dev.comb.tally.multinomial.how-many-choices")

# The four kinds of choice for two letters: words on the left, selections on the right.
with Fig("four", 214) as f:
    words = ["aa", "ab", "ba", "bb"]
    sel = {frozenset("a"): "2 × _a_", frozenset("ab"): "_a_ and _b_", frozenset("b"): "2 × _b_"}
    f.text(62, 14, "ordered", size=12); f.text(196, 14, "forgotten", size=12)
    f.text(128, 40, "with repetition", size=11.5)
    Y = {w: 62 + 24 * i for i, w in enumerate(words)}
    Z = {s: 62 + 36 * i for i, s in enumerate(sel)}
    for w in words:
        f.text(62, Y[w] + 5, f"_{w}_"); f.line(78, Y[w], 158, Z[frozenset(w)], "l")
    for s, name in sel.items():
        f.text(196, Z[s] + 5, name)
    f.line(14, 154, 242, 154, "h")
    f.text(128, 172, "without", size=11.5)
    for i, w in enumerate([w for w in words if len(set(w)) == 2]):
        f.text(62, 186 + 24 * i, f"_{w}_"); f.line(78, 181 + 24 * i, 158, 193, "l")
    f.text(196, 198, "{_a_, _b_}")

# The subsets of {a, b, c} as words of zeros and ones.
with Fig("bits", 150) as f:
    for i, w in enumerate(it.product((0, 1), repeat=3)):
        x, y = 20 + 128 * (i // 4), 16 + 36 * (i % 4)
        f.text(x + 14, y + 5, "".join(map(str, w)))
        for j, b in enumerate(w):
            f.dot(x + 48 + 19 * j, y, "a" if b else "c", 5)

# Forgetting in steps, for three letters A, two letters P and one Y.
named = [p for p in set(it.permutations(["A1", "A2", "A3", "P1", "P2", "Y1"]))]
word = {p: "".join(s[0] for s in p) for p in named}
places = {w: tuple(i for i, s in enumerate(w) if s == "A") for w in word.values()}
fibre = lambda values: {list(values).count(v) for v in set(values)}
assert len(named) == 720 and len(places) == 60 and len(set(places.values())) == 20
assert fibre(word.values()) == {12} and fibre(places.values()) == {3}
with Fig("tower", 228) as f:
    floors = [(720, "with names", "P₂A₁P₁A₃YA₂"), (60, "words", "PAPAYA"), (20, "places of A", "− A − A − A")]
    steps = [(12, "forget names"), (3, "forget P and Y")]
    for i, (n, name, example) in enumerate(floors):
        y = 24 + 86 * i
        f.box(92, y - 18, 150, 40, "wash", r=12)
        f.text(167, y + 7, example, size=15); f.text(48, y, str(n), size=17); f.text(48, y + 17, name, size=11.5)
        if i:
            m, what = steps[i - 1]
            assert floors[i - 1][0] == m * n
            f.arrow(167, y - 62, 167, y - 18, cut=(3, 3))
            f.text(176, y - 36, what, "start", 11.5); f.text(156, y - 36, f"{m} : 1", "end", 12)

# The three selections of two from two, as rows of two stars and one bar.
with Fig("bars", 104) as f:
    for i in range(3):
        y = 18 + 34 * i
        for j in range(3):
            x = 34 + 30 * j
            if j == i:
                f.line(x, y - 11, x, y + 11)
            else:
                f.dot(x, y, "a" if j < i else "b", 5.5)
        f.text(140, y + 5, ("0 × _a_, 2 × _b_", "1 × _a_, 1 × _b_", "2 × _a_, 0 × _b_")[i], "start")

# ---------------------------------------------------------------- what does one learn by counting the same thing twice
page("dev.comb.tally.double-count.two-ways")


def grid(f, x0, y0, w, h, rows, cols):
    for r in range(rows + 1):
        f.line(x0, y0 + r * h, x0 + cols * w, y0 + r * h, "h")
    for c in range(cols + 1):
        f.line(x0 + c * w, y0, x0 + c * w, y0 + rows * h, "h")


# Who danced with whom: the sums of the rows and of the columns.
with Fig("corner", 158) as f:
    marks = {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (2, 2)}
    w, h, x0, y0 = 42, 34, 44, 14
    grid(f, x0, y0, w, h, 3, 3)
    for r, c in marks:
        f.dot(x0 + (c + .5) * w, y0 + (r + .5) * h, "a", 6)
    for i in range(3):
        f.text(x0 + 3 * w + 24, y0 + (i + .5) * h + 5, str(sum(r == i for r, c in marks)))
        f.text(x0 + (i + .5) * w, y0 + 3 * h + 24, str(sum(c == i for r, c in marks)))
    f.text(x0 + 3 * w + 24, y0 + 3 * h + 24, str(len(marks)), size=18)

# A round table: friends outside, cards inside, all wrong. How many are right after each turn?
import math

with Fig("round", 236) as f:
    names, cards = "ABCDEF", "CEAFBD"
    n = len(names)
    right = [sum(cards[(i - t) % n] == names[i] for i in range(n)) for t in range(n)]
    assert right[0] == 0 and sum(right) == n and max(right) >= 2
    at = lambda i, r: (128 + r * math.sin(2 * math.pi * i / n), 92 - r * math.cos(2 * math.pi * i / n))
    f.raw('<circle class="wash" cx="128" cy="92" r="58"/>')
    for i in range(n):
        x, y = at(i, 78); f.text(x, y + 5, names[i], size=16)
        x, y = at(i, 42); f.text(x, y + 5, f"_{cards[i]}_", size=14)
    for t, k in enumerate(right):
        x = 38 + 36 * t
        f.text(x, 234, str(t), size=12)
        for j in range(k):
            f.dot(x, 212 - 13 * j, "a", 4.6)
    f.path("M20 220H236", "h")

# Groups of two from four people, two with a hat (dark), sorted by the number of hats.
with Fig("hats", 150) as f:
    groups = list(it.combinations(range(4), 2))
    for k in range(3):
        row = [g for g in groups if sum(p < 2 for p in g) == k]
        y = 22 + 48 * k
        for j, g in enumerate(row):
            x = 26 + 50 * j
            f.box(x - 14, y - 14, 42, 28, "wash", r=12)
            for q, p in enumerate(g):
                f.dot(x - 2 + 18 * q, y, "a" if p < 2 else "c", 5.4)
                f.text(x - 2 + 18 * q, y + 27, "PQRS"[p], size=11)
        f.text(240, y + 5, str(len(row)))

# The infinite table with 1 on the diagonal and -1 beside it.
with Fig("diagonal", 176) as f:
    a = lambda r, c: 1 if r == c else -1 if c == r + 1 else 0
    for r in range(4):
        for c in range(5):
            v = a(r, c)
            f.text(28 + 32 * c, 26 + 28 * r, str(v).replace("-", "−"), size=15 if v else 12)
        f.text(184, 26 + 28 * r, "…"); f.text(228, 26 + 28 * r, "0", size=16)
        assert sum(a(r, c) for c in range(9)) == 0
    f.line(204, 8, 204, 166, "h"); f.line(12, 134, 246, 134, "h")
    for c in range(5):
        f.text(28 + 32 * c, 158, str(sum(a(r, c) for r in range(9))), size=16)
    f.text(184, 158, "…"); f.text(92, 128, "…")

# ---------------------------------------------------------------- how does one count what overlaps
page("dev.comb.tally.exactly.what-overlaps")

# Three sets of two points, drawn as lines: a triangle and a star.
with Fig("lines", 128) as f:
    tri = [(20, 100), (100, 100), (60, 30)]
    for a, b in it.combinations(tri, 2):
        f.line(*a, *b)
    for p in tri:
        f.dot(*p, "a", 5.4)
    c, tips = (190, 76), [(190, 22), (150, 104), (230, 104)]
    for p in tips:
        f.line(*c, *p)
    for p in [c, *tips]:
        f.dot(*p, "a", 5.4)
    f.text(60, 126, "3"); f.text(190, 126, "4")

# How often each region of three circles is counted: after the sizes, and after the pairs.
with Fig("weights", 128) as f:
    for x0, count in ((64, lambda d: d), (192, lambda d: d - d * (d - 1) // 2)):
        at = lambda ang, r: (x0 + r * math.sin(ang), 62 - r * math.cos(ang))
        third = 2 * math.pi / 3
        for k in range(3):
            x, y = at(k * third, 20)
            f.raw(f'<circle class="l" fill="none" cx="{x:.1f}" cy="{y:.1f}" r="32"/>')
            x, y = at(k * third, 38); f.text(x, y + 5, str(count(1)))
            x, y = at((k + .5) * third, 22); f.text(x, y + 5, str(count(2)))
        f.text(x0, 67, str(count(3)), size=17)

# The subsets of {a, b, c}, each joined to its partner by the switch c.
with Fig("switch", 164) as f:
    for i, s in enumerate(["", "a", "b", "ab"]):
        y = 22 + 38 * i
        f.line(76, y, 172, y, "h")
        for x, t in ((68, s), (180, s + "c")):
            f.dot(x, y, "a" if len(t) % 2 == 0 else "c", 5.4)
        f.text(36, y + 5, f"_{s}_" if s else "∅"); f.text(212, y + 5, f"_{s}c_")

# The subsets of a set with four elements by size; the switch joins size j to size j + 1. Cut after size 2.
with Fig("cut", 206) as f:
    level = lambda j: 184 - 38 * j
    without = [s for j in range(4) for s in it.combinations("abd", j)]
    place = {}
    for j in range(5):
        row = [s for s in without if len(s) == j - 1], [s for s in without if len(s) == j]
        for k, s in enumerate(row[0]):
            place[s, True] = (34 + 30 * k, level(j))
        for k, s in enumerate(row[1]):
            place[s, False] = (148 + 30 * k, level(j))
        f.text(246, level(j) + 5, str(j), size=13)
    for s in without:
        if len(s) < 2:
            f.line(*place[s, False], *place[s, True], "h")
    cut = level(2) - 19
    f.path(f"M12 {cut}H232", "x")
    for (s, has), (x, y) in place.items():
        alone = len(s) == 2 and not has
        f.dot(x, y, "a" if alone else "c", 6 if alone else 4.6)
    assert sum(len(s) == 2 for s in without) == 3

# The chance that nobody has the own hat.
with Fig("settle", 170) as f:
    from math import factorial
    def D(n):
        return sum(all(p[i] != i for i in range(n)) for p in it.permutations(range(n)))
    chance = [D(n) / factorial(n) for n in range(1, 9)]
    X, Y = lambda n: 30 + 27 * (n - 1), lambda v: 136 - 230 * v
    f.path(f"M18 {Y(0):.1f}H236", "h")
    f.line(18, Y(math.exp(-1)), 236, Y(math.exp(-1)), "x")
    for n, v in enumerate(chance, 1):
        if n < 8:
            f.line(X(n), Y(v), X(n + 1), Y(chance[n]), "h")
    for n, v in enumerate(chance, 1):
        f.dot(X(n), Y(v), "a", 4.6); f.text(X(n), 160, str(n), size=12)

# ---------------------------------------------------------------- what happens to objects when their series are multiplied
page("dev.comb.genfun.operations.series-multiply")

# The 36 sums of the strange dice, and how often each sum occurs.
with Fig("strange", 296) as f:
    one, two = [1, 2, 2, 3, 3, 4], [1, 3, 4, 5, 6, 8]
    x0, y0, w, h = 50, 30, 30, 24
    grid(f, x0, y0, w, h, 6, 6)
    sums = [a + b for a in one for b in two]
    assert sorted(sums) == sorted(a + b for a in range(1, 7) for b in range(1, 7))
    for r, a in enumerate(one):
        f.text(x0 - 18, y0 + (r + .5) * h + 5, str(a), size=15)
        for c, b in enumerate(two):
            if a + b == 7:
                f.box(x0 + c * w, y0 + r * h, w, h, "wash", r=3)
            f.text(x0 + (c + .5) * w, y0 + (r + .5) * h + 4, str(a + b), size=12)
    for c, b in enumerate(two):
        f.text(x0 + (c + .5) * w, y0 - 10, str(b), size=15)
    for s in range(2, 13):
        x = 28 + 20 * (s - 2)
        for j in range(sums.count(s)):
            f.dot(x, 266 - 11 * j, "b" if s == 7 else "a", 4)
        f.text(x, 288, str(s), size=12)
    f.path("M16 273H240", "h")

# Two coins and the product of two short polynomials.
with Fig("four", 132) as f:
    x0, y0, w, h = 86, 34, 74, 42
    grid(f, x0, y0, w, h, 2, 2)
    X = lambda x, y, e, size=16: (f.text(x, y, "_X_", size=size), e > 1 and f.text(x + 10, y - 8, str(e), size=11))
    for r, a in enumerate((1, 2)):
        X(x0 - 28, y0 + (r + .5) * h + 6, a)
        for c, b in enumerate((1, 3)):
            X(x0 + (c + .5) * w - 3, y0 + (r + .5) * h + 6, a + b)
    for c, b in enumerate((1, 3)):
        X(x0 + (c + .5) * w - 3, y0 - 12, b)

# The rows of coins worth 4.
with Fig("rows", 178) as f:
    rows = [r for k in range(5) for r in it.product((1, 2), repeat=k) if sum(r) == 4]
    assert len(rows) == 5
    for i, r in enumerate(sorted(rows, key=lambda r: (len(r), r))):
        y, x = 22 + 34 * i, 56
        for c in r:
            rad = 9 if c == 1 else 14
            f.dot(x + 18 * c, y, "b" if c == 2 else "c", rad); f.text(x + 18 * c, y + 4, str(c), size=12)
            x += 36 * c

# ---------------------------------------------------------------- what does a recurrence know about its solutions
page("dev.comb.genfun.solutions.recurrence-knows")
PHI, PSI = (1 + math.sqrt(5)) / 2, (1 - math.sqrt(5)) / 2

# The error psi^n / sqrt 5 of the rounded powers.
with Fig("error", 184) as f:
    X, Y = lambda n: 24 + 21 * n, lambda v: 86 - 150 * v
    f.path(f"M12 {Y(0):.1f}H246", "h")
    for v in (.5, -.5):
        f.path(f"M12 {Y(v):.1f}H246", "h")
    for n in range(11):
        v = PSI ** n / math.sqrt(5)
        f.line(X(n), Y(0), X(n), Y(v), "h"); f.dot(X(n), Y(v), "a", 4.4)
        f.text(X(n), 178, str(n), size=12)

# The plane of the initial values with the two geometric directions and (0, 1).
with Fig("plane", 196) as f:
    s, cx, cy = 42, 104, 112
    P = lambda x, y: (cx + s * x, cy - s * y)
    f.path(f"M10 {cy}H246", "h"); f.path(f"M{cx} 8V188", "h")
    for d, lo, hi in ((PHI, -1.05, 1.5), (PSI, -2.1, 3.1)):
        f.line(*P(lo, d * lo), *P(hi, d * hi), "l")
    u = 1 / math.sqrt(5)
    p, q, o = P(u, u * PHI), P(-u, -u * PSI), P(0, 1)
    f.line(*p, *o, "x"); f.line(*q, *o, "x")
    f.dot(*p, "b", 5); f.dot(*q, "b", 5); f.dot(*o, "a", 6)
    f.text(o[0] - 26, o[1] - 6, "(0, 1)", size=13)
    f.text(238, cy - 8, "_a_₀", size=14); f.text(cx + 16, 18, "_a_₁", size=14)

# Five solutions of a_n = 2 a_(n-1) + 1.
with Fig("origin", 186) as f:
    X, Y = lambda n: 40 + 56 * n, lambda v: 84 - 9 * (v + 1)
    for b in (-2, -1.5, -1, -.5, 0):
        a = [b]
        while len(a) < 4: a.append(2 * a[-1] + 1)
        for n in range(3):
            f.line(X(n), Y(a[n]), X(n + 1), Y(a[n + 1]), "x" if b == -1 else "h")
        for n in range(4):
            f.dot(X(n), Y(a[n]), "a", 3.6)
    f.text(232, Y(-1) + 5, "−1", size=14); f.text(232, Y(7) + 5, "7", size=14)
    for n in range(4):
        f.text(X(n), 182, str(n), size=12)

# ---------------------------------------------------------------- what changes when the objects have names
page("dev.comb.genfun.labelled.names-change")

# The triangle of the Bell numbers.
bell = [[1]]
while len(bell) < 5:
    new = [bell[-1][-1]]
    for above in bell[-1]:
        new.append(new[-1] + above)
    bell.append(new)
assert [r[0] for r in bell] == [1, 1, 2, 5, 15]
with Fig("triangle", 172) as f:
    for r, row in enumerate(bell):
        for c, v in enumerate(row):
            if r == 3 and c in (0, 1) or r == 2 and c == 0:
                f.box(24 + 48 * c, 10 + 32 * r, 32, 26, "wash", r=5)
            f.text(40 + 48 * c, 28 + 32 * r, str(v))

# Three people in two rooms, sorted by the number of people in the first.
with Fig("rooms", 190) as f:
    for k in range(4):
        for j, s in enumerate(it.combinations("abc", k)):
            x, y = 14 + 80 * j, 10 + 45 * k
            f.box(x, y, 34, 32, "wash", r=5); f.box(x + 35, y, 34, 32, "l", r=5)
            rest = "".join(c for c in "abc" if c not in s)
            if s: f.text(x + 17, y + 21, "_" + "".join(s) + "_", size=14)
            if rest: f.text(x + 52, y + 21, "_" + rest + "_", size=14)


def partitions(xs):
    if not xs:
        yield []
        return
    for p in partitions(xs[1:]):
        yield [[xs[0]], *p]
        for i in range(len(p)):
            yield p[:i] + [[xs[0], *p[i]]] + p[i + 1:]


# The fifteen partitions of four people, sorted by how many do not sit with the dark one.
with Fig("fifteen", 178) as f:
    spot = {0: (0, 0), 1: (16, 0), 2: (0, 16), 3: (16, 16)}
    rows = {k: [] for k in range(4)}
    for p in partitions([0, 1, 2, 3]):
        rows[4 - len(next(b for b in p if 3 in b))].append(p)
    assert [len(rows[k]) for k in range(4)] == [1, 3, 6, 5]
    for k in range(4):
        for j, p in enumerate(sorted(rows[k], key=lambda p: (len(p), p))):
            x, y = 10 + 44 * j, 12 + 45 * k
            for b in p:
                for u, v in it.combinations(b, 2):
                    f.line(x + spot[u][0], y + spot[u][1], x + spot[v][0], y + spot[v][1], "l")
            for q, (dx, dy) in spot.items():
                f.dot(x + dx, y + dy, "a" if q == 3 else "c", 4)

# ---------------------------------------------------------------- why brackets, trees and polygons have the same numbers
page("dev.comb.paths.objects.same-cut")


def bracketings(i, j):
    """All binary trees with the leaves i, ..., j. A leaf is its number, a node the pair of its parts."""
    if i == j:
        return [i]
    return [(a, b) for k in range(i, j) for a in bracketings(i, k) for b in bracketings(k + 1, j)]


def span(t):
    return (t, t) if isinstance(t, int) else (span(t[0])[0], span(t[1])[1])


def nodes(t):
    return [] if isinstance(t, int) else [t, *nodes(t[0]), *nodes(t[1])]


def diagonals(t, n):
    """The leaf i is the side from the corner i to i + 1. The product of i, ..., j is the segment from i to j + 1."""
    return {(a, b + 1) for a, b in map(span, nodes(t)) if (a, b) != (0, n - 1)}


def written(t, top=True):
    s = "abcdef"[t] if isinstance(t, int) else written(t[0], False) + written(t[1], False)
    return s if top or isinstance(t, int) else f"({s})"


def corners(m, cx, cy, r):
    """The corners 0, ..., m - 1 from the lower left clockwise to the lower right, the bottom side level."""
    return [(cx + r * math.cos(math.pi * (1.5 - 1 / m - 2 * k / m)), cy - r * math.sin(math.pi * (1.5 - 1 / m - 2 * k / m)))
            for k in range(m)]


FIVE = bracketings(0, 3)
assert len(FIVE) == 5 and len(bracketings(0, 4)) == 14


def polygon(f, m, cx, cy, r, cuts, k="l"):
    P = corners(m, cx, cy, r)
    for a, b in sorted(cuts):
        f.line(*P[a], *P[b], k)
    for a in range(m):
        f.line(*P[a], *P[(a + 1) % m], "l")
    return P


# The five cuts of the pentagon, each turned by one step from the one before.
with Fig("turn", 128) as f:
    cuts = {frozenset(diagonals(t, 4)) for t in FIVE}
    now, seen = frozenset({(0, 2), (0, 3)}), []
    for i in range(5):
        assert now in cuts
        seen.append(now)
        cx, cy = ((44, 34), (128, 34), (212, 34), (86, 98), (170, 98))[i]
        polygon(f, 5, cx, cy, 27, now, "x")
        now = frozenset(tuple(sorted(((a + 1) % 5, (b + 1) % 5))) for a, b in now)
    assert set(seen) == cuts and now == seen[0]

# The triangle at the bottom side of a heptagon.
with Fig("bottom", 172) as f:
    P = corners(7, 128, 88, 76)
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (P[0], P[3], P[6])) + "Z", "wash")
    polygon(f, 7, 128, 88, 76, {(0, 3), (3, 6)}, "x")
    f.dot(*P[3], "a", 5)

# Brackets, trees and pentagons, matched by the cut.
with Fig("same", 366) as f:
    for i, t in enumerate(FIVE):
        y = 38 + 72 * i
        f.text(46, y + 5, "_" + written(t) + "_", size=16)
        order = {v: span(v[0])[1] for v in nodes(t)}

        def draw(v, d):
            x0, y0 = 118 + 20 * order[v], y - 20 + 20 * d
            for w in v:
                if not isinstance(w, int):
                    f.line(x0, y0, 118 + 20 * order[w], y0 + 20, "l")
                    draw(w, d + 1)
            f.dot(x0, y0, "a", 4)
        draw(t, 0)
        P = polygon(f, 5, 214, y + 1, 28, diagonals(t, 4), "x")
        if i == 0:
            for a, c in enumerate("abcd"):
                mx, my = (P[a][0] + P[a + 1][0]) / 2 - 214, (P[a][1] + P[a + 1][1]) / 2 - y - 1
                f.text(214 + 1.42 * mx, y + 6 + 1.42 * my, f"_{c}_", size=13)

# The path of ())(() and its reflection up to the first visit of the height -1.
with Fig("mirror", 150) as f:
    word = "())(()"
    h = [0]
    for c in word:
        h.append(h[-1] + (1 if c == "(" else -1))
    first = h.index(-1)
    assert first == 3 and h[-1] == 0
    X, Y = lambda k: 38 + 34 * k, lambda v: 48 - 30 * v
    f.path(f"M26 {Y(0)}H250", "h"); f.path(f"M26 {Y(-1)}H250", "x")
    for k in range(first):
        f.line(X(k), Y(-2 - h[k]), X(k + 1), Y(-2 - h[k + 1]), "h")
    for k in range(len(word)):
        f.line(X(k), Y(h[k]), X(k + 1), Y(h[k + 1]), "l")
    for k in range(first):
        f.dot(X(k), Y(-2 - h[k]), "c", 4)
    for k, v in enumerate(h):
        f.dot(X(k), Y(v), "a", 4)
    for v, s in ((0, "0"), (-1, "−1"), (-2, "−2")):
        f.text(14, Y(v) + 5, s, size=13)

# ---------------------------------------------------------------- what is a graph, and when are two the same
page("dev.comb.graphs.maps.same-graph")


def ring(m, cx, cy, r, start=math.pi / 2):
    """m points on a circle, the first at the top, then clockwise."""
    return [(cx + r * math.cos(start - 2 * math.pi * k / m), cy - r * math.sin(start - 2 * math.pi * k / m)) for k in range(m)]


def graph(f, P, E, k="l", dots="a", r=4.6):
    for a, b in E:
        f.line(*P[a], *P[b], k)
    for q in (P.values() if isinstance(P, dict) else P):
        f.dot(*q, dots, r)


side = {frozenset((i, (i + 1) % 5)) for i in range(5)}
diag = {frozenset(e) for e in it.combinations(range(5), 2)} - side
assert {frozenset(2 * x % 5 for x in e) for e in side} == diag

# The pentagon with its star, and the star drawn as a pentagon.
with Fig("star", 128) as f:
    P = ring(5, 62, 64, 46)
    graph(f, P, sorted(map(sorted, side)))
    graph(f, P, sorted(map(sorted, diag)), "x")
    R = ring(5, 192, 64, 46)
    Q = [None] * 5
    for i in range(5):
        Q[2 * i % 5] = R[i]
    graph(f, Q, sorted(map(sorted, diag)), "x")
    for i in range(5):
        for C, (cx, cy) in ((P, (62, 64)), (Q, (192, 64))):
            f.text(cx + 1.28 * (C[i][0] - cx), cy + 5 + 1.28 * (C[i][1] - cy), str(i), size=12)

# Four points in a row and the missing lines.
with Fig("zigzag", 96) as f:
    A = {"a": (24, 70), "b": (48, 26), "c": (76, 70), "d": (100, 26)}
    E = ["ab", "bc", "cd"]
    miss = ["".join(e) for e in it.combinations("abcd", 2) if "".join(e) not in E]
    assert set(miss) == {"bd", "ad", "ac"}
    B = {"b": (156, 70), "d": (180, 26), "a": (208, 70), "c": (232, 26)}
    graph(f, A, E); graph(f, A, miss, "x"); graph(f, B, miss, "x")
    for C in (A, B):
        for v, (x, y) in C.items():
            f.text(x, y + (18 if y > 50 else -10), f"_{v}_", size=14)

# A hexagon and two triangles.
with Fig("six", 104) as f:
    graph(f, ring(6, 58, 52, 40), [(i, (i + 1) % 6) for i in range(6)])
    for cx in (156, 220):
        graph(f, ring(3, cx, 58, 27), [(0, 1), (1, 2), (0, 2)])

# The path of four points blown up to eight.
with Fig("blow", 116) as f:
    P = {(s, i): (34 + 62 * j, 28 + 44 * i) for j, s in enumerate("ABCD") for i in range(2)}
    for j, s in enumerate("ABCD"):
        f.box(18 + 62 * j, 12, 32, 76, "wash", r=14)
        f.text(34 + 62 * j, 108, f"_{s}_", size=15)
    E = [((s, i), (t, j)) for s, t in ("AB", "BC", "CD") for i in range(2) for j in range(2)] + [((s, 0), (s, 1)) for s in "BC"]
    assert len(E) == 14 == 8 * 7 // 4
    go = dict(zip("ABCD", "BDAC"))
    edges = {frozenset(e) for e in E}
    for u, v in it.combinations(P, 2):
        assert (frozenset((u, v)) in edges) != (frozenset(((go[u[0]], u[1]), (go[v[0]], v[1]))) in edges)
    graph(f, P, E)

# ---------------------------------------------------------------- when can one get from every point to every other
page("dev.comb.graphs.connected.every-point")
CELL = {3 * r + c + 1: (r, c) for r in range(3) for c in range(3)}
knight = {frozenset((a, b)) for a, b in it.combinations(CELL, 2)
          if sorted((abs(CELL[a][0] - CELL[b][0]), abs(CELL[a][1] - CELL[b][1]))) == [1, 2]}
RING = [1, 6, 7, 2, 9, 4, 3, 8]
assert knight == {frozenset((RING[i], RING[(i + 1) % 8])) for i in range(8)}


def board(f, x, y, s, white, black):
    for c, (r, k) in CELL.items():
        f.box(x + s * k, y + s * r, s, s, "l", r=0)
        if c in white or c in black:
            f.dot(x + s * k + s / 2 + 3, y + s * r + s / 2 + 3, "c" if c in white else "a", 9)
        f.text(x + s * k + 7, y + s * r + 12, str(c), size=11)


# The beginning and the second aim.
with Fig("board", 122) as f:
    board(f, 14, 10, 33, {1, 3}, {7, 9})
    board(f, 143, 10, 33, {1, 9}, {3, 7})

# The moves on the board, and the same lines pulled straight.
with Fig("ring", 142) as f:
    P = {c: (20 + 40 * k, 30 + 40 * r) for c, (r, k) in CELL.items()}
    R = dict(zip(RING, ring(8, 186, 70, 42)))
    R[5] = (186, 70)
    for Q in (P, R):
        for e in sorted(map(sorted, knight)):
            f.line(*Q[e[0]], *Q[e[1]], "l")
        for c, q in Q.items():
            f.dot(*q, "c" if c in (1, 3) else "a", 8 if c in (1, 3, 7, 9) else 3)
    for c, (x, y) in R.items():
        d = 1.42 if c != 5 else 1
        f.text(186 + d * (x - 186) + (12 if c == 5 else 0), 70 + d * (y - 70) + 5, str(c), size=12)

# ---------------------------------------------------------------- how few lines hold everything together
page("dev.comb.graphs.trees.hold-together")

# The two shapes of four carbon atoms with their hydrogen atoms. Every carbon atom gets four bonds.
with Fig("butane", 186) as f:
    s = 25
    shapes = [([(0, 0), (1, 0), (2, 0), (3, 0)], [(0, 1), (1, 2), (2, 3)], 52, 38),
              ([(0, 0), (1, 0), (2, 0), (1, 1)], [(0, 1), (1, 2), (1, 3)], 52, 112)]
    for C, B, x0, y0 in shapes:
        q = lambda c: (x0 + 1.55 * s * c[0], y0 + 1.35 * s * c[1])
        count = 0
        for i, c in enumerate(C):
            used = {(C[b][0] - C[a][0], C[b][1] - C[a][1]) for a, b in B if a == i} | \
                   {(C[a][0] - C[b][0], C[a][1] - C[b][1]) for a, b in B if b == i}
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                if d not in used:
                    x, y = q(c)
                    f.line(x, y, x + 19 * d[0], y + 17 * d[1], "l"); f.dot(x + 19 * d[0], y + 17 * d[1], "c", 3.6)
                    count += 1
        assert count == 10
        for a, b in B:
            f.line(*q(C[a]), *q(C[b]), "l")
        for c in C:
            f.dot(*q(c), "a", 6)

# Seven points; the four lines on a cycle are red.
SEVEN = {1: (24, 56), 2: (68, 22), 3: (112, 56), 4: (68, 90), 5: (166, 56), 6: (222, 24), 7: (222, 88)}
LINES = [(1, 2), (2, 3), (3, 4), (1, 4), (3, 5), (5, 6), (5, 7)]


def pieces(points, lines):
    part = {p: {p} for p in points}
    for a, b in lines:
        if part[a] is not part[b]:
            part[a] |= part[b]
            for q in part[b]: part[q] = part[a]
    return len({id(v) for v in part.values()})


with Fig("superfluous", 116) as f:
    free = [e for e in LINES if pieces(SEVEN, [d for d in LINES if d != e]) == 1]
    assert len(free) == 4 and (3, 5) not in free
    graph(f, SEVEN, [e for e in LINES if e not in free], "l")
    graph(f, SEVEN, free, "x")

# Two paths that part.
with Fig("part", 112) as f:
    P = {"x": (18, 56), "p": (62, 56), "u": (100, 24), "v": (152, 24), "q": (190, 56), "y": (236, 56), "r": (126, 90)}
    graph(f, P, ["xp", "qy"], "l")
    graph(f, P, ["pu", "uv", "vq", "pr", "rq"], "x")
    for v in "xyuv":
        f.text(P[v][0], P[v][1] - 10, f"_{v}_", size=14)

# ---------------------------------------------------------------- when can one walk along every line exactly once
page("dev.comb.graphs.eulerian.every-line-once")
HOUSE = ["lr", "lL", "rR", "LR", "lR", "rL", "LT", "RT"]
degree = lambda E: {v: sum(v in e for e in E) for v in sorted({v for e in E for v in e})}
assert degree(HOUSE) == {"l": 3, "r": 3, "L": 4, "R": 4, "T": 2}


def strokes(v, left):
    return 1 if not left else sum(strokes(e.replace(v, ""), left - {e}) for e in left if v in e)


assert [strokes(v, frozenset(HOUSE)) for v in "lrLRT"] == [44, 44, 0, 0, 0]
CORNERS = {"l": (88, 156), "r": (168, 156), "L": (88, 76), "R": (168, 76), "T": (128, 24)}
AWAY = {"l": (-15, 8), "r": (15, 8), "L": (-15, 4), "R": (15, 4), "T": (0, -10)}

with Fig("house", 172) as f:
    graph(f, CORNERS, HOUSE)
    for v, d in degree(HOUSE).items():
        f.text(CORNERS[v][0] + AWAY[v][0], CORNERS[v][1] + AWAY[v][1], str(d), size=14)

# The house with one more point for the two odd corners.
with Fig("added", 212) as f:
    more = {**CORNERS, "z": (128, 196)}
    assert all(d % 2 == 0 for d in degree(HOUSE + ["lz", "rz"]).values())
    graph(f, CORNERS, HOUSE)
    f.line(*more["l"], *more["z"], "x"); f.line(*more["r"], *more["z"], "x"); f.dot(*more["z"], "c", 5)

# Two triangles with a common point; the walk 1, 2, 3, 1 is stuck, the common point is 3.
with Fig("early", 112) as f:
    P = {"1": (40, 24), "2": (40, 92), "3": (128, 58), "4": (216, 24), "5": (216, 92)}
    graph(f, P, ["34", "45", "35"]); graph(f, P, ["12", "23", "13"], "x")
    for v, (x, y) in P.items():
        f.text(x + {"1": -14, "2": -14, "3": 0, "4": 14, "5": 14}[v], y + (20 if v == "3" else 5), v, size=13)

# Two graphs with the degrees 3, 3, 2, 2, 2: a ring with a chord, and two points joined to three.
with Fig("two", 120) as f:
    R = dict(zip("01234", ring(5, 62, 62, 42)))
    left = ["01", "12", "23", "34", "40", "14"]
    K = {"a": (160, 32), "b": (160, 92), "p": (226, 18), "q": (226, 62), "r": (226, 106)}
    right = [u + v for u in "ab" for v in "pqr"]
    assert sorted(degree(left).values()) == sorted(degree(right).values()) == [2, 2, 2, 3, 3]
    graph(f, R, left); graph(f, K, right)
    for v in "pqr":
        f.dot(*K[v], "c", 5)

# The seven bridges, each with a small point.
with Fig("bridges", 176) as f:
    P = {"I": (70, 88), "N": (110, 20), "S": (110, 156), "E": (216, 88)}
    B = [("I", "N", 14), ("I", "N", -14), ("I", "S", 14), ("I", "S", -14), ("I", "E", 0), ("N", "E", 0), ("S", "E", 0)]
    assert sorted(sum(v in b[:2] for b in B) for v in "INSE") == [3, 3, 3, 5]
    for a, b, bend in B:
        (x, y), (u, v) = P[a], P[b]
        d = math.hypot(u - x, v - y)
        m = ((x + u) / 2 - (v - y) / d * bend, (y + v) / 2 + (u - x) / d * bend)
        f.line(x, y, *m, "l"); f.line(*m, u, v, "l"); f.dot(*m, "c", 3.4)
    for v, (x, y) in P.items():
        f.dot(x, y, "a", 6)
        f.text(x + {"I": -17, "E": 17}.get(v, -17), y + 5, f"_{v}_", size=15)

# ---------------------------------------------------------------- how few colours keep neighbours apart
page("dev.comb.graphs.colouring.how-few-colours")

# The ring of five coloured 1, 2, 1, 2, 3, and the triangle to which this maps it.
with Fig("map", 150) as f:
    hours = [1, 2, 1, 2, 3]
    assert all(hours[i] != hours[(i + 1) % 5] for i in range(5))
    R = ring(5, 64, 76, 46)
    K = {1: (186, 50), 2: (242, 50), 3: (214, 104)}

    def sign(x, y, hour):
        if hour == 1: f.dot(x, y, "a", 6)
        elif hour == 2: f.dot(x, y, "c", 6)
        else: f.dot(x, y, "c", 7); f.dot(x, y, "a", 3)

    for i in range(5):
        f.line(*R[i], *R[(i + 1) % 5], "l")
    for a, b in ((1, 2), (2, 3), (1, 3)):
        f.line(*K[a], *K[b], "l")
    for i in range(5):
        sign(*R[i], hours[i])
        d = math.hypot(R[i][0] - 64, R[i][1] - 76)
        f.text(64 + (R[i][0] - 64) * (d + 17) / d, 81 + (R[i][1] - 76) * (d + 17) / d, str(hours[i]), size=13)
    for h, (x, y) in K.items():
        sign(x, y, h); f.text(x, y + (24 if h == 3 else -13), str(h), size=13)
    f.text(144, 80, "→", size=18)

# ---------------------------------------------------------------- when do differences come from heights
page("dev.comb.heights.loops.which-sign-is-wrong")

# The tower from above: four landings, four flights with their steps, each 4 up in the same sense of rotation.
with Fig("tower", 190) as f:
    C = [(58, 158), (198, 158), (198, 18), (58, 18)]  # counterclockwise on the page
    rise = [4, 4, 4, 4]
    assert sum(rise) == 16
    for i in range(4):
        (x, y), (u, v) = C[i], C[(i + 1) % 4]
        ex, ey = (u - x) / 140, (v - y) / 140
        for k in range(1, 4):  # three lines divide the flight into four steps
            m = 13 + 28.5 * k
            a, b = x + ex * m, y + ey * m
            f.line(a - ey * 13, b + ex * 13, a + ey * 13, b - ex * 13, "h")
        f.arrow(x, y, u, v, 0, cut=(16, 16))
        mx, my = (x + u) / 2 + ey * 30, (y + v) / 2 - ex * 30
        f.text(mx, my + 5, f"+{rise[i]}")
    for x, y in C:
        f.box(x - 13, y - 13, 26, 26, "wash", 5)
        f.dot(x, y, "a", 4)

# The villages and the hut, with the signs of the text, one of them wrong.
with Fig("villages", 216) as f:
    P = {"A": (28, 188), "B": (228, 188), "C": (228, 28), "D": (28, 28), "M": (128, 108)}
    S = {"AB": 3, "BC": 2, "CD": -3, "DA": -2, "AM": 4, "BM": 1, "CM": -1, "DM": 7}
    d = lambda a, b: S[a + b] if a + b in S else -S[b + a]
    assert [sum(d(t[i], t[(i + 1) % 3]) for i in range(3)) for t in ("ABM", "BCM", "CDM", "DAM")] == [0, 0, 5, -5]
    for e, value in S.items():
        (x, y), (u, v) = P[e[0]], P[e[1]]
        f.arrow(x, y, u, v, 0, cut=(9, 9))
        L = math.hypot(u - x, v - y)
        off = 14 if e[1] == "M" else 13
        sx = 1 if e in ("AM", "CM") else -1
        mx, my = (x + u) / 2 + (v - y) / L * off * (sx if e[1] == "M" else -1), (y + v) / 2 - (u - x) / L * off * (sx if e[1] == "M" else -1)
        f.text(mx, my + 5, str(value).replace("-", "−"), size=14)
    for name, (x, y) in P.items():
        f.dot(x, y, "c" if name == "M" else "a", 5.5)
        dx, dy = {"A": (-14, 14), "B": (14, 14), "C": (14, -8), "D": (-14, -8), "M": (0, 24)}[name]
        f.text(x + dx, y + dy, f"_{name}_")

# Two walks from o to x.
with Fig("two-ways", 132) as f:
    f.path("M30 74C70 6 170 6 222 70"); f.path("M30 74C80 132 170 134 222 70", "l", ' stroke-dasharray="5 4"')
    f.path("M119 19L128 23L119 28"); f.path("M119 113L128 119L119 123")
    f.dot(30, 74, "a", 5.5); f.dot(222, 70, "a", 5.5)
    f.text(16, 79, "_o_"); f.text(238, 75, "_x_")
    f.text(128, 48, "your way", size=13); f.text(128, 101, "their way", size=13)

# The village again, with a spanning tree: the four paths to the hut.
with Fig("spanning", 176) as f:
    P = {"A": (48, 154), "B": (208, 154), "C": (208, 20), "D": (48, 20), "M": (128, 87)}
    tree, rest = ["AM", "BM", "CM", "DM"], ["AB", "BC", "CD", "DA"]
    assert len(tree) == len(P) - 1 and len(rest) == 8 - 5 + 1
    for e in rest:
        f.line(*P[e[0]], *P[e[1]], "h")
    for e in tree:
        f.path(f"M{P[e[0]][0]} {P[e[0]][1]}L{P[e[1]][0]} {P[e[1]][1]}", "l", ' style="stroke-width:3.4"')
    for name, (x, y) in P.items():
        f.dot(x, y, "c" if name == "M" else "a", 5.5)
        dx, dy = {"A": (-15, 5), "B": (15, 5), "C": (15, 5), "D": (-15, 5), "M": (0, 25)}[name]
        f.text(x + dx, y + dy, f"_{name}_")

# Six stones, each with a round trip.
with Fig("cancel", 178) as f:
    c, x0, y0 = 72, 20, 16
    for i in range(3):
        for j in range(2):
            x, y = x0 + c * i, y0 + c * j
            f.box(x, y, c, c, "h", 0)
            g = 11
            q = [(x + g, y + c - g), (x + c - g, y + c - g), (x + c - g, y + g), (x + g, y + g)]
            for k in range(4):
                f.arrow(*q[k], *q[(k + 1) % 4], 0, cut=(3, 3), head=3.2)

# The yard with one stone missing and the line to the border.
with Fig("line", 226) as f:
    a, b, p, q, c, x0, y0 = 5, 4, 1, 1, 40, 18, 20
    X, Y = lambda i: x0 + c * i, lambda j: y0 + c * (b - j)
    jump = lambda i, j: 1 if i > p and j == q else 0  # from (i, j) to (i, j + 1)
    around = lambda i, j: jump(i + 1, j) - jump(i, j)
    assert all(around(i, j) == (1 if (i, j) == (p, q) else 0) for i in range(a) for j in range(b))
    f.raw(f'<rect x="{X(p)}" y="{Y(q + 1)}" width="{c}" height="{c}" style="fill:currentColor;opacity:.35"/>')
    for i in range(a + 1):
        for j in range(b + 1):
            if i < a:
                f.line(X(i), Y(j), X(i + 1), Y(j), "h")
            if j < b:
                if jump(i, j):
                    f.arrow(X(i), Y(j), X(i), Y(j + 1), 0, cut=(4, 4))
                else:
                    f.line(X(i), Y(j), X(i), Y(j + 1), "h")
    f.line(X(p) + c / 2, Y(q) - c / 2, X(a) + 26, Y(q) - c / 2, "x")
    f.dot(X(p) + c / 2, Y(q) - c / 2, "x", 3)

