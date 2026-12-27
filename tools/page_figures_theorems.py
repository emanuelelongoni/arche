"""Draw the figures for the pages on central theorems in library/pages.

    python3 tools/page_figures_theorems.py

They stand beside the figures of the drills, in library/drills/figures, and are drawn with the same pen
(tools/drill_figures.py). Whatever a caption says of a figure is computed here.
"""
import math

from drill_figures import Fig, n1


def curve(f, points, k="l", more=""):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in points), k, more)


def cross(p, q):
    """Where two broken lines over the same times meet for the first time."""
    at = lambda line, t: next(a[1] + (b[1] - a[1]) * (t - a[0]) / (b[0] - a[0]) for a, b in zip(line, line[1:]) if a[0] <= t <= b[0])
    t = next(i / 1000 for i in range(1001) if at(p, i / 1000) >= at(q, i / 1000))
    return t, at(p, t)


# Up on Saturday, down on Sunday: two walks over the same hours meet.
with Fig("two-days", 168) as f:
    up = [(0, 0), (.12, .22), (.2, .22), (.36, .5), (.42, .42), (.6, .8), (.72, .8), (1, 1)]
    down = [(0, 1), (.1, .95), (.28, .62), (.5, .57), (.66, .3), (.8, .3), (1, 0)]
    X, Y = lambda t: 22 + 212 * t, lambda h: 134 - 116 * h
    f.line(22, 134, 234, 134, "h"); f.line(22, 18, 234, 18, "h")
    curve(f, [(X(t), Y(h)) for t, h in up])
    curve(f, [(X(t), Y(h)) for t, h in down], "x")
    t, h = cross(up, down)
    f.dot(X(t), Y(h), "a", 5)
    f.text(24, 152, "eight", "start", 12); f.text(234, 152, "six", "end", 12)
    f.text(X(.2), Y(.08), "Saturday", "start", 12); f.text(X(.1), Y(1.01) + 24, "", size=12)
    f.text(X(.86), Y(.1) - 26, "Sunday", "middle", 12)

# Eleven pieces in a ring, each on its way to the next place; the twelfth stays at home.
with Fig("eleven-steps", 176) as f:
    at = lambda i: (128 + 66 * math.sin(2 * math.pi * i / 11), 84 - 66 * math.cos(2 * math.pi * i / 11))
    for i in range(11):
        f.dot(*at(i), "a" if i == 0 else "b", 5)
        f.arrow(*at(i), *at(i + 1), -5, cut=(9, 9), head=3.6)
    f.dot(128, 84, "c", 5)
    f.text(128, 106, "stays", size=12)

# The marks for the first two films as arrows: you, a friend, and somebody with your taste who shouts.
with Fig("tastes", 150) as f:
    ox, oy, s = 40, 122, 30
    f.line(18, oy, 246, oy, "h"); f.line(ox, 140, ox, 14, "h")
    for (x, y), k, name, dx, dy in [((6, 2), "x", "shouting", -8, -12), ((3, 1), "l", "you", -4, 24), ((1, 1), "l", "friend", 2, -10)]:
        f.arrow(ox, oy, ox + s * x, oy - s * y, 0, k, cut=(0, 6))
        f.dot(ox + s * x, oy - s * y, {"you": "a", "friend": "b", "shouting": "c"}[name], 4)
        f.text(ox + s * x + dx, oy - s * y + dy, name, size=12)
    f.dot(ox, oy, "l", 1.5)

# Who can take which night: the three people in the dark have only two nights between them.
WISHES = {"Ada": "MT", "Bruno": "T", "Chiara": "MT", "Dario": "MWHF", "Elsa": "TH"}
with Fig("nights", 158) as f:
    who = {name: (24 + 52 * i, 34) for i, name in enumerate(WISHES)}
    night = {n: (24 + 52 * i, 122) for i, n in enumerate("MTWHF")}
    small = ("Ada", "Bruno", "Chiara")
    have = {n for name in small for n in WISHES[name]}
    assert len(have) < len(small)
    for name, nights in WISHES.items():
        for n in nights:
            f.line(*who[name], *night[n], "l" if name in small else "h")
    for name, (x, y) in who.items():
        f.dot(x, y, "a" if name in small else "c", 5); f.text(x, 18, name, size=12)
    for n, (x, y) in night.items():
        f.dot(x, y, "a" if n in have else "c", 5)
        f.text(x, 145, dict(zip("MTWHF", ("Mon", "Tue", "Wed", "Thu", "Fri")))[n], size=12)

# From one spring to the next: a pair grows older, and raises one new pair after a year, two later.
STEP = ((0, 1, 2), (1, 0, 0), (0, 1, 1))
with Fig("three-ages", 118) as f:
    ages = [(44, 84), (128, 84), (212, 84)]
    rows = [(1, 0, 0)]
    for _ in range(6):
        rows.append(tuple(sum(a * b for a, b in zip(line, rows[-1])) for line in STEP))
    assert rows[-1] == (11, 6, 7) and all(sum(r) for r in rows)
    f.arrow(*ages[0], *ages[1], 0); f.arrow(*ages[1], *ages[2], 0)
    f.arrow(*ages[1], *ages[0], 30, "x")
    for bend in (74, 98):
        f.arrow(*ages[2], *ages[0], bend, "x")
    f.loop(*ages[2])
    for (x, y), k, name in zip(ages, "cba", ("newborn", "one year", "older")):
        f.dot(x, y, k, 5.5)
        f.text(x, y + 22, name, size=12)

# A card with two rows of three places: the four ways to put it in give four patterns.
CARD = {(0, 0), (0, 1), (1, 2)}
with Fig("key-cards", 176) as f:
    ways = [lambda r, c: (r, c), lambda r, c: (1 - r, 2 - c), lambda r, c: (r, 2 - c), lambda r, c: (1 - r, c)]
    seen = [frozenset(w(*p) for p in CARD) for w in ways]
    places = [(r, c) for r in range(2) for c in range(3)]
    sets = [frozenset(p for i, p in enumerate(places) if m >> i & 1) for m in range(64)]
    fixed = [sum(frozenset(w(*p) for p in s) == s for s in sets) for w in ways]
    assert len(set(seen)) == 4 and fixed == [64, 8, 16, 8] and sum(fixed) // 4 == 24
    for k, pattern in enumerate(seen):
        x, y = 22 + 118 * (k % 2), 14 + 82 * (k // 2)
        f.box(x, y, 94, 66, "wash", 9)
        for r, c in places:
            f.dot(x + 21 + 26 * c, y + 20 + 26 * r, "a" if (r, c) in pattern else "c", 6)

# A plate with its rim and one without: the circles with radius 1, 1/2, 1/4, ... each move one step inwards.
with Fig("plates", 176) as f:
    cx, cy, R = 128, 88, 74
    f.raw(f'<circle class="wash" cx="{cx}" cy="{cy}" r="{R}"/>')
    for i in range(4):
        f.raw(f'<circle class="{"x" if i == 0 else "l"}" fill="none" cx="{cx}" cy="{cy}" r="{n1(R / 2 ** i)}"/>')
        turn = -math.pi / 5 + i * .5
        u, v = math.cos(turn), math.sin(turn)
        f.arrow(cx + u * R / 2 ** i, cy + v * R / 2 ** i, cx + u * R / 2 ** (i + 1), cy + v * R / 2 ** (i + 1), 0, "l", (1, 1), max(4 - i, 1.6))

# The numbers from 0 to 19 sorted by their last digit; the classes of the multiples of 5 are dark.
with Fig("last-digit", 140) as f:
    for n in range(40):
        x, y = 20 + 24 * (n % 10), 24 + 24 * (n // 10)
        f.dot(x, y, "a" if n % 5 == 0 else "c", 5)
    assert all((n % 5 == 0) == (n % 10 in (0, 5)) for n in range(1000))
    for d in range(10):
        f.text(20 + 24 * d, 124, str(d), size=12)

# The road to the pass: slopes in percent for five kilometres, and the gains as steps that make up the whole height.
SLOPES = (4, 7, -2, 9, 5)
with Fig("pass", 150) as f:
    X, Y = lambda km: 14 + 38 * km, lambda gain: 128 - .44 * gain
    gains = [10 * s for s in SLOPES]
    heights = [sum(gains[:i]) for i in range(6)]
    assert heights[-1] == 230 == 1430 - 1200
    f.line(X(0), Y(0), 250, Y(0), "h")
    curve(f, [(X(i), Y(h)) for i, h in enumerate(heights)])
    for i, h in enumerate(heights):
        f.dot(X(i), Y(h), "a" if i in (0, 5) else "b", 4)
        if 0 < i < 5:
            f.line(X(i), Y(0), X(i), Y(h) + 6, "h")
    f.line(X(5) + 8, Y(230), 250, Y(230), "h")
    for i, (h, u) in enumerate(zip(heights, heights[1:])):
        x = 222 + 9 * (i % 3)
        f.line(x, Y(h), x, Y(u), "x" if u < h else "l")
    f.text(X(0), 146, "valley", "start", 12); f.text(X(5), Y(230) - 10, "pass", size=12)

# The function 1/(1 - x) on both sides of 0, its mirror image, and the half of the sum.
with Fig("even-odd", 158) as f:
    g = lambda x: 1 / (1 - x)
    X, Y = lambda x: 128 + 140 * x, lambda y: 148 - 33 * y
    xs = [i / 40 for i in range(-29, 30)]
    even = lambda x: (g(x) + g(-x)) / 2
    assert all(abs(even(x) - 1 / (1 - x * x)) < 1e-12 for x in xs)
    f.line(14, Y(0), 242, Y(0), "h"); f.line(128, Y(0) + 6, 128, 10, "h")
    curve(f, [(X(x), Y(g(x))) for x in xs])
    curve(f, [(X(x), Y(g(-x))) for x in xs], "h")
    curve(f, [(X(x), Y(even(x))) for x in xs], "x", ' stroke-width="2.6"')
