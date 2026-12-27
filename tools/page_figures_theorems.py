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
