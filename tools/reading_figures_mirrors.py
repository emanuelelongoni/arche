"""Draw the figures of the readings on groups of mirrors. Positions are computed.

    python3 tools/reading_figures_mirrors.py [name of a reading, or a part of it]
"""
import math

from reading_figures_alternating import Fig, reading

X, Y = 128, 100


def at(t, r, x=X, y=Y):
    return x + r * math.cos(math.radians(t)), y - r * math.sin(math.radians(t))


def mirror(f, t, r, k="l"):
    f.line(*at(t, r), *at(t + 180, r), k)


def walk(f, seats, k="x"):
    for p, q in zip(seats, seats[1:]):
        f.arrow(*p, *q, 0, k)


if reading("dev.grp.reflections.simple-roots.ten-candles"):
    with Fig("five", 200) as f:
        for k in range(5):
            mirror(f, 36 * k, 88, "l" if k in (0, 2) else "h")
        for t in [36 * k + 18 for k in range(10)]:
            f.dot(*at(t, 60), "a" if t == 18 else "b", 4)
    with Fig("nearer", 170) as f:
        f.line(128, 12, 128, 158); f.text(140, 24, "_H_")
        p, y, z = (56, 120), (206, 60), (50, 60)
        cross = (128, 120 + (60 - 120) * (128 - 56) / (206 - 56))
        f.line(*p, *y, "l"); f.line(*cross, *z, "h"); f.line(*p, *z, "x")
        f.dot(*p, "a"); f.dot(*y, "b"); f.dot(*z, "b"); f.dot(*cross, "b", 3)
        f.text(p[0], p[1] + 20, "_p_"); f.text(y[0] + 14, y[1] + 4, "_y_"); f.text(z[0] - 16, z[1] + 2, "_y′_"); f.text(cross[0] + 12, cross[1] + 16, "_q_")
    with Fig("walk", 200) as f:
        for t in (0, 60, 120):
            mirror(f, t, 88)
        walk(f, [at(t, 52) for t in (30, -30, -90, -150)])
        f.text(at(60, 80)[0] + 11, at(60, 80)[1] + 4, "2", size=13)
        for t, n in ((0, "1"), (-60, "2"), (-120, "1")):
            f.text(at(t, 72)[0] + (0 if t else 6), at(t, 72)[1] + (-6 if t == 0 else 4), n, size=13)
        f.text(at(30, 74)[0], at(30, 74)[1] + 4, "_C_")

if reading("dev.grp.reflections.length.forty-five-exchanges"):
    with Fig("fold", 200) as f:
        for t in (0, 60, 120):
            mirror(f, t, 88, "l" if t == 0 else "h")
        s = [at(t, 56) for t in (30, -30, -90, -150, -210)]
        walk(f, s, "x")
        walk(f, [at(t, 40) for t in (30, 90, 150)], "l")
        f.dot(*s[0], "a", 5); f.dot(*s[4], "b", 5)
        for t, n in ((0, "1"), (-60, "2"), (-120, "1"), (-180, "2")):
            f.text(at(t, 78)[0], at(t, 78)[1] + (-7 if t in (0, -180) else 5), n, size=13)

if reading("dev.grp.reflections.matsumoto.two-lists"):
    from itertools import permutations
    S = list(permutations(range(4)))
    # Three axes of the space in which the coordinates add up to 0, turned so that the whole walk lies on the side of the reader.
    AX = [(1, -1, 0, 0), (1, 1, -2, 0), (1, 1, 1, -3)]
    AX = [[c / math.sqrt(sum(v * v for v in a)) for c in a] for a in AX]
    A, B = math.radians(300), math.radians(26)

    def turn(q):
        x, y, z = (sum(a * b for a, b in zip(ax, q)) for ax in AX)
        x, z = x * math.cos(A) + z * math.sin(A), -x * math.sin(A) + z * math.cos(A)
        y, z = y * math.cos(B) + z * math.sin(B), -y * math.sin(B) + z * math.cos(B)
        return x, y, z

    # corner of an order of the volumes: volume v stands at the place q[v]
    seat = lambda q: (128 + 40 * turn(q)[0], 108 - 40 * turn(q)[1])

    def front(p, q):
        """Is some face that contains the edge turned to the reader?"""
        for m in range(1, 15):
            part = [v for v in range(4) if m >> v & 1]
            if all({c[v] for v in part} == set(range(len(part))) for c in (p, q)):
                if turn([-1 if v in part else 0 for v in range(4)])[2] > 1e-9:
                    return True
        return False

    def step(q, k):
        """Exchange the volumes at the places k and k + 1."""
        return tuple({k - 1: k, k: k - 1}.get(v, v) for v in q)

    with Fig("solid", 216) as f:
        edges = [(q, step(q, k)) for q in S for k in (1, 2, 3) if q < step(q, k)]
        for back in (True, False):
            for p, q in edges:
                if front(p, q) != back:
                    f.line(*seat(p), *seat(q), "h" if back else "l")
        here = (3, 2, 1, 0)
        f.dot(*seat(here), "a", 5)
        for k in (1, 2, 1, 3, 2, 1):
            p, q = seat(here), seat(step(here, k))
            f.arrow(*p, *q, 0, "x")
            x, y = (p[0] + q[0]) / 2, (p[1] + q[1]) / 2
            r = 11 / math.hypot(x - 128, y - 108)
            f.text(x + r * (x - 128), y + r * (y - 108) + 4, str(k), size=12)
            here = step(here, k)
        f.dot(*seat(here), "b", 5)
    with Fig("around", 200) as f:
        for t in (0, 60, 120):
            mirror(f, t, 88)
        walk(f, [at(t, 50) for t in (30, -30, -90, -150)])
        walk(f, [at(t, 50) for t in (30, 90, 150, 210)], "l")
        f.text(at(30, 76)[0], at(30, 76)[1] + 4, "_C_"); f.text(at(210, 76)[0], at(210, 76)[1] + 4, "_dC_")
        f.text(at(0, 80)[0], at(0, 80)[1] - 6, "_s_"); f.text(at(60, 82)[0] + 12, at(60, 82)[1] + 6, "_t_")

if reading("dev.grp.reflections.tits-cone.two-three-seven"):
    with Fig("wedge", 176) as f:
        x, y = 104, 110
        f.line(x - 70, y, x + 120, y); f.line(*at(225, 40, x, y), *at(45, 128, x, y))
        f.arrow(x, y, *at(90, 62, x, y), 0, "x"); f.arrow(x, y, *at(-45, 50, x, y), 0, "x")
        f.text(*at(97, 72, x, y), "_α_"); f.text(at(-45, 62, x, y)[0], at(-45, 62, x, y)[1] + 4, "_β_")
        f.text(*at(18, 86, x, y), "room", size=13)
    with Fig("sector", 160) as f:
        x, y = 116, 124
        ends = (0, 144)
        f.path(f"M{x} {y}L{at(0, 96, x, y)[0]:.1f} {at(0, 96, x, y)[1]:.1f}A96 96 0 0 0 {at(144, 96, x, y)[0]:.1f} {at(144, 96, x, y)[1]:.1f}Z", "wash")
        for k, t in enumerate((0, 108, 72, 36, 144)):
            f.arrow(x, y, *at(t, 80, x, y), 0, "x" if t in ends else "l")
            f.text(at(t, 92, x, y)[0] + (4 if t == 0 else 0), at(t, 92, x, y)[1] + 4, str(k), size=13)
        f.text(at(0, 60, x, y)[0], y + 18, "_α_ₛ"); f.text(at(144, 60, x, y)[0] - 6, at(144, 60, x, y)[1] + 20, "_α_ₜ")

if reading("dev.grp.root-systems.rank-two.whole-number-game"):
    with Fig("four", 236) as f:
        for x, y, name, half, short, long in ((66, 60, "A₁ × A₁", 90, 34, 34), (192, 60, "A₂", 60, 34, 34), (66, 172, "B₂", 45, 28, 39.6), (192, 172, "G₂", 30, 24, 41.6)):
            for k in range(round(360 / half)):
                f.line(x, y, *at(k * half + (half / 2 if name == "A₂" else 0), 50, x, y), "h")
            for k in range(round(360 / half)):
                f.arrow(x, y, *at(k * half, long if k % 2 and name in ("B₂", "G₂") else short, x, y), 0, "x" if k % 2 and name in ("B₂", "G₂") else "l")
            f.text(x - 34 if x < 128 else x + 48, y - 46, name, size=13)

if reading("dev.grp.root-systems.longest.inside-out"):
    with Fig("opposite", 200) as f:
        a, b, c, d = at(0, 84), at(60, 84), at(180, 84), at(240, 84)
        for p, q in ((a, b), (c, d)):
            f.path(f"M{X} {Y}L{p[0]:.1f} {p[1]:.1f}A84 84 0 0 0 {q[0]:.1f} {q[1]:.1f}Z", "wash")
        for t in (0, 60, 120):
            mirror(f, t, 92)
        f.text(at(30, 56)[0], at(30, 56)[1] + 5, "_C_"); f.text(at(210, 56)[0], at(210, 56)[1] + 5, "−_C_")
    with Fig("plane", 200) as f:
        c = [at(60 * k + 30, 80) for k in range(6)]
        for k in range(6):
            f.line(*c[k], *c[(k + 1) % 6])
            f.line(X, Y, *c[k], "l" if k % 2 else "h")
            f.arrow(*at(60 * k + 38, 92), *at(60 * k + 82, 92), -8, "x")
            f.dot(*c[k], "a" if k % 2 else "b", 4)
