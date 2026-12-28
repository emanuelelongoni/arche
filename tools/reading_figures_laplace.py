"""Draw the figures of the readings on prices, sudden pushes and the hill behind the curtain.
Every shape is computed from the formula that the reading uses.

    python3 tools/reading_figures_laplace.py [name of a reading, or a part of it]
"""
import math

from reading_figures_spread import DASH, Fig, Graph, n1, reading

if reading("dev.ana.laplace.unique.price-of-promises"):
    with Fig("weights", 150) as f:
        g = Graph(f, 24, 122, 3.5, 92)
        g.line(0, 0, 62, 0)
        g.line(0, 0, 0, 1.12)
        for p, k, x, y in ((.02, "l", 52, .43), (.05, "a", 33, .27), (.2, "l", 13, .16)):
            g.curve(lambda t: math.exp(-p * t), 0, 60, "l")
            g.text(x, y, f"{p:g}", size=12)
        for t in (0, 20, 40, 60):
            g.text(t, 0, str(t), 0, 18, size=12)
        g.text(0, 1, "1", -10, 4, size=12)
    with Fig("two", 160) as f:
        g = Graph(f, 26, 134, 1700, 1.9)
        g.line(0, 0, .132, 0)
        g.line(0, 0, 0, 62)
        g.curve(lambda p: 1 / p, 1 / 62, .13)
        g.curve(lambda p: 1 / (20 * p * p), 1 / math.sqrt(20 * 62), .13, more=DASH)
        g.dot(.05, 20)
        g.line(0, 20, .05, 20, "x", DASH)
        g.line(.05, 0, .05, 20, "x", DASH)
        g.text(.05, 0, "0.05", 0, 18, size=12)
        g.text(.1, 0, "0.1", 0, 18, size=12)
        g.text(0, 20, "20", -13, 4, size=12)
    with Fig("squeeze", 120) as f:
        top, low = 30, 92
        f.path(f"M20 {top}H240", "h")
        f.path(f"M20 {low}H236", "h")
        for t in range(5):
            x, y = 24 + 50 * t, 20 + 216 * math.exp(-t)
            f.path(f"M{x} {top}L{n1(y)} {low}", "x", DASH)
            f.dot(x, top, "c", 3.6)
            f.dot(y, low, "a", 3.6)
            f.text(x, top - 10, str(t), size=12)
        f.text(20, low + 20, "0", size=12)
        f.text(236, low + 20, "1", size=12)
    with Fig("ripple", 150) as f:
        g = Graph(f, 26, 124, 68, 34)
        k = 12
        g.line(0, 0, 3.1, 0)
        g.line(0, 0, 0, 3.1)
        g.line(0, 0, 3, 3, "x", DASH)
        g.curve(lambda t: t + (1 - math.cos(k * t)) / k, 0, 2.9, n=240)
        g.text(3, 0, "t", 0, 17, size=13)

if reading("dev.ana.laplace.impulse.balloon-in-a-church"):
    with Fig("echoes", 250) as f:
        room = [1, 0, .5]
        sung = [2, 4]
        rows = [[0] * 5 for _ in range(3)]
        for j, u in enumerate(sung):
            for i, k in enumerate(room):
                rows[j][i + j] += u * k
                rows[2][i + j] += u * k
        assert rows[2] == [2, 4, 1, 2, 0]
        for r, row in enumerate(rows):
            base = 66 + 78 * r
            f.path(f"M28 {base}H228", "h")
            for i, v in enumerate(row):
                x = 48 + 40 * i
                if v:
                    f.path(f"M{x} {base}V{n1(base - 12 * v)}", "l")
                    f.dot(x, base - 12 * v, "a" if r == 2 else "c", 4)
                    f.text(x + 12, base - 12 * v + 4, f"{v:g}", size=12)
    with Fig("free", 150) as f:
        g = Graph(f, 20, 78, 17, 54)
        g.line(0, 0, 13, 0)
        g.line(0, -1.1, 0, 1.15)
        g.curve(math.sin, 0, 12.8, "x", 120, DASH)
        w = math.sqrt(1 - .04)
        g.curve(lambda t: math.exp(-t / 5) * math.sin(w * t) / w, 0, 12.8, n=120)
        g.curve(lambda t: t * math.exp(-t), 0, 12.8, n=120)
        g.text(13, 0, "t", 0, 16, size=13)
    with Fig("taps", 236) as f:
        push = [1, 1.6, 1.2, .5, 1]
        w = math.sqrt(1 - .04)

        def free(t):
            return math.exp(-t / 5) * math.sin(w * t) / w if t > 0 else 0

        def total(t):
            return sum(a * free(t - .6 * i) for i, a in enumerate(push))
        a = Graph(f, 22, 70, 21, 13)
        b = Graph(f, 22, 162, 21, 19)
        c = Graph(f, 22, 222, 21, 12)
        for g in (a, b, c):
            g.line(0, 0, 10.4, 0)
        a.curve(total, 0, 10.2, n=160)
        for i, v in enumerate(push):
            b.curve(lambda t: v * free(t - .6 * i), .6 * i, 10.2, "x", 120)
            c.line(.6 * i, 0, .6 * i, v, "l")
            c.dot(.6 * i, v, "a", 3.4)

if reading("dev.ana.laplace.abel.hill-from-times"):
    with Fig("weights", 150) as f:
        g = Graph(f, 30, 122, 170, 22)
        g.line(0, 0, 1.15, 0)
        g.line(0, 0, 0, 4.6)
        g.curve(lambda y: 1 / math.sqrt(1 - y), 0, .953, n=160)
        g.line(1, 0, 1, 4.6, "x", DASH)
        g.text(1, 0, "h", 0, 18, size=13)
        g.text(0, 0, "0", 0, 18, size=12)
        g.text(0, 1, "1", -11, 4, size=12)
        g.text(1.15, 0, "y", 6, 18, size=13)
    with Fig("triangle", 190) as f:
        g = Graph(f, 46, 160, 140, 140)
        g.line(0, 0, 1.12, 0)
        g.line(0, 0, 0, 1.1)
        g.through([(0, 0), (1, 1), (0, 1), (0, 0)])
        for i in range(1, 6):
            t = i / 6
            g.line(0, t, t, t, "h")
            g.line(t, t, t, 1, "x", DASH)
        g.text(0, 1, "y", -13, 4, size=13)
        g.text(1.12, 0, "v", 0, 18, size=13)
        g.text(0, 1.1, "h", 14, 4, size=13)
    with Fig("cycloid", 150) as f:
        r = 1
        g = Graph(f, 30, 122, 60, 48)
        g.line(-.15, 0, 3.4, 0)
        g.through([(r * (a + math.sin(a)), r * (1 - math.cos(a))) for a in (math.pi * i / 80 for i in range(81))])
        for start in (1, .62, .3):
            for part, kind, size in ((start, "a", 5), (start * math.cos(math.pi / 4), "c", 3.2)):
                angle = 2 * math.asin(part)
                g.dot(r * (angle + math.sin(angle)), r * (1 - math.cos(angle)), kind, size)
