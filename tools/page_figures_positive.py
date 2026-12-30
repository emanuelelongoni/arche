"""Draw the figures of the full pages on matrices without negative entries, into library/drills/figures.

    python3 tools/page_figures_positive.py
"""
import math

import drill_figures
from drill_figures import Fig

HERE = drill_figures.HERE
from reading_figures_triangle import DASH, MOSS, WARM  # noqa: E402

drill_figures.HERE = HERE  # the import points it at the folder of a reading

with Fig("one-step-exactly", 176) as f:
    a, b, c, d = 1, 2, 1, 1
    g = lambda s: math.log((a * math.exp(s) + b) / (c * math.exp(s) + d))
    q = abs(math.sqrt(a * d) - math.sqrt(b * c)) / (math.sqrt(a * d) + math.sqrt(b * c))
    X, Y = lambda s: 128 + 22 * s, lambda y: 90 - 90 * (y - 0.3466)
    steps = [k / 20 for k in range(-100, 101)]
    assert all(abs(g(s + 1e-4) - g(s)) <= q * 1e-4 + 1e-12 for s in steps)
    f.line(14, 160, 246, 160, "h")
    m = 0.5 * math.log(b * d / (a * c))
    f.path(f"M{X(m - 3.4):.1f} {Y(g(m) + q * 3.4):.1f}L{X(m + 3.4):.1f} {Y(g(m) - q * 3.4):.1f}", "l", WARM + DASH)
    f.path("M" + "L".join(f"{X(s):.1f} {Y(g(s)):.1f}" for s in steps), "l", MOSS)
    f.dot(X(m), Y(g(m)), "a", 4)
    f.text(X(m) + 14, Y(g(m)) - 14, "√2", size=13)

with Fig("blocks-of-a-clock", 128) as f:
    sizes = (2, 3, 1)
    for ox, power in ((16, 1), (140, 3)):
        u = 15.5
        at = [0, 2, 5, 6]
        f.box(ox, 14, 6 * u, 6 * u, "wash", 3)
        for l in range(3):
            i, j = (l + 1) % 3 if power == 1 else l, l
            f.raw(f'<rect class="a" x="{ox + u * at[j] + 1:.1f}" y="{14 + u * at[i] + 1:.1f}" width="{u * sizes[j] - 2:.1f}" height="{u * sizes[i] - 2:.1f}" rx="2"/>')
        f.text(ox + 3 * u, 124, "_A_" if power == 1 else "_A_³", size=14)

with Fig("labels-for-two", 250) as f:
    graphs = [
        ({0: (40, 20), 1: (76, 46), 2: (62, 88), 3: (18, 88), 4: (4, 46)}, [1] * 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], (10, 6)),
        ({0: (50, 52), 1: (14, 16), 2: (86, 16), 3: (14, 88), 4: (86, 88)}, [2, 1, 1, 1, 1], [(0, 1), (0, 2), (0, 3), (0, 4)], (140, 6)),
        ({0: (120, 58), 1: (80, 58), 2: (40, 58), 3: (160, 58), 4: (200, 58), 5: (120, 30), 6: (120, 2)}, [3, 2, 1, 2, 1, 2, 1], [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)], (8, 116)),
        ({0: (90, 40), 1: (90, 10), 2: (55, 40), 3: (20, 40), 4: (122, 40), 5: (154, 40), 6: (186, 40), 7: (212, 40), 8: (236, 40)}, [6, 3, 4, 2, 5, 4, 3, 2, 1], [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)], (4, 198)),
    ]
    for at, labels, lines, (ox, oy) in graphs:
        for i, x in enumerate(labels):
            assert 2 * x == sum(labels[q if p == i else p] for p, q in lines if i in (p, q))
        for p, q in lines:
            f.line(ox + at[p][0], oy + at[p][1], ox + at[q][0], oy + at[q][1])
        for i, x in enumerate(labels):
            px, py = ox + at[i][0], oy + at[i][1]
            f.raw(f'<circle class="c" cx="{px}" cy="{py}" r="9.5"/>')
            f.text(px, py + 4.5, str(x), size=12)
