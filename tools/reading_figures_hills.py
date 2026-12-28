"""Draw the figures of the reading on flat hills and rules for two numbers. Every position is computed.

    python3 tools/reading_figures_hills.py
"""
import math
import random

import drill_figures as df

n1 = df.n1
df.HERE = df.HERE.parents[2] / "library/developments/dev.prob.statistics.two-means.flat-hills/figures"

# The wind -a x / (b + |x|^2) on the plane with a = 1.6, b = 2, on a grid of results; the origin is in the middle.
with df.Fig("wind", 236) as f:
    a, b, unit = 1.6, 2, 32
    X, Y = (lambda x: 128 + unit * x), (lambda y: 118 - unit * y)
    blown = lambda x, y: (x - a * x / (b + x * x + y * y), y - a * y / (b + x * x + y * y))
    for i in range(-3, 4):
        for j in range(-3, 4):
            u, v = blown(i, j)
            if i or j:
                f.arrow(X(i), Y(j), X(u), Y(v), k="x" if (i, j) == (2, 1) else "l", cut=(0, 0), head=3)
    f.dot(X(2), Y(1), "a", 4.6)
    u, v = blown(2, 1)
    f.dot(X(u), Y(v), "c", 4.2)
    f.dot(X(0), Y(0), "b", 3)
    f.text(X(0), Y(0) + 17, "0", size=12)

# Rings whose radius doubles, and the height above them.
with df.Fig("rings", 256) as f:
    for k in range(4, -1, -1):
        f.raw(f'<circle class="{"wash" if k == 0 else "l"}" cx="128" cy="128" r="{n1(7.4 * 2**k)}"' + (' fill="none"' if k else "") + "/>")
    for k in range(1, 5):
        f.text(128, 128 - 7.4 * 2**k * 0.75 + 4 if k > 1 else 116, {1: "", 2: "¾", 3: "½", 4: "¼"}[k], size=12)

# Two answers p, q, their middle m, and the truth.
with df.Fig("half", 178) as f:
    t, p, q = (54, 150), (92, 28), (226, 108)
    m = ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
    for z in (p, q):
        f.line(*t, *z, "h")
    f.line(*p, *q)
    f.line(*t, *m, "x")
    f.dot(*t, "b"); f.dot(*p, "a"); f.dot(*q, "a"); f.dot(*m, "c")
    f.text(t[0] - 8, t[1] + 18, "_θ_")
    f.text(p[0], p[1] - 12, "_x_")
    f.text(q[0] + 2, q[1] + 22, "_x_ + _w_(_x_)")
    f.text(m[0] + 22, m[1] - 10, "halfway")

# A walk of 400 steps on the square grid, with a fixed seed.
with df.Fig("city", 256) as f:
    rnd = random.Random(12)
    way = [(0, 0)]
    for _ in range(400):
        dx, dy = rnd.choice(((1, 0), (-1, 0), (0, 1), (0, -1)))
        way.append((way[-1][0] + dx, way[-1][1] + dy))
    xs, ys = [x for x, _ in way], [y for _, y in way]
    unit = min(236 / (max(xs) - min(xs)), 236 / (max(ys) - min(ys)), 14)
    X = lambda x: 128 + unit * (x - (max(xs) + min(xs)) / 2)
    Y = lambda y: 128 - unit * (y - (max(ys) + min(ys)) / 2)
    f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in way), "l", ' fill="none"')
    f.raw(f'<circle class="x" cx="{n1(X(0))}" cy="{n1(Y(0))}" r="7" fill="none"/>')
    f.dot(X(way[-1][0]), Y(way[-1][1]), "a", 4)
    print("returns to the start:", sum(p == (0, 0) for p in way[1:]))
