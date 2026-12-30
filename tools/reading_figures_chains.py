"""Draw the figures of the readings on random walks between places. Positions are computed from the mathematics.

    python3 tools/reading_figures_chains.py [name of a reading, or a part of it]
"""
import math

from reading_figures_linear import Fig, n1, reading
from reading_figures_triangle import DASH, MOSS, WARM

D = "dev.prob.chains."
FILL = lambda c: f' style="fill:var(--{c});stroke:none"'


def die(f, x, y, n, s=20, k="wash"):
    f.box(x - s / 2, y - s / 2, s, s, k, 4)
    f.text(x, y + 5, str(n), size=13)


if reading(D + "forget.six-starts"):
    # Two walkers in one row, the one who is behind moves; the numbers are chosen, the paths computed.
    with Fig("row", 150, 560) as f:
        row = [3, 5, 2, 6, 4, 2, 3, 1, 5, 2, 4, 6, 1, 3, 2, 5, 4, 1, 6, 2]
        X = lambda i: 26 + 26.7 * i
        paths = []
        for s in (0, 1):
            p = [s]
            while p[-1] + row[p[-1]] < len(row):
                p.append(p[-1] + row[p[-1]])
            paths.append(p)
        meet = min(set(paths[0]) & set(paths[1]))
        assert paths[0][-1] == paths[1][-1] and meet > 5
        for i, n in enumerate(row):
            die(f, X(i), 75, n)
        for p, up, c in ((paths[0], 1, MOSS), (paths[1], -1, WARM)):
            for u, v in zip(p, p[1:]):
                if u >= meet and up == -1:
                    continue
                w = (X(v) - X(u)) / 2
                f.path(f"M{n1(X(u))} {75 - up * 13}Q{n1(X(u) + w)} {n1(75 - up * (22 + 1.0 * w))} {n1(X(v))} {75 - up * 13}", "l", c)
        f.box(X(meet) - 13, 62, 26, 26, "l", 6)

if reading(D + "share.knight-in-the-corner"):
    jumps = [(a, b) for a in (-2, -1, 1, 2) for b in (-2, -1, 1, 2) if abs(a) != abs(b)]
    deg = [[sum(0 <= x + a < 8 and 0 <= y + b < 8 for a, b in jumps) for x in range(8)] for y in range(8)]
    assert sum(map(sum, deg)) == 336
    with Fig("degrees", 224) as f:
        for y in range(8):
            for x in range(8):
                f.raw(f'<rect x="{24 + 26 * x}" y="{8 + 26 * y}" width="26" height="26" style="fill:var(--moss);fill-opacity:{0.05 + 0.055 * deg[y][x]:.2f}"/>')
                f.text(37 + 26 * x, 26 + 26 * y, str(deg[y][x]), size=13)
    with Fig("loops", 122) as f:
        trip = ["_a_", "_b_", "_c_", "_b_", "_d_", "_a_"]
        for i, s in enumerate(trip):
            x = 33 + 38 * i
            for y, on in ((34, i < 5), (88, i > 0)):
                if on:
                    f.dot(x, y, "wash", 13)
                    f.text(x, y + 5, s, size=14)
            if i < 5:
                f.arrow(x, 34, x + 38, 88, k="h", cut=(16, 16))

if reading(D + "backwards.two-dogs"):
    # The flow in each step: four fleas in balance, and the walk on three places.
    with Fig("whirl", 176, 560) as f:
        N = 4
        flow = [math.comb(N, j) / 2 ** N * (N - j) / N for j in range(N)]
        for j in range(N + 1):
            x = 30 + 62 * j
            f.dot(x, 88, "wash", 14)
            f.text(x, 93, str(j), size=14)
        for j, w in enumerate(flow):
            assert abs(w - math.comb(N, j + 1) / 2 ** N * (j + 1) / N) < 1e-12
            u, v = 30 + 62 * j, 92 + 62 * j
            for s, a, b in ((-1, u, v), (1, v, u)):
                f.path(f"M{a} {88 + s * 18}Q{(a + b) / 2} {88 + s * 42} {b} {88 + s * 18}", "l", f' style="stroke:var(--moss);stroke-width:{n1(1 + 28 * w)}"')
                d = 1 if b > a else -1
                m, y = (a + b) / 2, 88 + s * 30
                f.path(f"M{m - 4 * d} {y - 9}L{m + 6 * d} {y}L{m - 4 * d} {y + 9}", "l")
        c, r = (446, 92), 56
        p = [(c[0] + r * math.sin(2 * math.pi * i / 3), c[1] - r * math.cos(2 * math.pi * i / 3)) for i in range(3)]
        for i in range(3):
            for q, w, bend, col in ((p[(i + 1) % 3], .25, -26, "moss"), (p[(i + 2) % 3], 1 / 12, -10, "other")):
                x, y = p[i]
                dx, dy = q[0] - x, q[1] - y
                h = math.hypot(dx, dy)
                bend = -26 if col == "moss" else -8
                nx, ny = -dy / h * bend * -1, dx / h * bend * -1
                a = (x + dx * .2 - nx * .6, y + dy * .2 - ny * .6)
                b = (x + dx * .8 - nx * .6, y + dy * .8 - ny * .6)
                m = ((x + q[0]) / 2 - nx * 1.2, (y + q[1]) / 2 - ny * 1.2)
                f.path(f"M{n1(a[0])} {n1(a[1])}Q{n1(m[0])} {n1(m[1])} {n1(b[0])} {n1(b[1])}", "l", f' style="stroke:var(--{col});stroke-width:{n1(1 + 28 * w)}"')
                t = ((a[0] + 2 * m[0] + b[0]) / 4, (a[1] + 2 * m[1] + b[1]) / 4)
                ex, ey = dx / h, dy / h
                f.path("M" + "L".join(f"{n1(t[0] - 5 * ex + s * 8 * ey + (0 if s else 11 * ex))} {n1(t[1] - 5 * ey - s * 8 * ex + (0 if s else 11 * ey))}" for s in (1, 0, -1)), "l")
        for i in range(3):
            f.dot(*p[i], "wash", 14)
            f.text(p[i][0], p[i][1] + 5, str(i), size=14)

if reading(D + "first.last-hour"):
    with Fig("cut", 190) as f:
        RING = {h: f' style="fill:var(--air);stroke:var(--{c})"' for h, c in ((5, "moss"), (6, "other"), (7, "moss"))}
        c, r = (128, 74), 58
        P = lambda h: (c[0] + r * math.sin(math.pi * h / 6), c[1] - r * math.cos(math.pi * h / 6))
        for h in range(1, 13):
            x, y = P(h)
            if h in (5, 6, 7):
                f.path(f"M{n1(x - 11)} {n1(y)}a11 11 0 1 0 22 0a11 11 0 1 0 -22 0", "l", RING[h])
            f.text(x, y + 5, str(h), size=13)
        for i, h in enumerate([6, 5, 4, 3, 2, 1, 12, 11, 10, 9, 8, 7]):
            x = 17 + 20.2 * i
            if h in (5, 6, 7):
                f.path(f"M{n1(x - 10)} 166a10 10 0 1 0 20 0a10 10 0 1 0 -20 0", "l", RING[h])
            f.text(x, 171, str(h), size=12)

if reading(D + "shuffle.lowest-card"):
    with Fig("heaps", 150) as f:
        mu, nu = [6, 9, 7, 4, 2, 1, 1], [1, 2, 4, 7, 8, 5, 3]
        assert sum(mu) == sum(nu) == 30
        for i, (a, b) in enumerate(zip(mu, nu)):
            x, w, u = 24 + 30 * i, 29, 13
            lo, hi = min(a, b), max(a, b)
            f.raw(f'<rect class="wash" x="{x}" y="{130 - u * lo}" width="{w}" height="{u * lo}"/>')
            f.raw(f'<rect x="{x}" y="{130 - u * hi}" width="{w}" height="{u * (hi - lo)}" style="fill:var(--{"moss" if a > b else "other"});fill-opacity:.75"/>')
        f.line(18, 130, 240, 130, "h")
    # The exact distance after k moves, from the reversed shuffle: m different cards have been touched, they lie in any order.
    def distance(n, last):
        p, out = [1.0] + [0.0] * n, []
        for k in range(last + 1):
            r = d = 0.0
            inv = 1.0
            for L in range(n + 1):
                r = (r / L if L else 0) + p[n - L]
                inv = inv / L if L else 1.0
                if L:
                    d += (1 - (1 / (L + 1) if L < n else 0)) * max(r - inv, 0)
            out.append(d)
            p = [p[m] * m / n + (p[m - 1] * (n - m + 1) / n if m else 0) for m in range(n + 1)]
        return out
    assert abs(distance(4, 3)[3] - 0.3125) < 1e-9
    with Fig("cutoff", 200, 560) as f:
        X, Y = lambda s: 40 + 255 * s, lambda d: 168 - 144 * d
        f.line(40, 168, 550, 168, "h")
        f.line(40, 168, 40, 18, "h")
        for s, t in ((0, "0"), (.5, "½"), (1, "1"), (1.5, "1½")):
            f.text(X(s), 188, t, size=13)
        f.text(26, Y(1) + 5, "1", size=13)
        f.text(26, Y(0) + 5, "0", size=13)
        for n, c, at in ((13, "ink-4", .62), (52, "other", .38), (1000, "moss", .14)):
            N = n * math.log(n)
            step = max(1, round(N / 90))
            d = distance(n, int(1.95 * N))
            pts = [(k / N, d[k]) for k in range(0, len(d), step)]
            f.path("M" + "L".join(f"{n1(X(s))} {n1(Y(v))}" for s, v in pts), "l", f' style="stroke:var(--{c});stroke-width:2.2{";stroke-dasharray:2 5;stroke-linecap:round" if n == 13 else ""}"')
        for i, (n, c) in enumerate((("13 cards", "ink-4"), ("52 cards", "other"), ("1000 cards", "moss"))):
            f.path(f"M430 {40 + 24 * i}h26", "l", f' style="stroke:var(--{c});stroke-width:2.2{";stroke-dasharray:2 5;stroke-linecap:round" if i == 0 else ""}"')
            f.text(466, 45 + 24 * i, n, "start", 13)

if reading(D + "slowest.last-memory"):
    with Fig("waves", 250, 560) as f:
        n = 11
        for r, k in enumerate((1, 2, 5)):
            lam = math.cos(2 * math.pi * k / n)
            for col, t in enumerate((0, 5)):
                x0, y0 = 40 + 280 * col, 46 + 76 * r
                f.line(x0 - 8, y0, x0 + 228, y0, "h")
                for x in range(n):
                    v = lam ** t * math.cos(2 * math.pi * k * x / n)
                    f.path(f"M{n1(x0 + 22 * x)} {y0}V{n1(y0 - 30 * v)}", "l", MOSS if v > 0 else WARM)
                    f.dot(x0 + 22 * x, y0 - 30 * v, "a" if v > 0 else "b", 3.4)
        f.text(150, 244, "now", size=13)
        f.text(430, 244, "after 5 steps", size=13)

if reading(D + "sample.hundred-cells"):
    with Fig("swap", 216) as f:
        INK = {"red": "#c0453a", "blue": "#3f6fb0"}
        for g, (ox, v) in enumerate(((14, "red"), (138, "blue"))):
            for i in range(4):
                f.line(ox + 35 * i, 12, ox + 35 * i, 117, "h")
                f.line(ox, 12 + 35 * i, ox + 105, 12 + 35 * i, "h")
            f.raw(f'<circle cx="{ox + 52.5}" cy="64.5" r="12" style="fill:{INK[v]}"/>')
            f.text(ox + 87.5, 69.5, "_u_", size=15)
            f.text(ox + 52.5, 136, ("first grid", "second grid")[g], size=13)
        for j, (p, q, note) in enumerate((("red", "blue", "both refuse"), ("blue", "red", "may differ"))):
            y = 162 + 30 * j
            f.raw(f'<circle cx="52" cy="{y}" r="9" style="fill:{INK[p]}"/>')
            f.arrow(66, y, 100, y, cut=(2, 2))
            f.raw(f'<circle cx="114" cy="{y}" r="9" style="fill:{INK[q]}"/>')
            f.text(134, y + 5, note, "start", 13)

if reading(D + "past.two-rooms"):
    with Fig("orders", 210, 560) as f:
        T, H = (1, 0), (0, 0)
        for row, maps in enumerate(((T, T, H), (H, T, T))):
            x0, dx = 150, 90
            y = lambda s: 34 + 100 * row + 42 * s
            at = [0, 1]
            for k, m in enumerate(maps):
                for s in (0, 1):
                    f.arrow(x0 + dx * k, y(s), x0 + dx * (k + 1), y(m[s]), k="h", cut=(9, 9))
                for w, c in ((0, MOSS), (1, WARM)):
                    a, b = at[w], m[at[w]]
                    f.path(f"M{x0 + dx * k + 7} {n1(y(a) + (b - a) * 3)}L{x0 + dx * (k + 1) - 7} {n1(y(b) - (b - a) * 3)}", "l", c)
                f.text(x0 + dx * (k + .5), y(0) - 14, "heads" if m == H else "tails", size=13)
                at = [m[s] for s in at]
            assert at[0] == at[1]
            for k in range(4):
                for s in (0, 1):
                    f.dot(x0 + dx * k, y(s), "a" if k == 3 and at[0] == s else "wash", 7)
            f.text(x0 - 26, y(0) + 5, "1", size=13)
            f.text(x0 - 26, y(1) + 5, "2", size=13)
            if row == 0:
                f.text(500, y(.5) + 5, "next toss here", size=13)
                f.path(f"M{x0 + 278} {n1(y(.5))}h26", "h", DASH)
            else:
                f.text(58, y(.5) + 5, "next toss here", size=13)
