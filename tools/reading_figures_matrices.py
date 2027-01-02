"""Draw the figures of the readings on groups of matrices. Positions are computed from the mathematics.

    python3 tools/reading_figures_matrices.py [name of a reading, or a part of it]
"""
import itertools as it
import math

from reading_figures_linear import Fig, df, reading

if reading("dev.grp.linear.count.coin-tosses"):
    # The plane over the field with three elements: v = (1, 1), its multiples, and what is left.
    with Fig("avoid", 170) as f:
        v = (1, 1)
        span = {tuple(c * x % 3 for x in v) for c in range(3)}
        assert len(span) == 3
        for x, y in it.product(range(3), repeat=2):
            px, py = 74 + 54 * x, 132 - 46 * y
            f.dot(px, py, "c" if (x, y) in span else "a", 7)
            if (x, y) == v:
                f.text(px + 13, py + 5, "_v_", "start")
            if (x, y) == (0, 0):
                f.text(px - 14, py + 5, "0", "end")
        f.text(128, 164, "hollow: forbidden for the second vector", size=11.5)

    # The chance 2^(k-10) that column k + 1 spoils an independent list.
    with Fig("danger", 142) as f:
        n, x0, y0, h = 10, 20, 112, 180
        for k in range(n):
            p = 2.0 ** (k - n)
            x = x0 + 22 * k
            f.raw(f'<rect class="a" x="{x}" y="{df.n1(y0 - max(p * h, .8))}" width="15" height="{df.n1(max(p * h, .8))}"/>')
            f.text(x + 7.5, y0 + 15, str(k + 1), size=11.5)
        f.line(x0 - 5, y0, x0 + 222, y0, "h")
        f.text(x0 + 22 * 9 + 7.5, y0 - .5 * h - 6, "½", size=12)
        f.text(x0 + 22 * 8 + 3, y0 - .25 * h - 6, "¼", size=12)
        f.text(128, 140, "the number of the column", size=11.5)

    # Squares whose dark part is the share of the invertible matrices.
    with Fig("shares", 96) as f:
        p = 1
        for n in range(1, 7):
            p *= 1 - 2.0 ** -n
            x, s = 10 + 41 * (n - 1), 33
            f.raw(f'<rect class="wash" x="{x}" y="22" width="{s}" height="{s}"/>')
            t = s * math.sqrt(p)
            f.raw(f'<rect class="a" x="{x}" y="{df.n1(22 + s - t)}" width="{df.n1(t)}" height="{df.n1(t)}"/>')
            f.text(x + s / 2, 74, str(n), size=12)
        f.text(128, 92, "dark: the invertible ones", size=11.5)

if reading("dev.grp.linear.slides.turned-square"):
    # (u, v), (u + v, v), (u + v, -u), (v, -u), each as a parallelogram with its two arrows.
    with Fig("four", 232) as f:
        add = lambda p, q: (p[0] + q[0], p[1] + q[1])
        neg = lambda p: (-p[0], -p[1])
        u, v = (1, 0), (0, 1)
        steps = [(u, v), (add(u, v), v), (add(u, v), neg(u)), (v, neg(u))]
        s = 40
        for (p, q), (ox, oy), name in zip(steps, ((24, 82), (152, 100), (78, 190), (206, 190)), ("_u_, _v_", "_u_ + _v_, _v_", "_u_ + _v_, −_u_", "_v_, −_u_")):
            assert p[0] * q[1] - p[1] * q[0] == 1
            at = lambda w: (ox + s * w[0], oy - s * w[1])
            c = [at((0, 0)), at(p), at(add(p, q)), at(q)]
            f.path("M" + "L".join(f"{x} {y}" for x, y in c) + "Z", "wash")
            f.arrow(*at((0, 0)), *at(p), cut=(0, 0), k="l", head=5)
            f.arrow(*at((0, 0)), *at(q), cut=(0, 0), k="l", head=5)
            f.dot(*at(p), "a", 4.2); f.dot(*at(q), "c", 4.2)
            f.text((min(x for x, _ in c) + max(x for x, _ in c)) / 2, oy + 24, name)

    # e1 is fixed, e2 and e1 + e2 change places.
    with Fig("three", 120) as f:
        f.dot(48, 66, "a", 6); f.dot(128, 66, "b", 6); f.dot(208, 66, "b", 6)
        f.loop(48, 62)
        f.arrow(128, 66, 208, 66, -34, cut=(10, 10)); f.arrow(208, 66, 128, 66, -34, cut=(10, 10))
        for x, t in ((48, "_e_₁"), (128, "_e_₂"), (208, "_e_₁ + _e_₂")):
            f.text(x, 108, t)

if reading("dev.grp.linear.lines.fourth-line"):
    # Three axes in an oblique view. Left: the fourth line is e1 + e2. Right: e1 + e2 + e3.
    with Fig("plane", 156) as f:
        E = ((-.62, -.42), (1, -.12), (0, 1))
        s = 41
        for ox, w, name in ((66, (1, 1, 0), "_e_₁ + _e_₂"), (194, (1, 1, 1), "_e_₁ + _e_₂ + _e_₃")):
            P = lambda c: (ox + s * sum(a * e[0] for a, e in zip(c, E)), 74 - s * sum(a * e[1] for a, e in zip(c, E)))
            c = [P(t) for t in ((1, 1, 0), (1, -1, 0), (-1, -1, 0), (-1, 1, 0))]
            f.path("M" + "L".join(f"{df.n1(x)} {df.n1(y)}" for x, y in c) + "Z", "wash")
            for i in range(3):
                a = [0, 0, 0]; a[i] = 1.2
                f.line(*P(a), *P([-t for t in a]), "l")
            f.raw(f'<path d="M{df.n1(P([1.1 * t for t in w])[0])} {df.n1(P([1.1 * t for t in w])[1])}L{df.n1(P([-1.1 * t for t in w])[0])} {df.n1(P([-1.1 * t for t in w])[1])}" fill="none" stroke="var(--canopy)" stroke-width="2.4"/>')
            if w[2]:
                f.line(*P((1.1, 1.1, 1.1)), *P((1.1, 1.1, 0)), "h"); f.dot(*P((1.1, 1.1, 0)), "c", 3)
            f.dot(*P([1.1 * t for t in w]), "a", 4)
            f.text(ox, 150, name)

if reading("dev.grp.linear.normal-form.moved-off-its-line"):
    # v, gv and g²v = -v + 3 gv for g = (2 1; 1 1)
    with Fig("square", 196) as f:
        g = lambda p: (2 * p[0] + p[1], p[0] + p[1])
        v = (1, -1); w = g(v); u = g(w)
        assert u == (-v[0] + 3 * w[0], -v[1] + 3 * w[1]), (v, w, u)
        s = 58
        P = lambda p: (60 + s * p[0], 100 - s * p[1])
        for a in range(-1, 2):
            f.line(*P((v[0] * a - 0 * w[0], v[1] * a)), *P((v[0] * a + 3 * w[0], v[1] * a + 3 * w[1])), "h")
        for b in range(0, 4):
            f.line(*P((-v[0] + b * w[0], -v[1] + b * w[1])), *P((v[0] + b * w[0], v[1] + b * w[1])), "h")
        for p, k, name, dx, dy in ((v, "a", "_v_", 12, 14), (w, "b", "_gv_", 10, 18), (u, "c", "_g_²_v_", 8, -10)):
            f.arrow(*P((0, 0)), *P(p), cut=(0, 5), head=5)
            f.dot(*P(p), k, 5)
            f.text(P(p)[0] + dx, P(p)[1] + dy, name)

if reading("dev.grp.linear.commuting.three-lamps"):
    # The seven patterns on a circle, each with an arrow to its successor.
    with Fig("wheel", 246) as f:
        x, seen = (0, 0, 1), []
        while x not in seen:
            seen.append(x); x = (x[1], x[2], (x[0] + x[1]) % 2)
        assert len(seen) == 7 and x == seen[0]
        P = [(128 + 92 * math.sin(2 * math.pi * i / 7), 120 - 92 * math.cos(2 * math.pi * i / 7)) for i in range(7)]
        for i, (a, b) in enumerate(P):
            f.arrow(a, b, *P[(i + 1) % 7], cut=(27, 27))
        for p, (a, b) in zip(seen, P):
            for j, on in enumerate(p):
                f.dot(a + 13 * (j - 1), b, "a" if on else "c", 5)
