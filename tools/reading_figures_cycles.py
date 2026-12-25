"""Draw the figures of the readings on the cycles of a permutation. Positions are computed from the mathematics.

    python3 tools/reading_figures_cycles.py [name of a reading, or a part of it]
"""
import math
import sys

import drill_figures as df

DEVS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1
WANTED = sys.argv[1] if len(sys.argv) > 1 else ""


def reading(dev):
    """Draw into this reading's folder. False if another reading was asked for."""
    df.HERE = DEVS / dev / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


def cycles(perm):
    """The cycles of a permutation of 0, ..., n-1, given as a list, fixed points included."""
    seen, out = set(), []
    for i in range(len(perm)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                seen.add(j); c.append(j); j = perm[j]
            out.append(c)
    return out


def shuffle(n):
    """The perfect shuffle of n cards that keeps the top card on top: place i goes to shuffle(n)[i]."""
    return [2 * i if i < n // 2 else 2 * i - (n - 1) for i in range(n)]


def place(k, n, cx, cy, r, start=0.0):
    """Place k of n on a circle, clockwise, beginning at the top."""
    a = 2 * math.pi * k / n + start
    return cx + r * math.sin(a), cy - r * math.cos(a)


def ring(f, names, cx, cy, r, kind="a", step=1, start=0.0, off=15, size=None, bend=None, label=True):
    """Points on a circle, each with an arrow to the one `step` places on; the names stand outside."""
    n = len(names)
    pts = [place(k, n, cx, cy, r, start) for k in range(n)]
    for k in range(n):
        q = pts[(k + step) % n]
        gap = 8 if r > 24 else 7
        f.arrow(*pts[k], *q, bend if bend is not None else -2 * (r - r * math.cos(math.pi / n)), cut=(gap, gap))
    for k, p in enumerate(pts):
        f.dot(*p, kind if isinstance(kind, str) else kind[k])
        if label:
            x, y = place(k, n, cx, cy, r + off, start)
            f.text(x, y + 5, str(names[k]), size=size)
    return pts


if reading("dev.grp.permutations.cycle-decomposition.eight-shuffles"):
    s8 = shuffle(8)
    assert cycles(s8) == [[0], [1, 2, 4], [3, 6, 5], [7]]

    with Fig("deck", 226) as f:
        y = lambda i: 24 + 27 * i
        for i in range(8):
            k = "a" if i < 4 else "c"
            f.path(f"M80 {y(i)}C128 {y(i)} 128 {y(s8[i])} 176 {y(s8[i])}", "l" if i < 4 else "h")
        for i in range(8):
            f.dot(76, y(i), "a" if i < 4 else "c"); f.dot(180, y(s8[i]), "a" if i < 4 else "c")
            f.text(58, y(i) + 5, str(i)); f.text(198, y(i) + 5, str(i))

    with Fig("eight", 128) as f:
        for c, cx in (([1, 2, 4], 50), ([3, 6, 5], 174)):
            assert all(s8[c[k]] == c[(k + 1) % 3] for k in range(3))
            ring(f, c, cx, 70, 30, "a")
        for x, name in ((112, 0), (236, 7)):
            f.dot(x, 78, "c"); f.loop(x, 78); f.text(x, 100, str(name))

    with Fig("tail", 112) as f:
        x = (24, 70, 122, 186, 186)
        P = [(28, 60), (74, 60), (124, 60), (172, 28), (216, 60), (172, 92)]
        for i in range(5):
            f.arrow(*P[i], *P[i + 1], -6 if i >= 2 else 0)
        f.arrow(*P[5], *P[2], -6, k="x")
        for i, p in enumerate(P):
            f.dot(*p, "b" if i == 2 else "a")
        f.text(28, 84, "_x_"); f.text(74, 84, "_σ_(_x_)")

    with Fig("together", 92) as f:
        X = lambda k: 62 + 29 * k
        for k in range(7):
            f.text(X(k), 86, str(k))
            for j, l in enumerate((2, 3)):
                f.dot(X(k), 22 + 34 * j, "a" if k % l == 0 else "c")
        f.text(26, 27, "(1 2)", size=13); f.text(26, 61, "(3 4 5)", size=13)
        f.path("M48 22H50M48 56H50", "h")

    with Fig("six", 118) as f:
        ring(f, list(range(1, 7)), 62, 60, 34)
        pts = [place(k, 6, 192, 60, 34) for k in range(6)]
        for k in range(6):
            f.arrow(*pts[k], *pts[(k + 2) % 6], 0, k="l" if k % 2 == 0 else "h", cut=(8, 8))
        for k, p in enumerate(pts):
            f.dot(*p, "a" if k % 2 == 0 else "c")
            x, y = place(k, 6, 192, 60, 49)
            f.text(x, y + 5, str(k + 1))

    with Fig("ring", 188) as f:
        s52 = shuffle(52)
        c = cycles(s52)[1]
        assert c == [1, 2, 4, 8, 16, 32, 13, 26] and all(s52[j] == 2 * j % 51 for j in c)
        ring(f, c, 128, 94, 58, off=19)

if reading("dev.grp.permutations.conjugacy-is-cycle-type.other-names"):
    t = shuffle(8)

    with Fig("square", 132) as f:
        # Anna's 1 goes to 2; Clara calls the places 0 and 1.
        P = {"a": (62, 34), "ta": (190, 34), "sa": (62, 100), "sta": (190, 100)}
        for p, q in (("a", "ta"), ("sa", "sta"), ("a", "sa"), ("ta", "sta")):
            f.arrow(*P[p], *P[q])
        for k, p in P.items():
            f.dot(*p, "a" if k in ("a", "ta") else "b")
        f.text(48, 28, "_a_"); f.text(206, 28, "_τ_(_a_)"); f.text(44, 118, "_σ_(_a_)"); f.text(208, 118, "_σ_(_τ_(_a_))")
        f.text(126, 26, "_τ_"); f.text(126, 118, "_ρ_"); f.text(50, 72, "_σ_"); f.text(202, 72, "_σ_")

    with Fig("clara", 132) as f:
        sigma = dict(zip((1, 2, 4, 3, 6, 5, 0, 7), range(8)))
        rho = {0: 1, 1: 2, 2: 0, 3: 4, 4: 5, 5: 3, 6: 6, 7: 7}
        assert all(rho[sigma[i]] == sigma[t[i]] for i in range(8))
        for c, cx in (([1, 2, 4], 62), ([3, 6, 5], 190)):
            assert all(t[c[k]] == c[(k + 1) % 3] for k in range(3))
            ring(f, c, cx, 74, 40)
            for k in range(3):
                x, y = place(k, 3, cx, 74, 23)
                f.raw(f'<text class="b" x="{n1(x)}" y="{n1(y + 5)}" text-anchor="middle">{sigma[c[k]]}</text>')

    with Fig("fillings", 124) as f:
        spell = ["(1 2)(3 4)", "(2 1)(3 4)", "(1 2)(4 3)", "(2 1)(4 3)", "(3 4)(1 2)", "(3 4)(2 1)", "(4 3)(1 2)", "(4 3)(2 1)"]
        assert len(set(spell)) == 8
        for i, s in enumerate(spell):
            f.text(70 + 116 * (i // 4), 24 + 28 * (i % 4), s)
        f.path("M128 8V116", "h")

    with Fig("ben", 128) as f:
        A, B = [1, 2, 4], [6, 5, 3]
        assert all(t[c[k]] == c[(k + 1) % 3] for c in (A, B) for k in range(3)) and all(a + b == 7 for a, b in zip(A, B))
        for k in range(3):
            p, q = place(k, 3, 58, 72, 32), place(k, 3, 194, 72, 32)
            lift = (0, -14, 34)[k]
            f.path(f"M{n1(p[0] + 6)} {n1(p[1] + lift / 6)}Q126 {n1(p[1] + lift * 1.6)} {n1(q[0] - 6)} {n1(q[1] + lift / 6)}", "h", ' stroke-dasharray="3 4"')
        for c, cx in ((A, 58), (B, 194)):
            ring(f, c, cx, 72, 32, label=False)
            for k in range(3):
                x, y = place(k, 3, cx, 72, 32)
                f.text(x + (0, 9, -9)[k], y + (-10, 18, 18)[k], str(c[k]))

    with Fig("cables", 104) as f:
        for x, w, name in ((52, 34, "_S_"), (150, 60, "_P_")):
            f.box(x, 14, w, 76, "wash", 8); f.text(x + w / 2, 57, name)
        f.arrow(8, 34, 52, 34, cut=(0, 2)); f.arrow(86, 34, 150, 34, cut=(0, 2))
        f.arrow(150, 70, 86, 70, cut=(0, 2)); f.arrow(52, 70, 8, 70, cut=(0, 2))

if reading("dev.grp.permutations.sign.twenty-five-exchanges"):
    with Fig("four", 196) as f:
        steps = [(0, 2), (0, 1), (1, 2), (0, 1)]
        xs, y0, h = (110, 160, 210), 24, 38
        at = [0, 1, 2]
        for r, (p, q) in enumerate(steps):
            to = [q if a == p else p if a == q else a for a in at]
            for k in range(3):
                x, u, y, v = xs[at[k]], xs[to[k]], y0 + r * h, y0 + (r + 1) * h
                f.path(f"M{x} {y}C{x} {y + h / 2} {u} {y + h / 2} {u} {v}", "l" if at[k] != to[k] else "h")
            f.text(46, y0 + r * h + h / 2 + 5, f"{p + 1} and {q + 1}", size=13)
            at = to
        assert at == [0, 1, 2]
        for r in range(5):
            pos = [0, 1, 2]
            for p, q in steps[:r]:
                pos = [q if a == p else p if a == q else a for a in pos]
            for k in range(3):
                f.dot(xs[pos[k]], y0 + r * h, "abc"[k])

    with Fig("cut", 136) as f:
        old = {0: 1, 1: 2, 2: 3, 3: 4, 4: 5, 5: 0}
        new = {**old, 0: old[3], 3: old[0]}
        for m, cx in ((old, 64), (new, 192)):
            for i, j in m.items():
                p, q = place(i, 6, cx, 68, 42), place(j, 6, cx, 68, 42)
                f.arrow(*p, *q, -11 if m[i] == old[i] else 0, k="l" if i in (0, 3) else "h")
            for i in range(6):
                f.dot(*place(i, 6, cx, 68, 42), "a" if i in (0, 3) else "c")
            f.text(cx, 14, "_a_"); f.text(cx, 132, "_b_")

    with Fig("crossings", 112) as f:
        row = [3, 1, 4, 2]
        for i, v in enumerate(row):
            f.line(48 + 54 * i, 26, 48 + 54 * (v - 1), 86)
        for i, v in enumerate(row):
            f.dot(48 + 54 * i, 24, "a"); f.dot(48 + 54 * i, 88, "a")
            f.text(48 + 54 * i, 13, str(i + 1)); f.text(48 + 54 * i, 108, str(i + 1))

    with Fig("board", 172) as f:
        s, x0, y0 = 38, 52, 10
        tiles = list(range(1, 14)) + [15, 14]
        for i in range(16):
            r, c = divmod(i, 4)
            if (r + c) % 2:
                f.box(x0 + c * s, y0 + r * s, s, s, "wash", 0)
            if i < 15:
                f.text(x0 + c * s + s / 2, y0 + r * s + s / 2 + 5, str(tiles[i]))
        for k in range(5):
            f.line(x0, y0 + k * s, x0 + 4 * s, y0 + k * s, "h"); f.line(x0 + k * s, y0, x0 + k * s, y0 + 4 * s, "h")


def both(f, p, q, bend=0.0, k="l"):
    """Two things that exchange: an arrow in each direction."""
    f.arrow(*p, *q, bend, k=k); f.arrow(*q, *p, -bend if bend else 0, k=k)


if reading("dev.grp.permutations.transposition-graph.five-chairs"):
    with Fig("table", 142) as f:
        for cx, name in ((58, "exchange"), (198, "on")):
            pts = [place(i, 5, cx, 74, 38) for i in range(5)]
            if name == "on":
                for i in range(5):
                    f.arrow(*pts[i], *pts[(i + 1) % 5], -16)
            else:
                both(f, pts[0], pts[1], -10)
            for i in range(5):
                f.dot(*pts[i], "c" if name == "exchange" and i > 1 else "a")
                x, y = place(i, 5, cx, 74, 53); f.text(x, y + 5, str(i + 1))

    with Fig("drawing", 116) as f:
        for x0, lines in ((30, [(0, 1), (1, 2), (1, 3)]), (158, [(0, 1), (1, 2), (0, 2)])):
            pts = [(x0, 28), (x0 + 68, 28), (x0, 88), (x0 + 68, 88)]
            for a, b in lines:
                f.line(*pts[a], *pts[b])
            for i, p in enumerate(pts):
                f.dot(*p, "a"); f.text(p[0] + (-13 if i % 2 == 0 else 13), p[1] + 5, str(i + 1))

    with Fig("opposite", 132) as f:
        for cx, people in ((56, "ABCD"), (194, "DABC")):
            pts = [place(i, 4, cx, 66, 38) for i in range(4)]
            for a, b in ((0, 2), (1, 3)):
                f.line(*pts[a], *pts[b], "l" if "A" in (people[a], people[b]) else "h")
            for i in range(4):
                f.dot(*pts[i], "a" if people[i] in "AC" else "c")
                x, y = place(i, 4, cx, 66, 52); f.text(x, y + 5, f"_{people[i]}_")

    with Fig("star", 136) as f:
        for cx, n in ((56, 5), (188, 4)):
            pts = [place(i, n, cx, 72, 40) for i in range(n)]
            i, seen = 0, set()
            while i not in seen:
                seen.add(i); f.arrow(*pts[i], *pts[(i + 2) % n], -9 if n == 4 else 0); i = (i + 2) % n
            for j in range(n):
                f.dot(*pts[j], "a" if j in seen else "c")
                x, y = place(j, n, cx, 72, 54); f.text(x, y + 5, str(j + 1))

    with Fig("tree", 104) as f:
        pts = [(48, 24), (48, 82), (100, 53), (156, 53), (208, 24), (208, 82)]
        for a, b in ((0, 2), (1, 2), (2, 3), (3, 4), (3, 5)):
            f.line(*pts[a], *pts[b])
        for i, p in enumerate(pts):
            f.dot(*p, "a")
            f.text(p[0] + (-14 if p[0] < 60 else 14 if p[0] > 200 else 0), p[1] + (5 if p[0] < 60 or p[0] > 200 else -11), str(i + 1))

if reading("dev.grp.permutations.average-number-of-cycles.hundred-boxes"):
    with Fig("boxes", 120) as f:
        name = [4, 1, 8, 6, 5, 2, 3, 7]
        x = 57
        for c in sorted(cycles([v - 1 for v in name]), key=len, reverse=True):
            r = {4: 34, 3: 28, 1: 0}[len(c)]
            if r:
                ring(f, [i + 1 for i in c], x, 62, r, start=0, off=14)
            else:
                f.dot(x, 62, "a"); f.loop(x, 62); f.text(x, 62 + 20, str(c[0] + 1))
            x += {4: 100, 3: 74, 1: 0}[len(c)]

    with Fig("under", 120) as f:
        m = 4
        X = lambda t: 24 + (t - 3.4) * 41
        Y = lambda v: 100 - 300 * v
        for k in range(m + 1, 2 * m + 1):
            f.box(X(k - 1), Y(1 / k), X(k) - X(k - 1), Y(0) - Y(1 / k), "wash", 0)
            f.line(X(k - 1), Y(1 / k), X(k), Y(1 / k), "h")
        for k in range(m, 2 * m + 1):
            f.line(X(k), Y(0), X(k), Y(1 / max(k, m + 1)), "h")
        f.path("M" + "L".join(f"{n1(X(t / 20))} {n1(Y(20 / t))}" for t in range(73, 174, 2)), "l")
        f.line(X(3.5), Y(0), X(8.7), Y(0), "l")
        f.text(X(4), 116, "_m_"); f.text(X(8), 116, "2_m_")

    with Fig("tables", 122) as f:
        for cx, names in ((62, [1, 3]), (150, [2]), (222, [])):
            f.box(cx - 13, 47, 26, 26, "wash", 13)
            n = len(names)
            for i, v in enumerate(names):
                x, y = place(i, n, cx, 60, 27)
                f.dot(x, y, "a"); f.text(x, y - 11 if i == 0 else y + 20, str(v))
            for i in range(max(n, 1)):
                f.dot(*place(i + 0.5, max(n, 1), cx, 60, 27), "c")
