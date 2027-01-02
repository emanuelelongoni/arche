"""Draw the figures of the readings on the alternating groups. Positions are computed from the mathematics.

    python3 tools/reading_figures_alternating.py [name of a reading, or a part of it]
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
    if WANTED in dev:
        df.HERE.mkdir(parents=True, exist_ok=True)
    return WANTED in dev


def perm(points, *cycles):
    """A permutation of the points as a dictionary, from its cycles."""
    p = {i: i for i in points}
    for c in cycles:
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return p


def mul(*ps):
    """The product, the factor on the right acting first."""
    out = dict(ps[-1])
    for p in reversed(ps[:-1]):
        out = {i: p[j] for i, j in out.items()}
    return out


inv = lambda p: {j: i for i, j in p.items()}


def place(k, n, cx, cy, r, start=0.0):
    """Place k of n on a circle, clockwise, beginning at the top."""
    a = 2 * math.pi * k / n + start
    return cx + r * math.sin(a), cy - r * math.cos(a)


def arc(f, x, y, u, up=True, k="l", flat=.42):
    """An arc from (x, y) to (u, y), above or below the row."""
    h = abs(u - x) * flat + 9
    f.path(f"M{n1(x)} {n1(y)}Q{n1((x + u) / 2)} {n1(y + (-1 if up else 1) * 1.7 * h)} {n1(u)} {n1(y)}", k)


def polygon(f, names, cx, cy, r, step=1, kind="a", off=15, start=0.0, bend=0, label=True, k="l"):
    """Points on a circle, each with an arrow to the one `step` places on."""
    n = len(names)
    pts = [place(i, n, cx, cy, r, start) for i in range(n)]
    for i in range(n):
        f.arrow(*pts[i], *pts[(i + step) % n], bend, k=k, cut=(7, 7))
    for i, p in enumerate(pts):
        f.dot(*p, kind)
        if label:
            x, y = place(i, n, cx, cy, r + off, start)
            f.text(x, y + 5, str(names[i]))
    return pts


if reading("dev.grp.renaming.three-cycle.hundred-cards"):
    P = range(1, 9)
    x, g, h = perm(P, (1, 2), (3, 4), (5, 6), (7, 8)), perm(P, (1, 2, 3)), perm(P, (1, 3, 5))
    con = lambda a, b: mul(a, b, inv(a))
    w = mul(con(g, x), inv(x))
    assert w == perm(P, (1, 3), (2, 4)) and mul(con(h, w), inv(w)) == perm(P, (1, 5, 3))

    with Fig("cancel", 128) as f:
        X = lambda i: 22 + 29 * (i - 1)
        y = con(g, x)
        for i in P:
            for p, up in ((x, True), (y, False)):
                if i < p[i]:
                    arc(f, X(i), 64 + (-9 if up else 9), X(p[i]), up, "h" if x[i] == y[i] else "l")
        for i in P:
            f.dot(X(i), 64, "a" if w[i] != i else "c")
            f.text(X(i), 14, str(i), size=12)
        f.text(246, 69, "…")
        f.text(178, 36, "_x_"); f.text(178, 104, "_gxg_⁻¹")

    with Fig("moves", 176) as f:
        uses = [con(g, x), x, con(h, x), con(mul(h, g), x)]
        # card[i] is the card that lies at place i
        rows, now = [], {i: i for i in P}
        rows.append(now)
        for u in uses:
            now = {u[i]: c for i, c in now.items()}
            rows.append(now)
        assert rows[-1] == {5: 1, 3: 5, 1: 3, 2: 2, 4: 4, 6: 6, 7: 7, 8: 8}
        for j, row in enumerate(rows):
            Y = 20 + 34 * j
            for i in range(1, 7):
                X = 46 + 34 * (i - 1)
                c = row[i]
                f.box(X - 12, Y - 13, 24, 26, "wash" if c in (1, 3, 5) else "h", r=5)
                f.text(X, Y + 5, str(c))
            f.text(14, Y + 5, str(j) if j else "", size=12)

    with Fig("five", 130) as f:
        a, b, c = (52, 92), (112, 38), (34, 24)
        xb, xc = (206, 52), (170, 112)
        for p, q in ((a, b), (b, c), (c, a)):
            f.arrow(*p, *q, 6)
        for p, q in ((b, xb), (xb, xc), (xc, b)):
            f.arrow(*p, *q, 6, k="h")
        for p, k in ((a, "a"), (b, "a"), (c, "a"), (xb, "c"), (xc, "c")):
            f.dot(*p, k)
        f.text(44, 112, "_a_"); f.text(120, 24, "_b_ = _x_(_a_)"); f.text(20, 20, "_c_")
        f.text(226, 46, "_x_(_b_)"); f.text(186, 128, "_x_(_c_)")

    with Fig("spare", 118) as f:
        polygon(f, ["_a_", "_b_", "_c_"], 76, 66, 36, bend=-12)
        f.dot(186, 42, "b"); f.dot(186, 90, "b")
        f.arrow(186, 42, 186, 90, 12); f.arrow(186, 90, 186, 42, 12)
        f.text(186, 28, "_p_"); f.text(186, 112, "_q_")

    with Fig("pairings", 78) as f:
        for j, pairs in enumerate((((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))):
            cx = 46 + 82 * j
            pts = [(cx - 20, 20), (cx + 20, 20), (cx + 20, 60), (cx - 20, 60)]
            for p, q in pairs:
                f.line(*pts[p], *pts[q])
            for i, p in enumerate(pts):
                f.dot(*p, "a")
                f.text(p[0] + (-12 if i in (0, 3) else 12), p[1] + (0 if i < 2 else 10), str(i + 1), size=12)

if reading("dev.grp.permutations.class-splitting-in-an.parcel-in-a-circle"):
    def mirrored(f, k, cx, cy, r, off=14):
        pts = [place(i, k, cx, cy, r) for i in range(k)]
        x = perm(range(k), tuple(range(k)))
        m = perm(range(k), *[(i, k - i) for i in range(1, (k + 1) // 2)])
        assert mul(m, x, inv(m)) == inv(x)
        for i in range(k):
            f.arrow(*pts[i], *pts[(i + 1) % k], -2 * (r - r * math.cos(math.pi / k)), k="h", cut=(6, 6), head=3.4)
        for i in range(1, (k + 1) // 2):
            f.line(*pts[i], *pts[k - i])
        for i, p in enumerate(pts):
            f.dot(*p, "c" if i == 0 else "a")
            u = place(i, k, cx, cy, r + off)
            f.text(u[0], u[1] + 5, str(i + 1), size=12)

    with Fig("mirror", 126) as f:
        for k, cx in ((5, 62), (7, 192)):
            f.raw(f'<path class="h" stroke-dasharray="2 4" d="M{cx} 4V122"/>')
            mirrored(f, k, cx, 66, 38)

    with Fig("onlookers", 126) as f:
        mirrored(f, 7, 76, 66, 40)
        f.dot(196, 44, "b"); f.dot(196, 88, "b"); f.line(196, 49, 196, 83)
        f.text(212, 49, "8", size=12); f.text(212, 93, "9", size=12)

    with Fig("halves", 118) as f:
        f.box(14, 12, 100, 94, r=22); f.box(142, 12, 100, 94, r=22)
        for j, y in enumerate((36, 60, 84)):
            f.dot(46 + 12 * (j % 2), y, "a"); f.dot(210 - 12 * (j % 2), y, "c")
            f.arrow(46 + 12 * (j % 2), y, 210 - 12 * (j % 2), y, 0 if j else -8, cut=(9, 9))
        f.text(34, 34, "_x_"); f.text(204, 26, "_txt_⁻¹", size=11.5)

    with Fig("star", 126) as f:
        polygon(f, list(range(1, 6)), 62, 68, 38, bend=-14)
        polygon(f, list(range(1, 6)), 192, 68, 38, step=2)
        s = perm(range(1, 6), (2, 3, 5, 4)); x = perm(range(1, 6), (1, 2, 3, 4, 5))
        assert mul(s, x, inv(s)) == mul(x, x)

if reading("dev.grp.permutations.normal-subgroups-of-sn.two-notes"):
    with Fig("towers", 178) as f:
        for cx, names in ((66, ["_S__n_", "_A__n_", "{_e_}"]), (190, ["_S_₄", "_A_₄", "_V_", "{_e_}"])):
            ys = [22 + 134 * i / (len(names) - 1) for i in range(len(names))]
            for a, b in zip(ys, ys[1:]):
                f.line(cx, a + 7, cx, b - 7)
            for y, s in zip(ys, names):
                f.dot(cx, y, "b" if s == "_V_" else "a")
                f.text(cx + 14, y + 5, s.replace("_S__n_", "_Sₙ_").replace("_A__n_", "_Aₙ_"), "start")

    with Fig("days", 96) as f:
        for j, pairs in enumerate((((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))):
            cx = 46 + 82 * j
            pts = [(cx - 20, 20), (cx + 20, 20), (cx + 20, 60), (cx - 20, 60)]
            for p, q in pairs:
                f.line(*pts[p], *pts[q])
            for i, p in enumerate(pts):
                f.dot(*p, "a")
                f.text(p[0] + (-12 if i in (0, 3) else 12), p[1] + (0 if i < 2 else 10), str(i + 1), size=12)
            f.text(cx, 90, ("12|34", "13|24", "14|23")[j], size=12)

if reading("dev.grp.renaming.values.three-values"):
    from itertools import permutations

    def values_of(terms):
        """The number of drawings that arise by permuting the five points. (a, b, 1) is a line, (a, b, 2) an arrow."""
        norm = lambda p: frozenset((min(p[a], p[b]), max(p[a], p[b]), 1) if k == 1 else (p[a], p[b], 2) for a, b, k in terms)
        return len({norm(p) for p in permutations(range(5))})

    L, A = lambda *e: [(a, b, 1) for a, b in e], lambda *e: [(a, b, 2) for a, b in e]
    ROUND = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    DRAWN = {1: [], 5: L((0, 1), (0, 2), (0, 3), (0, 4)), 10: L((2, 3)), 12: L(*ROUND), 15: L((4, 1), (3, 2)), 20: A((3, 2)), 24: A(*ROUND),
             30: L((2, 3)) + A((1, 0), (4, 0)), 40: A((0, 1), (1, 4), (4, 0), (3, 2)), 60: L((4, 0), (0, 1), (1, 2)), 120: A((4, 0), (0, 1), (1, 2))}
    for d, t in DRAWN.items():
        assert values_of(t) == d, (d, values_of(t))

    with Fig("sixteen", 300) as f:
        for j, d in enumerate(x for x in range(1, 121) if 120 % x == 0):
            cx, cy = 34 + 63 * (j % 4), 30 + 74 * (j // 4)
            f.text(cx, cy + 40, str(d), size=12.5)
            if d in (3, 4, 8):
                f.box(cx - 22, cy - 22, 44, 44, "h", r=8)
            elif d in (2, 6):
                f.text(cx, cy + 5, "Δ" if d == 2 else "ring · star", size=12 if d == 2 else 10.5)
            else:
                p = [place(i, 5, cx, cy, 20) for i in range(5)]
                for a, b, k in DRAWN[d]:
                    if k == 1:
                        f.line(*p[a], *p[b])
                    else:
                        f.arrow(*p[a], *p[b], cut=(3, 4), head=3)
                for q in p:
                    f.dot(*q, "a", 2.6)

    with Fig("cosets", 92) as f:
        for y, row in ((28, ("123", "231", "312")), (70, ("213", "132", "321"))):
            f.box(8, y - 19, 240, 34, "wash" if y == 28 else "h", r=10)
            for j, w in enumerate(row):
                sub = lambda c: "₁₂₃"[int(c) - 1]
                f.text(48 + 80 * j, y + 4, f"_x_{sub(w[0])}_x_{sub(w[1])}²_x_{sub(w[2])}³", size=13)

if reading("dev.grp.renaming.no-sign.endless-hotel"):
    with Fig("two-rows", 92) as f:
        X = lambda i: 30 + 21 * (i + 2)
        for k in range(0, 4):
            arc(f, X(2 * k), 40, X(2 * k + 1), True, "l" if k == 0 else "h", .3)
            if k:
                arc(f, X(2 * k), 56, X(2 * k + 1), False, "h", .3)
        for i in range(-2, 8):
            f.text(X(i), 53, str(i).replace("-", "−"), size=11.5)
        f.text(X(8), 53, "…"); f.text(12, 53, "…")

    with Fig("free", 124) as f:
        X = lambda i: 20 + 27 * (i - 1)
        for i in range(1, 9):
            f.line(X(i), 53, X(i), 80, "h")
            f.dot(X(i), 46, "a" if i % 4 in (1, 2) else "c"); f.dot(X(i), 87, "a" if i % 4 in (1, 2) else "c")
        for i in (1, 5):
            arc(f, X(i), 38, X(i + 1), True, flat=.2); arc(f, X(i), 95, X(i + 1), False, flat=.2)
        for i in range(1, 9):
            f.text(X(i) + 8, 62, "_a_" + "₁₂₃₄₅₆₇₈"[i - 1], size=11)
        f.text(X(9), 51, "…"); f.text(X(9), 92, "…")

    with Fig("mirrors", 124) as f:
        X = lambda k: 128 + 27 * k
        r, q = (lambda k: -k), (lambda k: 1 - k)
        assert all(q(r(k)) == k + 1 for k in range(-9, 9))
        for k in range(1, 4):
            h = 13 * k
            f.path(f"M{X(-k)} 50C{X(-k)} {50 - h} {X(k)} {50 - h} {X(k)} 50", "l")
            f.path(f"M{X(1 - k)} 72C{X(1 - k)} {72 + h} {X(k)} {72 + h} {X(k)} 72", "l")
        for k in range(-3, 5):
            f.text(X(k), 66, str(k).replace("-", "−"), size=12.5)
        f.text(20, 30, "_r_"); f.text(20, 106, "_r′_")

    with Fig("towers", 190) as f:
        for cx, names, steps in ((52, ["_S__n_", "_A__n_", "{_e_}"], ["2", "_n_!/2"]), (160, ["Sym", "FSym", "FAlt", "{_e_}"], ["∞", "2", "∞"])):
            ys = [20, 80, 170] if len(names) == 3 else [20, 98, 124, 170]
            if len(names) == 3:
                ys = [20, 50, 170]
            for a, b, s in zip(ys, ys[1:], steps):
                f.line(cx, a + 7, cx, b - 7)
                f.text(cx - 8, (a + b) / 2 + 5, s, "end", size=12)
            for y, s in zip(ys, names):
                f.dot(cx, y, "a")
                f.text(cx + 14, y + 5, s.replace("_S__n_", "_Sₙ_").replace("_A__n_", "_Aₙ_"), "start")

if WANTED in "pages":
    from itertools import combinations

    df.HERE = DEVS / "dev.grp.renaming.three-cycle.hundred-cards/figures"
    with Fig("a5-class-sums", 96) as f:
        X = lambda k: 14 + 228 * k / 60
        sums = {1 + sum(c) for r in range(5) for c in combinations((12, 12, 15, 20), r)}
        f.line(X(0), 48, X(60), 48, "h")
        for s in sorted(sums):
            f.line(X(s), 48, X(s), 32)
            f.dot(X(s), 30, "a" if 60 % s == 0 else "c", 3.4)
        for d in (k for k in range(1, 61) if 60 % k == 0):
            f.line(X(d), 48, X(d), 64)
            f.dot(X(d), 66, "a" if d in sums else "b", 3.4)
        f.text(X(1), 17, "1", size=12); f.text(X(60), 17, "60", size=12)
        f.text(128, 17, "sums", size=12); f.text(128, 88, "divisors", size=12)
