"""Draw the figures of the readings on classes that equations describe. What the figures state is computed.

    python3 tools/reading_figures_corners.py
"""
import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / f"dev.alg.corners.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- the same numbers with two boxes of tools
folder("names.zero-inverse")
with Fig("boxes", 214) as f:
    for y, tools in ((8, "_x_ + _y_,  0,  −_x_"), (116, "_x_ + _y_,  0,  −_x_,  _r_(_x_)")):
        f.text(128, y + 14, tools, size=15)
        f.box(10, y + 26, 236, 56)
        for i in range(-4, 5):
            half = i % 2
            f.dot(128 + 26 * i, y + 54, "c" if half else "a", 4.6)
        if y > 100:
            f.arrow(128 + 52, y + 54, 128 + 26, y + 54, bend=22)
    f.text(180, 206, "1", size=14); f.text(154, 206, "½", size=14)

# ---------------------------------------------------------------- the lists as steps
folder("lists.in-the-long-run")
with Fig("stairs", 196) as f:
    for n in range(1, 7):
        f.text(56 + 32 * n, 20, f"_E_{'₁₂₃₄₅₆'[n - 1]}", size=15)
    # member m obeys every list from the m-th on; what it does before is an example
    early = {1: (), 2: (), 3: (1,), 4: (2,)}
    for m, more in early.items():
        y = 24 + 32 * m
        f.text(34, y + 5, f"_A_{'₁₂₃₄'[m - 1]}", size=15)
        for n in range(1, 7):
            f.dot(56 + 32 * n, y, "a" if n >= m or n in more else "c", 5.4)
    f.path("M10 172H246", "h")
    f.text(34, 189, "outside", size=14)
    for n in range(1, 7):
        f.dot(56 + 32 * n, 184, "b" if n in (1, 3) else "c", 5.4)
import math
with Fig("cycle", 150) as f:
    # powers of an element with two powers before a cycle of five
    cx, cy, r = 176, 74, 46
    ring = [(cx - r * math.cos(2 * math.pi * i / 5), cy + r * math.sin(2 * math.pi * i / 5)) for i in range(5)]
    tail = [(24, 74), (76, 74)]
    way = tail + ring + ring[:1]
    for (x, y), (u, v) in zip(way, way[1:]):
        f.arrow(x, y, u, v, bend=0 if (x, y) in tail else 9)
    for i, (x, y) in enumerate(tail + ring):
        f.dot(x, y, "b" if i < 2 else "a")
    for (x, y), s in zip(tail, ("_x_", "_x_²")):
        f.text(x, y - 12, s, size=15)
    f.text(ring[0][0] + 14, ring[0][1] + 5, "_x_³", "start", size=15)

# ---------------------------------------------------------------- three corners, a Latin square, blocks
folder("fourth.missing-corner")
with Fig("stair", 214) as f:
    P = lambda m, n: (62 + 44 * m, 176 - 44 * n)
    for i in range(4):
        f.text(P(i, 0)[0], 204, str(i), size=14); f.text(30, P(0, i)[1] + 5, str(i), size=14)
    corners = [(0, 0), (0, 1), (1, 1)]
    f.path("M" + "L".join(f"{x} {y}" for x, y in (P(0, 0), P(0, 1), P(1, 1))))
    f.path("M" + "L".join(f"{x} {y}" for x, y in (P(0, 0), P(1, 0), P(1, 1))), "h")
    for m in range(4):
        for n in range(m, 4):
            f.dot(*P(m, n), "a" if (m, n) in corners else "b")
    f.dot(*P(1, 0), "x", 5.4)
    f.text(228, 204, "_m_", size=15); f.text(30, 22, "_n_", size=15)
with Fig("latin", 170) as f:
    op = lambda x, y: (-x - y) % 3
    for i in range(3):
        f.text(98 + 44 * i, 24, str(i), size=15); f.text(54, 61 + 44 * i, str(i), size=15)
        for j in range(3):
            f.box(79 + 44 * j, 37 + 44 * i, 38, 38, "wash" if op(i, j) == 0 else "h", 9)
            f.text(98 + 44 * j, 61 + 44 * i, str(op(i, j)), size=17)
    assert all({op(i, j) for j in range(3)} == {0, 1, 2} for i in range(3))
with Fig("blocks", 268) as f:
    R = {(n % 4, n % 6) for n in range(12)}
    assert len(R) == 12
    for y0, rows, cols in ((26, range(4), range(6)), (158, (0, 2, 1, 3), (0, 2, 4, 1, 3, 5))):
        for j, b in enumerate(cols):
            f.text(72 + 28 * j, y0 - 8, str(b), size=14)
        for i, a in enumerate(rows):
            f.text(42, y0 + 15 + 25 * i, str(a), size=14)
            for j, b in enumerate(cols):
                f.box(60 + 28 * j, y0 + 25 * i, 24, 21, "wash" if (a, b) in R else "h", 5)

# ---------------------------------------------------------------- the middle one, a cube, a chain
folder("vote.middle-one")
with Fig("middle", 150) as f:
    a, b, c = 118, 186, 70
    m = sorted((a, b, c))[1]
    for y, (l, r) in zip((34, 66, 98), ((52, 150), (98, 236), (28, 206))):
        assert sum(l <= p <= r for p in (a, b, c)) >= 2 and l <= m <= r
        f.box(l, y - 7, r - l, 14, r=7)
    for p, s in ((a, "_a_"), (b, "_b_"), (c, "_c_")):
        f.path(f"M{p} 18V116", "l" if p == m else "h")
        f.dot(p, 122, "a" if p == m else "c")
        f.text(p, 144, s, size=15)
with Fig("cube", 206) as f:
    at = lambda r: (44 + 112 * r[0] + 56 * r[1], 178 - 112 * r[2] - 40 * r[1])
    rows = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    for r in rows:
        for i in range(3):
            if not r[i]:
                s = tuple(1 if j == i else v for j, v in enumerate(r))
                f.line(*at(r), *at(s), "h")
    even = [r for r in rows if sum(r) % 2 == 0]
    for i in range(3):
        assert len({r[:i] + r[i + 1:] for r in even}) == 4
    for r in rows:
        x, y = at(r)
        f.dot(x, y, "a" if r in even else "c", 5.4)
        left = r[0] == 0
        f.text(x + (-9 if left else 10), y + (16 if r[2] == 0 and not r[1] else -8 if r[2] else 16), "".join(map(str, r)), "end" if left else "start", size=13)
with Fig("chain", 170) as f:
    f.box(12, 84, 232, 58)
    old = [(32, 113), (78, 40), (128, 26), (178, 40), (224, 113)]
    new = [(32, 113), (80, 104), (128, 122), (176, 104), (224, 113)]
    for way, k in ((old, "h"), (new, "l")):
        for p, q in zip(way, way[1:]):
            f.line(*p, *q, k)
    for i in range(1, 4):
        f.dot(*old[i], "c"); f.dot(*new[i], "b")
        f.text(old[i][0], old[i][1] - 10, f"_c_{'₁₂₃'[i - 1]}", size=14)
        f.text(new[i][0], new[i][1] + (20 if i != 2 else -12), f"_d_{'₁₂₃'[i - 1]}", size=14)
    f.dot(*old[0]); f.dot(*old[-1])
    f.text(32, 135, "_a_", size=15); f.text(224, 135, "_b_", size=15)
    f.text(128, 162, "the class of _a_ under _α_", size=14)

# ---------------------------------------------------------------- the eight elements, seven places, two lattices
folder("laws.square-and-quaternions")
with Fig("plane", 226) as f:
    # j^m with m = 0..3 outside, j^m (it) inside; multiplying by j from the left
    cx, cy = 128, 112
    for r, names, k in ((88, ("1", "_j_", "−1", "−_j_"), "a"), (42, ("_it_", "−_kt_", "−_it_", "_kt_"), "b")):
        p = [(cx + r * math.sin(math.pi / 2 * m), cy - r * math.cos(math.pi / 2 * m)) for m in range(4)]
        for m in range(4):
            f.arrow(*p[m], *p[(m + 1) % 4], bend=-r * .28)
        for m, (x, y) in enumerate(p):
            f.dot(x, y, k)
            out = r > 50
            dx = [0, 13, 0, -13][m] if out else [0, -10, 0, 10][m]
            dy = [-10, 5, 22, 5][m] if out else [19, 5, -10, 5][m]
            f.text(x + dx, y + dy, names[m], ["middle", "start", "middle", "end"][m] if out else ["middle", "end", "middle", "start"][m], size=14)
with Fig("places", 176) as f:
    parts = [(1, 7), (1, 4), (3, 4), (4, 4)]
    for i, (a, b) in enumerate(parts):
        y = 26 + 42 * i
        f.box(32 * a - 13, y - 14, 32 * (b - a) + 26, 28, r=14)
        for p in range(1, 8):
            f.dot(32 * p, y, "a" if a <= p <= b else "c")
with Fig("two", 172) as f:
    pent = {"0": (66, 150), "a": (100, 108), "c": (100, 62), "1": (66, 20), "b": (24, 85)}
    diam = {"0": (192, 150), "p": (150, 85), "q": (192, 85), "r": (234, 85), "1": (192, 20)}
    for g, e in ((pent, ("0a", "ac", "c1", "0b", "b1")), (diam, ("0p", "0q", "0r", "p1", "q1", "r1"))):
        for u, v in e:
            f.line(*g[u], *g[v])
        for n, (x, y) in g.items():
            f.dot(x, y)
            if n in "01":
                f.text(x, y + (-9 if n == "1" else 20), n, size=14)
            else:
                f.text(x + (-9 if n in "bp" else 10), y + 5, f"_{n}_", "end" if n in "bp" else "start", size=15)
