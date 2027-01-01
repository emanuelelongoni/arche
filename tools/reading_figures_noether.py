"""Draw the figures of the readings on Noetherian rings. Positions are computed from the numbers they show.

    python3 tools/reading_figures_noether.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / f"dev.ring.noether.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def ring(f, x, y, r, k="h"):
    f.path(f"M{df.n1(x - r)} {df.n1(y)}a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-2 * r} 0", k)


# ---------------------------------------------------------------- a climb and its union
folder("finish.what-is-missing")
with Fig("union", 182) as f:
    for i, (rx, ry) in enumerate(((22, 16), (44, 32), (66, 48), (88, 64), (110, 80))):
        cx = 18 + rx
        f.path(f"M{cx - rx} 90a{rx} {ry} 0 1 0 {2 * rx} 0a{rx} {ry} 0 1 0 {-2 * rx} 0", "l" if i in (2, 4) else "h")
    f.dot(124, 76, "a"); f.text(124, 66, "_a_", size=16)
    f.dot(206, 88, "b"); f.text(206, 78, "_b_", size=16)
    f.dot(200, 118, "c"); f.text(166, 122, "_a_ + _b_", size=16)
with Fig("stairs", 190) as f:
    for n, x0 in ((3, 14), (5, 70), (7, 150)):
        w, h, y = 12, 20, 166
        d = f"M{x0} {y}"
        for k in range(n):
            d += f"H{x0 + w * (k + 1)}V{y - h * (k + 1)}"
        f.path(d + f"H{x0 + w * (n + 1)}")
        f.text(x0 + 10, 184, f"({2 ** n})", size=15)
        f.text(x0 + w * (n + 1), y - h * n - 8, "(1)", size=15)

# ---------------------------------------------------------------- leading coefficients by degree
folder("hilbert.the-lowest-first")
with Fig("floors", 196) as f:
    lead = [2, 2, 1, 1]   # of the polynomials whose coefficients of 1 and X are even
    X = lambda v: 146 + 13 * v
    for k, l in enumerate(lead):
        y = 158 - 44 * k
        f.text(8, y + 5, ("1", "_X_", "_X_²", "_X_³")[k], "start", 16)
        f.line(44, y, 248, y, "h")
        for v in range(-7, 8):
            f.dot(X(v), y, "a" if v % l == 0 else "c", 4.6 if v % l == 0 else 2)
        if k:
            f.arrow(30, y + 40, 30, y + 6, 0, cut=(2, 2))
    f.text(X(0), 184, "0", size=15); f.text(X(2), 184, "2", size=15); f.text(X(-2), 184, "−2", size=15)

with Fig("four", 236) as f:
    # The integer polynomials that have only multiples of 4 as values.
    lead = [4 // math.gcd(4, math.factorial(k)) for k in range(5)]
    assert lead == [4, 4, 2, 2, 1]
    X = lambda v: 146 + 11 * v
    for k, l in enumerate(lead):
        y = 200 - 44 * k
        f.text(10, y + 6, str(k), "start", 16)
        f.line(40, y, 252, y, "h")
        for v in range(-9, 10):
            f.dot(X(v), y, "a" if v % l == 0 else "c", 4.4 if v % l == 0 else 1.8)
    for v in (-4, 0, 4):
        f.text(X(v), 226, str(v).replace("-", "−"), size=15)

# ---------------------------------------------------------------- pairs, the smaller ring, the pinched plane
folder("parts.more-than-the-whole")
pairs = {(4 * a + b, 2 * a + 3 * b) for a in range(-40, 41) for b in range(-40, 41)}
row = min(x for x, y in pairs if y == 0 and x > 0)
low = min(y for x, y in pairs if y > 0)
assert row == 10 and low == 1
with Fig("lattice", 196) as f:
    P = lambda x, y: (128 + 11 * x, 98 - 22 * y)
    f.line(4, 98, 252, 98, "h"); f.line(128, 4, 128, 192, "h")
    for x in range(-11, 12):
        for y in range(-4, 5):
            on = (x, y) in pairs
            f.dot(*P(x, y), "a" if on else "c", 5 if on else 1.4)
    for v in ((4, 2), (1, 3)):
        f.arrow(*P(0, 0), *P(*v), 0, cut=(5, 7))
    f.text(P(4, 2)[0] + 9, P(4, 2)[1] + 5, "(4, 2)", "start", 15)
    f.text(P(1, 3)[0] + 9, P(1, 3)[1] + 5, "(1, 3)", "start", 15)
    ring(f, *P(10, 0), 9, "l")
with Fig("above", 190) as f:
    # The exponents (i, j) of the products that x, xy, xy^2 reach in the ring of the c + xg.
    gens = [(1, 0), (1, 1), (1, 2)]
    reach = {g for g in gens} | {(i, j) for i in range(2, 7) for j in range(6)}
    for i in range(7):
        for j in range(6):
            x, y = 34 + 32 * i, 154 - 26 * j
            f.dot(x, y, "a" if (i, j) in reach else "b" if i else "c", 5.4 if (i, j) in reach else 4.2 if i else 2.4)
    f.text(34, 178, "1", size=15); f.text(66, 178, "_x_", size=16); f.text(98, 178, "_x_²", size=16)
    f.text(12, 133, "_y_", size=16); f.text(12, 107, "_y_²", size=16)
with Fig("pinch", 140) as f:
    f.box(6, 20, 96, 96, r=4)
    f.line(54, 20, 54, 116)
    for y in (34, 51, 68, 85, 102):
        f.dot(54, y, "a", 3.6)
        f.line(12, y, 48, y, "h"); f.line(60, y, 96, y, "h")
    f.arrow(108, 68, 140, 68, 0, cut=(2, 2))
    f.path("M150 24C172 30 188 52 200 68C212 52 228 30 250 24V112C228 106 212 84 200 68C188 84 172 106 150 112Z", "wash")
    for y in (34, 51, 68, 85, 102):
        f.path(f"M150 {y}Q180 {df.n1((y + 68) / 2)} 200 68Q220 {df.n1((y + 68) / 2)} 250 {y}", "h")
    f.dot(200, 68, "a", 5.4)

# ---------------------------------------------------------------- one word in two cuts, and a word read off its matrix
folder("words.two-codes")
with Fig("cut", 118) as f:
    a, b, c, d = 10, 96, 158, 246
    for y, m in ((22, c), (66, b)):
        f.box(a, y, m - a - 2, 28, r=8); f.box(m + 2, y, d - m - 2, 28, r=8)
    f.line(b, 16, b, 104, "h"); f.line(c, 16, c, 104, "h")
    f.text((a + c) / 2, 42, "_x_", size=17); f.text((c + d) / 2, 42, "_y_", size=17)
    f.text((a + b) / 2, 86, "_u_", size=17); f.text((b + d) / 2, 86, "_v_", size=17)
    f.text((b + c) / 2, 114, "_z_", size=17)
with Fig("machine", 116) as f:
    m, word = [[3, 2], [1, 1]], ""
    x = 26
    while True:
        for r in range(2):
            up = all(p >= q for p, q in zip(m[0], m[1]))
            big = m != [[1, 0], [0, 1]] and (r == 0) == up
            if big:
                f.box(x - 21, 20 + 34 * r, 42, 26, r=9)
            f.text(x, 39 + 34 * r, f"{m[r][0]}  {m[r][1]}", size=16)
        if m == [[1, 0], [0, 1]]:
            break
        big = 0 if up else 1
        word += "ab"[big]
        m[big] = [p - q for p, q in zip(m[big], m[1 - big])]
        f.arrow(x + 22, 50, x + 46, 50, 0, cut=(2, 2))
        f.text(x + 34, 106, f"_{word[-1]}_", size=17)
        x += 68
    assert word == "aab"

# ---------------------------------------------------------------- a plane and a line, and the tree of cuts
folder("pieces.plane-and-line")
with Fig("two", 186) as f:
    f.path("M84 40L172 12V146L84 174Z", "wash"); f.path("M84 40L172 12V146L84 174Z", "l")
    f.line(6, 111, 84, 101.4, "h")
    f.line(128, 96, 250, 81); f.line(6, 111, 84, 101.4)
    f.dot(128, 96, "a", 5)
    f.text(108, 58, "_x_ = 0", "start", 16)
    f.text(254, 112, "_y_ = _z_ = 0", "end", 14)
with Fig("tree", 178) as f:
    f.text(128, 20, "(_xy_, _xz_)", size=16)
    f.arrow(128, 24, 58, 72, 0, cut=(4, 6)); f.arrow(128, 24, 178, 72, 0, cut=(4, 6))
    f.text(52, 90, "(_x_)", size=16); f.text(182, 90, "(_y_, _xz_)", size=16)
    f.arrow(180, 94, 130, 144, 0, cut=(4, 6)); f.arrow(180, 94, 222, 144, 0, cut=(4, 6))
    f.text(120, 162, "(_x_, _y_)", size=16); f.text(218, 162, "(_y_, _z_)", size=16)
    f.line(92, 157, 148, 157, "x")

with Fig("axes", 190) as f:
    o = (122, 112)
    for (dx, dy), t, d in (((108, 14), "_x_", (8, 18)), ((-70, 58), "_y_", (-2, 18)), ((0, -98), "_z_", (14, 8))):
        f.line(o[0] - .55 * dx, o[1] - .55 * dy, o[0] + dx, o[1] + dy)
        f.text(o[0] + dx + d[0] - 6, o[1] + dy + d[1], t, size=17)
    f.dot(*o, "a", 5)

# ---------------------------------------------------------------- partners
folder("killers.one-partner")
with Fig("each", 132) as f:
    up, down = [1, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 1, 1, 1, 1]
    assert not any(p * q for p, q in zip(up, down))
    for y, row_ in ((34, up), (92, down)):
        for i, v in enumerate(row_):
            f.text(20 + 25 * i, y + 6, str(v), size=17)
            if v:
                ring(f, 20 + 25 * i, y, 11, "l")
        f.text(246, y + 6, "…", size=17)
with Fig("three", 190) as f:
    p = {(1, 0): (62, 142), (0, 1): (194, 142), (1, 1): (128, 34)}
    o = (128, 104)
    for (a, b), q in p.items():
        ang = math.atan2(q[1] - o[1], q[0] - o[0]); L = math.hypot(q[0] - o[0], q[1] - o[1])
        f.raw(f'<rect class="wash" x="-18" y="-15" width="{L + 36:.1f}" height="30" rx="15" transform="translate({o[0]} {o[1]}) rotate({math.degrees(ang):.1f})"/>')
    for (a, b), q in p.items():
        f.line(*o, *q); f.dot(*q, "a", 5.4)
    f.dot(*o, "b", 5.4)
    f.text(62, 176, "_x_", size=17); f.text(194, 176, "_y_", size=17); f.text(158, 32, "_x_ + _y_", "start", 17); f.text(128, 134, "0", size=16)

# ---------------------------------------------------------------- a line with a thick point, and the cone
folder("primary.thick-point")
with Fig("thick", 176) as f:
    f.line(24, 116, 236, 116, "h")
    f.line(118, 8, 118, 170)
    f.arrow(118, 116, 172, 92, 0, cut=(0, 0), head=6)
    f.dot(118, 116, "a", 6)
    f.text(104, 24, "_x_ = 0", "end", 16)
with Fig("cone", 206) as f:
    # One half of the cone: circles that shrink to the tip, and lines through the tip.
    rx, ry = 84, 20
    for s in (1, -1):
        y = 103 - 82 * s
        f.path(f"M{128 - rx} {y}a{rx} {ry} 0 1 0 {2 * rx} 0a{rx} {ry} 0 1 0 {-2 * rx} 0", "wash" if s > 0 else "h")
        f.path(f"M{128 - rx} {y}a{rx} {ry} 0 1 0 {2 * rx} 0a{rx} {ry} 0 1 0 {-2 * rx} 0", "h")
        k = math.sqrt(1 - (ry / 82) ** 2)
        for e in (1, -1):
            f.line(128, 103, 128 + e * rx * k, y + s * ry * ry / 82, "h")
    a = math.radians(62)
    x, y = rx * math.cos(a), ry * math.sin(a)
    f.path(f"M{df.n1(128 + x)} {df.n1(21 + y)}L{df.n1(128 - x)} {df.n1(185 - y)}", "l", ' style="stroke-width:3"')
    f.dot(128, 103, "a", 5.4)

# ---------------------------------------------------------------- the climbing group, layers, two points that meet
folder("down.five-steps")
with Fig("ladder", 214) as f:
    ring(f, 128, 106, 84)
    seen = set()
    for n, r in ((0, 7), (1, 6.2), (2, 5.2), (3, 4.2), (4, 3.2), (5, 2.2)):
        for k in range(2 ** n):
            t = k / 2 ** n
            if t in seen:
                continue
            seen.add(t)
            f.dot(128 + 84 * math.sin(2 * math.pi * t), 106 - 84 * math.cos(2 * math.pi * t), "a", r)
    f.text(128, 42, "0", size=16)
    f.text(128, 178, "½", size=17); f.text(196, 112, "¼", size=17); f.text(174, 62, "⅛", size=17)
with Fig("layers", 216) as f:
    way = [1, 2, 4, 8, 24, 72]
    for i, d in enumerate(way):
        y = 18 + 36 * i
        f.text(70, y + 5, f"({d})" if d not in (1, 72) else ("all" if d == 1 else "0"), "end", 16)
        f.line(80, y, 236, y, "h")
        if i < 5:
            p = way[i + 1] // d
            for j in range(p):
                f.dot(158 + 26 * (j - (p - 1) / 2), y + 18, "ab"[p == 3], 5)
with Fig("parabola", 196) as f:
    P = lambda x, y: (128 + 52 * x, 160 - 38 * y)
    f.line(6, 160, 250, 160, "h")
    pts = [P(t / 20, (t / 20) ** 2) for t in range(-41, 42)]
    f.path("M" + "L".join(f"{df.n1(x)} {df.n1(y)}" for x, y in pts))
    for c in (2.25, 1):
        y = P(0, c)[1]
        f.line(14, y, 242, y, "h")
        for s in (1, -1):
            f.dot(*P(s * math.sqrt(c), c), "a", 5)
    f.dot(*P(0, 0), "a", 8)
    f.text(250, P(0, 2.25)[1] - 8, "_c_ > 0", "end", 16); f.text(250, 182, "_c_ = 0", "end", 16)
