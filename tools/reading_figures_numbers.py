"""Draw the figures of the readings on numbers. Positions and marks are computed from the numbers themselves.

    python3 tools/reading_figures_numbers.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def into(reading):
    df.HERE = READINGS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def payable(n, a, b):
    return n >= 0 and any((n - a * x) % b == 0 for x in range(n // a + 1))


# ------------------------------------------------- which numbers can be reached from two?
into("dev.nt.division.linear-equation.reached-from-two")

with Fig("first", 84) as f:
    for n in range(16):
        x, y = 23 + 30 * (n % 8), 16 + 40 * (n // 8)
        f.dot(x, y, "a" if payable(n, 3, 5) else "c", 6)
        f.text(x, y + 21, str(n), size=11.5)

with Fig("squares", 136) as f:
    a, b, s = 1071, 462, 246 / 1071
    X, Y, w, h, flip = 5, 12, a, b, False
    f.raw(f'<rect class="l" fill="none" x="{X}" y="{Y}" width="{n1(a * s)}" height="{n1(b * s)}"/>')
    x, y, k = float(X), float(Y), 0
    while w and h:                      # cut squares off the longer side
        side, k = min(w, h), k + 1
        f.raw(f'<rect class="{"wash" if k in (1, 2, 6) else "h"}" x="{n1(x)}" y="{n1(y)}" width="{n1(side * s)}" height="{n1(side * s)}"/>')
        f.raw(f'<rect class="l" fill="none" x="{n1(x)}" y="{n1(y)}" width="{n1(side * s)}" height="{n1(side * s)}"/>')
        if side > 100:
            f.text(x + side * s / 2, y + side * s / 2 + 5, str(side), size=None if side > 200 else 12)
        if w >= h:
            x, w = x + side * s, w - side
        else:
            y, h = y + side * s, h - side
    assert k == 2 + 3 + 7
    f.text(5 + 1071 * s / 2, 133, "1071", size=11.5)

with Fig("waist", 246) as f:
    at = {1: (128, 226), 3: (84, 190), 7: (172, 190), 21: (128, 146), 42: (128, 100), 63: (52, 100), 147: (204, 100), 462: (170, 34), 1071: (66, 34)}
    up = [(1, 3), (1, 7), (3, 21), (7, 21), (21, 42), (21, 63), (21, 147), (42, 462), (63, 1071)]
    for m, n in up:
        assert n % m == 0
        f.line(*at[m], *at[n], "l")
    assert 1071 % 42 and 1071 % 147 and 462 % 63 and 462 % 147
    for n, (x, y) in at.items():
        f.dot(x, y, "a" if n == 21 else "b" if n > 21 else "c", 6 if n == 21 else 4.6)
        f.text(x + (12 if x >= 128 else -12), y + 5, str(n), "start" if x >= 128 else "end")

with Fig("lines", 200) as f:
    P = lambda x, y: (116 + 18 * x, 104 - 18 * y)
    x0, y0 = P(0, 0)
    f.box(x0, 8, 256 - 6 - x0, y0 - 8, "wash", r=4)
    for c in (0, 8):
        g = lambda x: (c - 3 * x) / 5
        lo, hi = -5.9, 7.2
        f.line(*P(lo, g(lo)), *P(hi, g(hi)), "h")
    for x in range(-6, 8):
        for y in range(-5, 6):
            c = 3 * x + 5 * y
            f.dot(*P(x, y), "a" if c == 8 else "b" if c == 0 else "c", 4.6 if c in (0, 8) else 1.4)
    f.arrow(*P(1, 1), *P(6, -2), bend=-16, cut=(7, 7))
    f.text(x0 + 6, y0 - 5, "0", "start", 11.5)
    f.text(P(1, 1)[0] + 7, P(1, 1)[1] - 8, "(1, 1)", "start", 11.5)
    f.text(P(6, -2)[0] + 5, P(6, -2)[1] - 9, "(6, −2)", "middle", 11.5)

with Fig("table", 200) as f:
    W, H, X0, Y0 = 40, 28, 48, 14
    seen = set()
    for r, y in enumerate((2, 1, 0, -1, -2, -3)):
        f.text(24, Y0 + r * H + 19, f"{y}".replace("-", "−"), size=11.5)
        for x in range(5):
            n = 3 * x + 5 * y
            assert (n >= 0 and y >= 0) == payable(n, 3, 5) and n not in seen
            seen.add(n)
            if y >= 0:
                f.box(X0 + x * W + 2, Y0 + r * H + 2, W - 4, H - 4, "wash", r=5)
            f.text(X0 + (x + .5) * W, Y0 + r * H + 19, f"{n}".replace("-", "−"))
    f.line(X0 - 34, Y0 + 3 * H, X0 + 5 * W + 4, Y0 + 3 * H, "l")
    for x in range(5):
        f.text(X0 + (x + .5) * W, 10, str(x), size=11.5)
    f.text(X0 - 6, 10, "_x_", size=11.5); f.text(10, Y0 + 19, "_y_", size=11.5)


# ------------------------------------------------- why can a number not be factored in two ways?
into("dev.nt.division.exponents.one-factorisation")

with Fig("hidden", 176) as f:
    low = [(3, 58), (3, 98), (7, 158), (7, 198)]
    for y, pairs in ((22, ((0, 1), (2, 3))), (154, ((0, 2), (1, 3)))):
        for i, j in pairs:
            n, x = low[i][0] * low[j][0], (low[i][1] + low[j][1]) / 2
            if y > 90:
                x = 98 if i == 0 else 158
            assert n % 4 == 1
            for k in (i, j):
                f.line(x, y + (9 if y < 90 else -11), low[k][1], 88 + (-13 if y < 90 else 13), "h")
            f.text(x, y + 5, str(n))
    for p, x in low:
        assert p % 4 == 3
        f.raw(f'<circle class="c" cx="{x}" cy="88" r="12"/>')
        f.text(x, 93, str(p), size=13)

with Fig("strip", 128) as f:
    X, Y, W, u = 34, 14, 214, 8.6
    f.box(X, Y, W, 5 * u, "wash", r=0)
    f.raw(f'<rect class="l" fill="none" x="{X}" y="{Y}" width="{W}" height="{n1(11 * u)}"/>')
    f.line(X, Y + 5 * u, X + W, Y + 5 * u, "l")
    f.text(X - 12, Y + 2.5 * u + 5, "5"); f.text(X - 12, Y + 8 * u + 5, "6")
    f.text(X + W / 2, Y + 2.5 * u + 5, "taken away", size=12); f.text(X + W / 2, Y + 8 * u + 5, "2 · 3 · 13 · 17", size=12)
    f.text(X + W / 2, Y + 11 * u + 16, "13 · 17", size=12)

with Fig("box", 212) as f:
    P = lambda a, b, c: (22 + 44 * a + 36 * b, 176 - 14 * b - 86 * c + 4 * a)
    D = [(a, b, c) for a in range(4) for b in range(3) for c in range(2)]
    val = lambda d: 2 ** d[0] * 3 ** d[1] * 5 ** d[2]
    assert sorted(map(val, D)) == [n for n in range(1, 361) if 360 % n == 0]
    lo, hi = (1, 0, 0), (2, 2, 1)
    assert math.gcd(18, 20) == val(lo) and math.lcm(18, 20) == val(hi) and val((1, 2, 0)) == 18 and val((2, 0, 1)) == 20
    inside = lambda d: all(l <= x <= h for l, x, h in zip(lo, d, hi))
    for d in D:
        for i in range(3):
            e = tuple(x + (j == i) for j, x in enumerate(d))
            if e in D:
                f.line(*P(*d), *P(*e), "l" if inside(d) and inside(e) else "h")
    for d in D:
        n, (x, y) = val(d), P(*d)
        big = n in (18, 20, 2, 180)
        f.dot(x, y, "a" if n in (18, 20) else "b" if big else "c", 5 if big else 2.6)
        if big or n in (1, 3, 5, 8, 360):
            f.text(x + (-7 if n in (5, 2, 20) else 7 if n != 1 else -7), y + (15 if n in (1, 2, 8) else -5), str(n), "end" if n in (1, 2, 5, 20) else "start", 12)

with Fig("spiral", 196) as f:
    cx, cy = 128, 98
    at = lambda t, r: (cx + r * math.sin(2 * math.pi * t), cy - r * math.cos(2 * math.pi * t))
    R = lambda t: 46 + 5.6 * t
    fifth = math.log2(1.5)
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (at(i / 60, R(i / 60)) for i in range(int(12 * fifth * 60) + 1))), "h")
    f.line(cx, cy - 34, cx, 6, "h")
    for k in range(13):
        x, y = at(k * fifth, R(k * fifth))
        f.dot(x, y, "a" if k in (0, 12) else "b", 4.6 if k in (0, 12) else 3.6)
    assert 0 < 12 * fifth - 7 < .02
    f.text(cx - 9, cy - 40, "0", "end", 11.5); x, y = at(12 * fifth, R(12 * fifth)); f.text(x + 8, y + 2, "12", "start", 11.5)


# ------------------------------------------------- what can one still do when only remainders are kept?
into("dev.nt.division.linear-congruence.what-remainders-keep")

ray = lambda cx, cy, i, m, r: (cx + r * math.sin(2 * math.pi * i / m), cy - r * math.cos(2 * math.pi * i / m))

with Fig("wound", 232) as f:
    cx, cy, R = 128, 122, lambda t: 34 + 4.6 * t
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (ray(cx, cy, k / 12, 5, R(k / 12)) for k in range(14 * 12 + 1))), "h")
    for c in range(5):
        x, y = ray(cx, cy, c, 5, 22)
        f.line(x, y, *ray(cx, cy, c, 5, R(c + 10) + 5), "h")
    for n in range(15):
        x, y = ray(cx, cy, n, 5, R(n))
        f.dot(x, y, "a" if n % 5 == 3 else "c", 4.4)
        u, v = ray(0, 0, n + 1.25, 5, 12)
        f.text(x + u, y + v + 4, str(n), size=11.5)

with Fig("six", 236) as f:
    cx, cy = 128, 118
    at = [ray(cx, cy, i, 15, 88) for i in range(15)]
    for k in range(5):
        tri = [x for x in range(15) if x % 5 == k]
        to = {6 * x % 15 for x in tri}
        assert len(to) == 1 and to <= set(tri)
        t = to.pop()
        for x in tri:
            if x != t:
                f.arrow(*at[x], *at[t], bend=0, k="l" if k == 1 else "h")
    for x in range(15):
        f.dot(*at[x], "a" if x in {6 * y % 15 for y in range(15)} else "c", 4.8)
        u, v = ray(cx, cy, x, 15, 105)
        f.text(u, v + 4, str(x), size=12)


def places(f, X=54, Y=22, W=44, H=38):
    """The numbers from 0 to 14 by their remainders modulo 3 (rows, 0 below) and modulo 5 (columns)."""
    P = lambda n: (X + W * (n % 5) + W / 2, Y + H * (2 - n % 3) + H / 2)
    assert len({P(n) for n in range(15)}) == 15
    for c in range(5):
        f.text(X + W * c + W / 2, Y + 3 * H + 17, str(c), size=11.5)
    for r in range(3):
        f.text(X - 14, Y + H * (2 - r) + H / 2 + 4, str(r), size=11.5)
    f.text(X + 5 * W / 2, Y + 3 * H + 34, "modulo 5", size=11.5)
    f.text(20, Y - 8, "modulo 3", "start", 11.5)
    f.line(X - 5, Y, X - 5, Y + 3 * H + 3, "h")
    f.line(X - 5, Y + 3 * H + 3, X + 5 * W, Y + 3 * H + 3, "h")
    return P


with Fig("grid", 176) as f:
    f.box(54, 22, 220 - 24, 38, "wash", r=6)
    f.box(54 + 3 * 39.2, 22, 39.2, 114, "wash", r=6)
    P = places(f, W=39.2)
    assert [n for n in range(15) if n % 3 == 2 and n % 5 == 3] == [8]
    x, y = P(8)
    f.raw(f'<circle class="l" fill="none" cx="{n1(x)}" cy="{n1(y)}" r="13"/>')
    for n in range(15):
        x, y = P(n)
        f.text(x, y + 5, str(n))

with Fig("drop", 176) as f:
    P = places(f, W=39.2)
    for n in range(15):
        x, y = P(n)
        t = 6 * n % 15
        assert P(t)[0] == x and t % 3 == 0
        f.text(x, y + 5, str(n))
        if n % 3 == 1:
            f.arrow(x, y, *P(t), cut=(11, 12))
        if n % 3 == 2:
            f.arrow(x, y, *P(t), bend=-30, k="h", cut=(11, 12))


# ------------------------------------------------- when does a power return to 1?
into("dev.grp.cosets.fermat-euler.what-powers-do")

with Fig("shuffle", 200) as f:
    X, Y = lambda i: 36 + 26.2 * i, lambda s: 26 + 50 * s
    pack, goes = list(range(8)), lambda i: i if i == 7 else 2 * i % 7
    for s in range(4):
        for i, card in enumerate(pack):
            if s < 3:
                f.line(X(i), Y(s) + (7 if s else 8), X(goes(i)), Y(s + 1) - 7, "l" if card == 1 else "h")
            f.dot(X(i), Y(s), "a" if card == 1 else "c", 4.6)
            if s in (0, 3):
                f.text(X(i), Y(s) + (-12 if s == 0 else 21), str(card), size=11.5)
        new = [None] * 8
        for i, card in enumerate(pack):
            new[goes(i)] = card
        assert new == [pack[j // 2 + 4 * (j % 2)] for j in range(8)]      # one from each half in turn
        if s < 3:
            pack = new
    assert pack == list(range(8))

with Fig("seven", 152) as f:
    for cx, a in ((60, 3), (196, 6)):
        at = {x: ray(cx, 70, x, 7, 44) for x in range(1, 7)}
        rounds = {frozenset(x * a ** k % 7 for k in range(6)) for x in at}
        assert sorted(map(len, rounds)) == ([6] if a == 3 else [2, 2, 2])
        for x in at:
            f.arrow(*at[x], *at[a * x % 7], bend=0 if a == 3 else 7, cut=(7, 7))
        for x, p in at.items():
            f.dot(*p, "a", 4.4)
            u, v = ray(cx, 70, x, 7, 60)
            f.text(u, v + 4, str(x), size=12)
        f.text(cx, 148, f"_x_ → {a}_x_", size=12)

with Fig("units", 176) as f:
    P = places(f, W=39.2)
    f.out.insert(0, '<rect class="wash" x="93.2" y="22" width="156.8" height="76" rx="6"/>')
    for n in range(15):
        x, y = P(n)
        unit = math.gcd(n, 15) == 1
        assert unit == (n % 3 != 0 and n % 5 != 0)
        f.text(x, y + 5, str(n)) if unit else f.text(x, y + 5, str(n), size=11.5)

with Fig("pairs", 200) as f:
    at = {x: ray(128, 100, x, 11, 74) for x in range(1, 11)}
    for x in at:
        y = pow(x, -1, 11)
        assert (x == y) == (x in (1, 10))
        if x < y:
            f.line(*at[x], *at[y], "l")
    for x, p in at.items():
        f.dot(*p, "a" if x in (1, 10) else "c", 4.8)
        u, v = ray(128, 100, x, 11, 91)
        f.text(u, v + 4, str(x), size=12)


# ------------------------------------------------- what do the quotients in Euclid's algorithm know?
into("dev.nt.digits.euclid.what-euclid-writes-down")


def squares(f, a, b, X, Y, s, label=26, first="wash"):
    """Cut the rectangle of a by b into squares, as large as possible each time. Returns how many of each size."""
    x, y, w, h, counts = X, Y, a, b, []
    while w and h:
        side, n = min(w, h), max(w, h) // min(w, h)
        for i in range(n):
            u, v = (x + i * side * s, y) if w >= h else (x, y + i * side * s)
            f.raw(f'<rect class="{first if len(counts) % 2 == 0 else "h"}" x="{n1(u)}" y="{n1(v)}" width="{n1(side * s)}" height="{n1(side * s)}"/>')
            f.raw(f'<rect class="l" fill="none" x="{n1(u)}" y="{n1(v)}" width="{n1(side * s)}" height="{n1(side * s)}"/>')
            if side * s > label:
                f.text(u + side * s / 2, v + side * s / 2 + 4, str(side), size=None if side * s > 60 else 11.5)
        counts.append(n)
        x, y, w, h = (x + n * side * s, y, w - n * side, h) if w >= h else (x, y + n * side * s, w, h - n * side)
    return counts


with Fig("sheet", 342) as f:
    s = 240 / 297
    assert squares(f, 297, 210, 5, 8, s) == [1, 2, 2, 2, 2, 2]
    assert squares(f, 15, 36, 185, 192, 4, 14) == [2, 2, 2]  # the corner of 15 by 36, five times as large
    for x, u in ((282, 185), (297, 245)):
        f.line(5 + x * s, 8 + 210 * s, u, 192, "l")

with Fig("names", 92) as f:
    for y, k in ((8, 7), (54, 6)):
        for i in range(7):
            f.raw(f'<rect class="{"wash" if i < k else "h"}" x="{8 + 30 * i}" y="{y}" width="30" height="30"/>')
            f.raw(f'<rect class="l" fill="none" x="{8 + 30 * i}" y="{y}" width="30" height="30"/>')
        f.text(236, y + 20, "7" if k == 7 else "6, 1")

with Fig("back", 176) as f:
    s = 240 / 51
    assert squares(f, 51, 22, 5, 8, s, 22) == [2, 3, 7]
    assert squares(f, 51, 7, 5, 134, s, 22) == [7, 3, 2]

with Fig("strip", 152) as f:
    for y, tiles, total in ((8, (("a",), ("b",), ("c",)), "_abc_"), (56, (None, ("c",)), "_c_"), (104, (("a",), None), "_a_")):
        x = 14
        for t in tiles:
            w = 48 if t else 96
            f.box(x + 2, y + 2, w - 4, 36, "wash", r=5)
            f.raw(f'<rect class="l" fill="none" x="{x + 2}" y="{y + 2}" width="{w - 4}" height="36" rx="5"/>')
            if t:
                f.text(x + 24, y + 25, f"_{t[0]}_")
            x += w
        assert x == 14 + 3 * 48
        f.text(206, y + 25, total)


# ------------------------------------------------- how can every number be given a name in whole numbers?
into("dev.nt.approx.convergents.name-for-every-number")
ROOT2 = math.sqrt(2)

with Fig("forever", 190) as f:
    x, y, w, h, i = 5.0, 8.0, 240.0, 240 / ROOT2, 0
    while min(w, h) > 1.2:
        side = min(w, h)
        for j in range(1 if i == 0 else 2):
            u, v = (x + j * side, y) if w >= h else (x, y + j * side)
            f.raw(f'<rect class="{"wash" if i % 2 == 0 else "h"}" x="{n1(u)}" y="{n1(v)}" width="{n1(side)}" height="{n1(side)}"/>')
            f.raw(f'<rect class="l" fill="none" x="{n1(u)}" y="{n1(v)}" width="{n1(side)}" height="{n1(side)}"/>')
        n = 1 if i == 0 else 2
        x, y, w, h = (x + n * side, y, w - n * side, h) if w >= h else (x, y + n * side, w, h - n * side)
        i += 1

with Fig("sides", 178) as f:
    X = lambda t: 14 + (t - 1) * 440
    rows = [((1, 1), (3, 2)), ((7, 5), (3, 2)), ((7, 5), (17, 12))]
    f.raw(f'<path class="l" fill="none" stroke-dasharray="4 4" d="M{n1(X(ROOT2))} 8V168"/>')
    for i, (lo, hi) in enumerate(rows):
        y = 34 + 52 * i
        assert lo[0] / lo[1] < ROOT2 < hi[0] / hi[1]
        f.line(X(lo[0] / lo[1]), y, X(hi[0] / hi[1]), y, "l")
        for (p, q), new in ((lo, i != 2), (hi, i != 1)):
            f.dot(X(p / q), y, "a" if new else "c")
        f.text(X(lo[0] / lo[1]) + (0 if i == 0 else -20), y + (24 if i == 0 else 5), f"{lo[0]}/{lo[1]}", size=13)
        if i != 1:
            f.text(X(hi[0] / hi[1]) + (0 if i == 0 else 26), y + (24 if i == 0 else 5), f"{hi[0]}/{hi[1]}", size=13)

with Fig("grid", 262) as f:
    P = lambda q, p: (30 + 33 * q, 246 - 33 * p)
    for q in range(0, 7):
        for p in range(0, 8):
            f.dot(*P(q, p), "a" if (q, p) in ((1, 1), (2, 3), (5, 7)) else "c", 4.6 if (q, p) in ((1, 1), (2, 3), (5, 7)) else 2.4)
    f.line(*P(0, 0), *P(5.15, 5.15 * ROOT2), "l")
    f.text(P(1, 1)[0] + 17, P(1, 1)[1] + 14, "1/1", size=13)
    f.text(P(2, 3)[0] - 17, P(2, 3)[1] - 6, "3/2", size=13)
    f.text(P(5, 7)[0] + 19, P(5, 7)[1] + 15, "7/5", size=13)

with Fig("order", 176) as f:
    def ruler(y, lo, hi, cuts, names, note):
        Z = lambda t: 10 + (t - lo) / (hi - lo) * 230
        f.line(10, y, 240, y, "l")
        for c in cuts:
            f.line(Z(c), y - 6, Z(c), y + 6, "l")
        for (a, b), s in names:
            f.text((Z(a) + Z(b)) / 2, y - 9, s, size=14)
        f.text(10, y + 20, note[0], "start", 11.5)
        f.text(240, y + 20, note[1], "end", 11.5)
    ruler(28, 1, 3, (1, 2, 3), (((1, 2), "1"), ((2, 3), "2")), ("1", "3"))
    ruler(86, 1, 2, (1, 1.25, 4 / 3, 1.5, 2), (((1.5, 2), "1"), ((4 / 3, 1.5), "2"), ((1.25, 4 / 3), "3"), ((1, 1.25), "...")), ("1", "2"))
    third = [1 + 1 / (2 + 1 / c) for c in (1, 2, 3, 4)]
    assert third == sorted(third)
    ruler(144, 4 / 3, 1.5, (*third, 1.5), tuple(((a, b), str(i + 1)) for i, (a, b) in enumerate(zip(third, third[1:]))) + (((third[-1], 1.5), "..."),), ("4/3", "3/2"))


# ------------------------------------------------- what happens if the digits go on to the left?
into("dev.nt.digits.expansion.digits-to-the-left")

with Fig("counter", 118) as f:
    for y, digit in ((10, "0"), (70, "9")):
        for i in range(6):
            f.box(26 + 34 * i, y, 32, 38, "wash" if digit == "9" else "h", r=5)
            f.raw(f'<rect class="l" fill="none" x="{26 + 34 * i}" y="{y}" width="32" height="38" rx="5"/>')
            f.text(42 + 34 * i, y + 26, digit)

with Fig("tree", 250) as f:
    leaf = lambda path: sum(d * 3 ** (2 - i) for i, d in enumerate(path))  # the first digit chosen is the last one written
    def at(path):
        n = len(path)
        first = sum(d * 3 ** (2 - i) for i, d in enumerate(path))
        return 14 + 62 * n, 16 + 8.4 * (first + (3 ** (3 - n) - 1) / 2)
    paths = [()]
    for n in range(3):
        paths += [p + (d,) for p in paths if len(p) == n for d in range(3)]
    dark = {q[:n] for q in ((2, 1, 0), (2, 1, 1)) for n in range(4)}
    for p in paths:
        if p:
            f.line(*at(p[:-1]), *at(p), "l")
    for p in paths:
        f.dot(*at(p), "a" if p in dark else "c", 4.2 if p in dark else 2.6)
    for q in ((2, 1, 0), (2, 1, 1)):
        x, y = at(q)
        f.text(x + 8, y + (0 if q[2] == 0 else 9), "..." + "".join(map(str, reversed(q))), "start", 12)

with Fig("pair", 112) as f:
    for m in range(2):
        f.text(24, 52 + 36 * m, str(m), size=13)
        for k in range(5):
            if m == 0:
                f.text(60 + 40 * k, 20, str(k), size=13)
            d = next(c for c in range(10) if c % 2 == m and c % 5 == k)
            f.box(42 + 40 * k, 30 + 36 * m, 36, 32, "wash" if d in (5, 6) else "h", r=5)
            f.raw(f'<rect class="l" fill="none" x="{42 + 40 * k}" y="{30 + 36 * m}" width="36" height="32" rx="5"/>')
            f.text(60 + 40 * k, 51 + 36 * m, str(d))

with Fig("root", 210) as f:
    one, two = [], []
    for start, out in ((3, one), (4, two)):
        r = start
        for n in range(1, 6):
            out.append(r // 7 ** (n - 1))
            r = next(r + 7 ** n * t for t in range(7) if (r + 7 ** n * t) ** 2 % 7 ** (n + 1) == 2)
    assert one == [3, 1, 2, 6, 1] and two == [4, 5, 4, 0, 5]
    X, Y = lambda d: 38 + 30 * d, lambda n: 34 + 40 * n
    for d in range(7):
        f.text(X(d), 14, str(d), size=12)
    for digits, k in ((one, "a"), (two, "b")):
        for n in range(4):
            f.line(X(digits[n]), Y(n), X(digits[n + 1]), Y(n + 1), "l")
    for n in range(5):
        for d in range(7):
            k = "a" if d == one[n] else "b" if d == two[n] else "c"
            f.dot(X(d), Y(n), k, 5 if k != "c" else 2.8)


# ------------------------------------------------- which numbers deserve to be called whole?
into("dev.nt.whole.powers.which-numbers-are-whole")

with Fig("powers", 176) as f:
    for left, const in ((14, 1), (146, 0.5)):  # the square of the number is the number plus this constant
        P = lambda x, y: (left + 30 * x, 160 - 30 * y)
        for a in range(4):
            f.line(*P(a, 0), *P(a, 5), "h")
        for b in range(6):
            f.line(*P(0, b), *P(3, b), "h")
        x, y, seen = 1, 0, []
        for _ in range(6):
            seen.append((x, y))
            x, y = const * y, x + y
        assert all(float(c).is_integer() for pt in seen for c in pt) == (const == 1)
        for pt in seen:
            f.dot(*P(*pt), "a", 4.6)

with Fig("square", 176) as f:
    at = {"1": (62, 140), "√2": (194, 140), "√3": (62, 36), "√6": (194, 36)}
    for a, b in (("1", "√2"), ("√3", "√6")):
        f.line(at[a][0] + 9, at[a][1], at[b][0] - 9, at[b][1], "l")
    for a, b in (("1", "√3"), ("√2", "√6")):
        f.path(f"M{at[a][0]} {at[a][1] - 9}V{at[b][1] + 9}", "l", ' stroke-dasharray="4 4"')
    for name, (x, y) in at.items():
        f.dot(x, y, "a", 5.4)
        f.text(x + (-20 if x < 128 else 22), y + 5, name)
    f.text(128, 160, "times √2", size=13)
    f.text(128, 24, "times √2", size=13)
    f.text(70, 92, "times √3", "start", 13)
    f.text(186, 92, "times √3", "end", 13)

with Fig("missed", 210) as f:
    s, X, Y = 40, 128, 104
    f.line(8, Y, 248, Y, "l")
    f.line(X, 8, X, 202, "l")
    for u in range(-5, 6):
        for v in range(-4, 5):
            if (u - v) % 2 == 0:
                assert (u * u - 5 * v * v) % 4 == 0
                seen = u % 2 == 0
                f.dot(X + s * u / 2, Y - s * v / 2, "a" if seen else "b", 5 if seen else 4.2)
    f.text(X + s / 2 + 9, Y - s / 2 - 4, "_φ_", "start")
    f.text(X + s + 2, Y + 19, "1", size=13)
    f.text(X + 9, Y - s - 5, "√5", "start", 13)


# ------------------------------------------------- what do ordinary integers know about a larger number?
into("dev.nt.whole.norm.what-ordinary-integers-know")

with Fig("area", 168) as f:
    s = 23
    for left, (a, b), size in ((10, (1, 1), 1), (152, (2, 1), 2)):  # multiplication by a + b√2
        P = lambda x, y: (left + s * x, 126 - s * y)
        one, root = (a, b), (2 * b, a)  # the images of 1 and of √2
        assert abs(one[0] * root[1] - one[1] * root[0]) == size
        both = (one[0] + root[0], one[1] + root[1])
        f.raw('<path class="wash" d="M' + "L".join(f"{n1(u)} {n1(v)}" for u, v in (P(0, 0), P(*one), P(*both), P(*root))) + 'Z"/>')
        for u, v in (((0, 0), one), (one, both), (both, root), (root, (0, 0))):
            f.line(*P(*u), *P(*v), "l")
        for u, v in (((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 0))):
            f.line(*P(*u), *P(*v), "h")
        for x in range(5):
            for y in range(5):
                hit = (a * x - 2 * b * y) % size == 0 and (a * y - b * x) % size == 0
                f.dot(*P(x, y), "a" if hit else "c", 4 if hit else 3)
        f.text(left + 2 * s, 156, f"times {a} + √2", size=13)

with Fig("three", 190) as f:
    r, X, Y = 72, 118, 96
    f.line(10, Y, 246, Y, "h")
    f.raw(f'<circle class="h" fill="none" cx="{X}" cy="{Y}" r="{r}"/>')
    for k, name in enumerate(("_θ_", "_ωθ_", "_ω_²_θ_")):
        x, y = X + r * math.cos(2 * math.pi * k / 3), Y - r * math.sin(2 * math.pi * k / 3)
        f.line(X, Y, x, y, "l")
        f.dot(x, y, "a", 5.4)
        f.text(x + (10 if k == 0 else -8), y + (-8 if k < 2 else 18), name, "start" if k == 0 else "end")
    f.dot(X, Y, "c", 3)
    f.text(X + 8, Y + 17, "0", "start", 13)


# ------------------------------------------------- how does one know that no whole number is missing?
into("dev.nt.whole.discriminant.have-we-found-all")

with Fig("cells", 236) as f:
    s, X, Y, r = 24, 128, 118, math.sqrt(5)
    P = lambda x, y: (X + s * (x + y * r), Y - s * (x - y * r))  # the number x + y√5 and its other image
    f.line(8, Y, 248, Y, "h")
    f.line(X, 4, X, 232, "h")
    def cell(u, v, wash):
        pts = (P(0, 0), P(*u), P(u[0] + v[0], u[1] + v[1]), P(*v))
        area = abs((pts[1][0] - pts[0][0]) * (pts[3][1] - pts[0][1]) - (pts[1][1] - pts[0][1]) * (pts[3][0] - pts[0][0])) / s**2
        if wash:
            f.raw('<path class="wash" d="M' + "L".join(f"{n1(a)} {n1(b)}" for a, b in pts) + 'Z"/>')
        for a, b in zip(pts, pts[1:] + pts[:1]):
            f.line(*a, *b, "l")
        return area
    small, large = cell((1, 0), (0.5, 0.5), True), cell((1, 0), (0, 1), False)
    assert abs(large**2 - 20) < 1e-9 and abs(small**2 - 5) < 1e-9
    for u in range(-12, 13):
        for v in range(-6, 7):
            if (u - v) % 2 == 0:
                x, y = P(u / 2, v / 2)
                if 8 < x < 248 and 6 < y < 230:
                    f.dot(x, y, "a" if u % 2 == 0 else "b", 4.6 if u % 2 == 0 else 4)
    x, y = P(1, 0)
    f.text(x + 2, y - 10, "1", size=13)
    x, y = P(0, 1)
    f.text(x + 9, y + 15, "√5", "start", 13)
    x, y = P(0.5, 0.5)
    f.text(x + 8, y + 17, "_φ_", "start", 13)

with Fig("smaller", 170) as f:
    q, part, x2 = 2, 0.4, 0.7  # the coordinates of α are 2.4 and 0.7
    one, two, O = (74, -8), (24, -62), (30, 136)
    P = lambda a, b: (O[0] + a * one[0] + b * two[0], O[1] + a * one[1] + b * two[1])
    path = lambda pts: "M" + "L".join(f"{n1(a)} {n1(b)}" for a, b in pts) + "Z"
    f.raw(f'<path class="wash" d="{path((P(0, 0), P(part, x2), P(part, x2 + 1), P(0, 1)))}"/>')
    f.raw(f'<path class="l" fill="none" d="{path((P(0, 0), P(1, 0), P(1, 1), P(0, 1)))}"/>')
    for a, b in (((0, 0), (part, x2)), ((part, x2), (part, x2 + 1)), ((part, x2 + 1), (0, 1))):
        f.line(*P(*a), *P(*b), "l")
    f.path(f"M{n1(P(part, x2)[0])} {n1(P(part, x2)[1])}L{n1(P(q + part, x2)[0])} {n1(P(q + part, x2)[1])}", "l", ' stroke-dasharray="4 4"')
    for a in range(3):
        for b in range(2):
            x, y = P(a, b)
            if y > 8:
                f.dot(x, y, "a", 4.6)
    f.dot(*P(q + part, x2), "b", 5)
    f.dot(*P(part, x2), "b", 5)
    f.text(P(1, 0)[0] + 4, P(1, 0)[1] + 20, "_ω_₁", size=13)
    f.text(P(0, 1)[0] - 8, P(0, 1)[1] - 6, "_ω_₂", "end", 13)
    f.text(P(q + part, x2)[0] + 8, P(q + part, x2)[1] + 5, "_α_", "start", 13)
    f.text(P(part, x2)[0] + 9, P(part, x2)[1] + 17, "_ω_₁'", "start", 13)


# ------------------------------------------------- what becomes of a prime number when i is admitted?
into("dev.nt.whole.gaussian-table.when-i-is-admitted")

with Fig("nearest", 176) as f:
    s, X, Y = 100, 78, 134
    f.raw(f'<rect class="wash" x="{X}" y="{Y - s}" width="{s}" height="{s}"/>')
    for k in range(2):
        f.line(X - 34, Y - s * k, X + s + 34, Y - s * k, "h")
        f.line(X + s * k, Y + 30, X + s * k, Y - s - 28, "h")
    for a in range(2):
        for b in range(2):
            f.line(X + s / 2, Y - s / 2, X + s * a, Y - s * b, "h")
            f.dot(X + s * a, Y - s * b, "a", 5)
    x, y = X + 0.62 * s, Y - 0.2 * s
    f.line(x, y, X + s, Y, "l")
    f.dot(x, y, "b", 5)
    f.text(x - 9, y + 5, "_α_/_β_", "end", 14)
    f.text(X + s + 11, Y + 19, "_κ_", "start")
    f.dot(X + s / 2, Y - s / 2, "c", 3.4)

with Fig("lattice", 236) as f:
    s, X, Y, p, a = 15.4, 128, 118, 13, 5
    assert (a * a + 1) % p == 0
    f.line(8, Y, 248, Y, "h")
    f.line(X, 4, X, 232, "h")
    f.raw(f'<circle class="l" fill="none" cx="{X}" cy="{Y}" r="{n1(s * math.sqrt(p))}"/>')
    near = 0
    for x in range(-7, 8):
        for y in range(-7, 8):
            hit = (x - a * y) % p == 0
            if hit:
                assert (x * x + y * y) % p == 0
                near += x * x + y * y == p
            f.dot(X + s * x, Y - s * y, "a" if hit else "c", 4.8 if hit else 1.5)
    assert near == 4

with Fig("plane", 250) as f:
    s, X, Y = 16.6, 128, 125
    prime = lambda n: n > 1 and all(n % d for d in range(2, n))
    def gaussian_prime(x, y):
        n = x * x + y * y
        return prime(n) if x and y else prime(abs(x + y)) and abs(x + y) % 4 == 3
    f.line(4, Y, 252, Y, "h")
    f.line(X, 2, X, 248, "h")
    for p in (5, 13, 17):
        f.raw(f'<circle class="h" fill="none" cx="{X}" cy="{Y}" r="{n1(s * math.sqrt(p))}"/>')
    on = {}
    for x in range(-7, 8):
        for y in range(-7, 8):
            n = x * x + y * y
            if n <= 50 and gaussian_prime(x, y):
                on[n] = on.get(n, 0) + 1
                f.dot(X + s * x, Y - s * y, "a", 4.6)
            elif n <= 50:
                f.dot(X + s * x, Y - s * y, "c", 1.3)
    assert on[5] == on[13] == on[17] == 8 and on[9] == on[49] == on[2] == 4


# ------------------------------------------------- what does a prime split into if there is no number to divide it?
into("dev.nt.whole.splitting.no-number-to-divide")

with Fig("missing", 224) as f:
    s, X, Y, r = 25, 128, 112, math.sqrt(5)
    P = lambda a, b: (X + s * a, Y - s * r * b)
    f.line(6, Y, 250, Y, "h")
    f.line(X, 4, X, 220, "h")
    corners = ((0, 0), (3, 0), (4, -1), (1, -1))  # 3 and 1 - s span the ideal
    assert all((a + b) % 3 == 0 for a, b in corners)
    f.raw('<path class="wash" d="M' + "L".join(f"{n1(P(*c)[0])} {n1(P(*c)[1])}" for c in corners) + 'Z"/>')
    for c, d in zip(corners, corners[1:] + corners[:1]):
        f.line(*P(*c), *P(*d), "l")
    for a in range(-4, 5):
        for b in range(-1, 2):
            hit = (a + b) % 3 == 0
            f.dot(*P(a, b), "a" if hit else "c", 5 if hit else 3)
    f.text(P(3, 0)[0] + 4, P(3, 0)[1] - 10, "3", size=13)
    f.text(P(2, 1)[0], P(2, 1)[1] - 11, "2 + _s_", size=13)
    f.text(P(0, 0)[0] - 9, P(0, 0)[1] + 18, "0", size=13)

with Fig("ways", 96) as f:
    names = {"P": (0, 0), "P'": (1, 0), "Q": (0, 1), "Q'": (1, 1)}
    numbers = {frozenset(("P", "P'")): "3", frozenset(("Q", "Q'")): "7", frozenset(("P", "Q")): "1+2_s_", frozenset(("P'", "Q'")): "1−2_s_",
               frozenset(("P'", "Q")): "4+_s_", frozenset(("P", "Q'")): "4−_s_"}
    for k, pairs in enumerate(((("P", "P'"), ("Q", "Q'")), (("P", "Q"), ("P'", "Q'")), (("P'", "Q"), ("P", "Q'")))):
        at = lambda n: (26 + 86 * k + 32 * names[n][0], 18 + 40 * names[n][1])
        for u, v in pairs:
            f.line(*at(u), *at(v), "l")
        for n in names:
            x, y = at(n)
            f.dot(x, y, "a", 4.6)
            left = names[n][0] == 0
            f.text(x + (-8 if left else 8), y + 5, "_" + n[0] + "_", "end" if left else "start", 12)
            if len(n) == 2:
                f.line(x + 9, y - 7, x + 16, y - 7, "l")
        f.text(42 + 86 * k, 88, " · ".join(numbers[frozenset(q)] for q in pairs) if k == 0 else "(" + ")(".join(numbers[frozenset(q)] for q in pairs) + ")", size=11)

with Fig("types", 178) as f:
    unit = 62
    for k, (p, blocks) in enumerate(((2, (3,)), (5, (1, 2)), (23, (1, 1, 1)), (59, (1, 1, 1)))):
        assert sum(blocks) == 3
        y, x = 10 + 42 * k, 48
        f.text(36, y + 20, str(p), "end")
        for i, d in enumerate(blocks):
            twice = p == 23 and i > 0
            f.box(x, y, unit * d - 5, 30, "wash", r=5)
            f.raw(f'<rect class="l" fill="none" x="{x}" y="{y}" width="{unit * d - 5}" height="30" rx="5"/>')
            f.text(x + (unit * d - 5) / 2, y + 20, "_Q_" + ("₂" if twice else "₁₂₃"[i] if len(blocks) > 1 else ""), size=13)
            x += unit * d
