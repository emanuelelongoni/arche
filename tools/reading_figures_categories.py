"""Draw the figures of the readings on categories.

    python3 tools/reading_figures_categories.py

Classes: a dark dot, b light dot, c hollow dot, wash pale area, h hairline, l line, x marked line, i letter.
"""
import math
from pathlib import Path

READINGS = Path(__file__).resolve().parents[1] / "library" / "developments"
READING = ""


def reading(name):
    global READING
    READING = name


def pieces(parts):
    """All strings in lists of lists, in order."""
    return [s for p in parts for s in (pieces(p) if isinstance(p, (list, tuple)) else [p])]


def write(name, height, *parts):
    flat = pieces(parts)
    f = READINGS / READING / "figures" / f"{name}.svg"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(f'<svg class="fig" viewBox="0 0 256 {height}" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">\n' + "\n".join(flat) + "\n</svg>\n")


def T(x, y, s, cls="", an="middle", size=None):
    return "<text" + (f' class="{cls}"' if cls else "") + (f' style="font-size:{size}px"' if size else "") + f' x="{x:.1f}" y="{y:.1f}" text-anchor="{an}">{s}</text>'


def it(s):
    return f'<tspan class="i">{s}</tspan>'


def dot(c, x, y, r=5):
    return f'<circle class="{c}" cx="{x:.1f}" cy="{y:.1f}" r="{r}"/>'


def line(c, *pts, dashed=False):
    return f'<path class="{c}" fill="none"' + (' stroke-dasharray="3 4"' if dashed else "") + ' d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + '"/>'


def box(x, y, w, h, c="h", r=11):
    return f'<rect class="{c}"' + ("" if c == "wash" else ' fill="none"') + f' x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="{r}"/>'


def head(u, v, ex, ey, c="l"):
    p = [(u - 7 * ex - s * 4 * ey, v - 7 * ey + s * 4 * ex) for s in (1, -1)]
    return line(c, p[0], (u, v), p[1])


def arrow(p, q, gap=9, c="l", dashed=False, end=None):
    """A straight arrow from p to q that leaves a gap at both ends."""
    (x, y), (u, v) = p, q
    d = math.hypot(u - x, v - y)
    ex, ey = (u - x) / d, (v - y) / d
    e = gap if end is None else end
    x, y, u, v = x + ex * gap, y + ey * gap, u - ex * e, v - ey * e
    return line(c, (x, y), (u, v), dashed=dashed) + head(u, v, ex, ey, c)


def bow(p, q, bend=20, gap=9, c="l", dashed=False):
    """A bent arrow. It leaves the straight way to the left if bend is positive."""
    (x, y), (u, v) = p, q
    d = math.hypot(u - x, v - y)
    mx, my = (x + u) / 2 + bend * (v - y) / d, (y + v) / 2 - bend * (u - x) / d
    a = math.hypot(mx - x, my - y)
    x, y = x + (mx - x) / a * gap, y + (my - y) / a * gap
    a = math.hypot(mx - u, my - v)
    ex, ey = (u - mx) / a, (v - my) / a
    u, v = u - ex * gap, v - ey * gap
    return f'<path class="{c}" fill="none"' + (' stroke-dasharray="3 4"' if dashed else "") + f' d="M{x:.1f} {y:.1f}Q{mx:.1f} {my:.1f} {u:.1f} {v:.1f}"/>' + head(u, v, ex, ey, c)


def loop(x, y, angle=0, size=26, c="l", gap=7, width=0.55):
    """An arrow from a dot to itself, on the side given by the angle (0 is right, 90 is up)."""
    a = math.radians(angle)
    pt = lambda r, t: (x + r * math.cos(a + t), y - r * math.sin(a + t))
    s, e, m, n = pt(gap, width), pt(gap, -width), pt(size * 1.35, width), pt(size * 1.35, -width)
    d = math.hypot(e[0] - n[0], e[1] - n[1])
    return f'<path class="{c}" fill="none" d="M{s[0]:.1f} {s[1]:.1f}C{m[0]:.1f} {m[1]:.1f} {n[0]:.1f} {n[1]:.1f} {e[0]:.1f} {e[1]:.1f}"/>' + head(*e, (e[0] - n[0]) / d, (e[1] - n[1]) / d, c)


# ------------------------------------------------ What must maps do before one can reason with nothing else?
reading("dev.cat.products.arrows.one-after-another")

A = ((2, 1), (1, 3))  # rows cake, loaf; columns birthday, picnic
B = ((3, 1), (2, 4))  # rows eggs, cups; columns cake, loaf
cols = [((36, 44), (36, 120)), ((128, 44), (128, 120)), ((220, 44), (220, 120))]
parts = []
for M, left, right in ((A, 0, 1), (B, 1, 2)):
    for i in range(2):
        for j in range(2):
            p, q = cols[left][j], cols[right][i]
            heavy = (left == 0 and j == 0) or (left == 1 and i == 0)
            parts.append(line("x" if heavy else "h", p, q))
            t = 0.5 if i == j else 0.25
            parts.append(T(p[0] + t * (q[0] - p[0]) + (0 if i == j else (-2 if (i, j) == (1, 0) else 9) if left == 0 else (-2 if (i, j) == (0, 1) else 9)), p[1] + t * (q[1] - p[1]) + (-6 if i == j == 0 else 17 if i == j else (16 if i else 14)), M[i][j], size=13))
parts += [dot("a", *p) for c in cols for p in c]
for c, names in zip(cols, (("birthday", "picnic"), ("cake", "loaf"), ("eggs", "cups"))):
    parts += [T(c[0][0], 28, names[0], size=13), T(c[1][0], 144, names[1], size=13)]
write("party", 154, parts)

P = [(22, 76), (92, 76), (164, 76), (234, 76)]
write("brackets", 150, [dot("a", *p) for p in P], [T(x, 97, it(s)) for (x, _), s in zip(P, "ABCD")],
      [arrow(P[k], P[k + 1]) for k in range(3)], [T((P[k][0] + P[k + 1][0]) / 2, 70, it(s), size=13) for k, s in enumerate("fgh")],
      bow(P[0], P[2], 74, c="x"), bow(P[1], P[3], -84, gap=12, c="x"), T(92, 30, it("g") + " ∘ " + it("f"), size=13), T(164, 136, it("h") + " ∘ " + it("g"), size=13))

R = {("1", "p"), ("1", "q"), ("2", "r")}
S = {("p", "u"), ("q", "u"), ("q", "v")}
at = {"1": (30, 40), "2": (30, 100), "p": (128, 22), "q": (128, 70), "r": (128, 118), "u": (226, 40), "v": (226, 100)}
write("languages", 172, [line("l", at[a], at[b]) for a, b in sorted(R | S)], [dot("a" if k in "12" else "b" if k in "pqr" else "c", *p) for k, p in at.items()],
      T(12, 44, "1"), T(12, 104, "2"), T(128, 13, it("p"), size=13), T(128, 60, it("q"), size=13), T(128, 109, it("r"), size=13), T(243, 44, it("u")), T(243, 104, it("v")),
      T(30, 154, "people", size=13), T(128, 154, "languages", size=13), T(226, 154, "towns", size=13))

# On the left one object with many arrows, on the right the numbers 1, 2, 3, 4 in their order: one arrow at most.
Q = [(168, 118), (236, 118), (236, 50), (168, 50)]
write("ends", 150, [loop(66, 84, a, 30) for a in (18, 90, 162, 234, 306)], dot("a", 66, 84, 6),
      [arrow(Q[i], Q[j]) for i in range(4) for j in range(i + 1, 4)], [dot("a", *q) for q in Q],
      [T(x + dx, y + 5, k + 1) for k, ((x, y), dx) in enumerate(zip(Q, (-16, 14, 14, -16)))])

parts = []
for x0, v in ((14, "1"), (146, it("a"))):
    for r, row in enumerate((("∘", "1", it("a")), ("1", "1", it("a")), (it("a"), it("a"), v))):
        for c, s in enumerate(row):
            parts.append(T(x0 + 16 + c * 32, 28 + r * 30, s))
    parts += [line("h", (x0 + 32, 8), (x0 + 32, 98)), line("h", (x0, 38), (x0 + 96, 38)), box(x0 + 67, 70, 26, 26, "x", 8)]
write("tables", 106, parts)

# ------------------------------------------------ When are two things the same?
reading("dev.cat.iso.concrete.there-and-back")


def order_figure(numbers, place):
    """Lines join a to b when a divides b and no other member lies between."""
    d = lambda a, b: a != b and b % a == 0
    lines = [line("l", place[a], place[b]) for a in numbers for b in numbers if d(a, b) and not any(d(a, c) and d(c, b) for c in numbers)]
    return lines


SIX = {1: (66, 134), 2: (28, 78), 3: (104, 78), 6: (66, 22)}
EIGHT = {1: (206, 134), 2: (206, 97), 4: (206, 59), 8: (206, 22)}
write("diamond", 152, order_figure(SIX, SIX), order_figure(EIGHT, EIGHT), [dot("a", *p) for p in [*SIX.values(), *EIGHT.values()]],
      [T(x + (-15 if n == 2 else 15), y + (18 if n == 2 else 5), n) for n, (x, y) in SIX.items()], [T(x + 16, y + 5, n) for n, (x, y) in EIGHT.items()],
      [arrow(SIX[a], EIGHT[b], 26, "l", dashed=True, end=12) for a, b in ((1, 1), (3, 4), (6, 8))], bow(SIX[2], EIGHT[2], -8, 12, "l", dashed=True))

B1, A1, B2, A2 = (22, 74), (92, 74), (164, 74), (234, 74)
write("meet", 146, [dot("a", *p) for p in (B1, A1, B2, A2)], [T(p[0], 95, it(s)) for p, s in zip((B1, A1, B2, A2), "BABA")],
      arrow(B1, A1), arrow(A1, B2), arrow(B2, A2), T(57, 68, it("r"), size=13), T(128, 68, it("f"), size=13), T(199, 68, it("l"), size=13),
      bow(A1, A2, 74, c="x"), bow(B1, B2, -84, gap=12, c="x"), T(164, 28, it("l") + " ∘ " + it("f") + " = 1", size=13), T(92, 136, it("f") + " ∘ " + it("r") + " = 1", size=13))

parts = []
for x0, ns, new in ((34, (1, 2, 3, 6), None), (160, (1, 2, 4, 8), (2, 4))):
    for i, a in enumerate(ns):
        parts += [T(x0 + 22 * i, 18, a, size=13), T(x0 - 18, 41 + 22 * i, a, size=13)]
        for j, b in enumerate(ns):
            x, y = x0 + 22 * j, 36 + 22 * i
            parts.append(dot("a", x, y, 4.5) if b % a == 0 else dot("h", x, y, 1.5))
            if (a, b) == new:
                parts.append(f'<circle class="x" fill="none" cx="{x}" cy="{y}" r="9"/>')
write("room", 116, parts)

XX = (128, 22)
AA, BB = (48, 112), (208, 112)
write("matched", 150, dot("a", *XX), dot("a", *AA), dot("a", *BB), T(128, 13, it("X"), size=14), T(30, 117, it("A")), T(226, 117, it("B")),
      arrow(XX, AA, 10), arrow(XX, BB, 10), T(76, 62, it("u")), T(180, 62, it("v")), bow(AA, BB, 14, 10, "x"), bow(BB, AA, 14, 10, "x"), T(128, 92, it("f")), T(130, 140, it("f") + '<tspan dy="-5" font-size="11">−1</tspan>'))

# ------------------------------------------------ Can one see without elements that a map is injective?
reading("dev.cat.cancel.iso-criteria.what-decides")

parts = []
for m in range(1, 6):
    for n in range(1, 7):
        x, y = 24 + (n - 1) * 41, 22 + (m - 1) * 28
        if math.gcd(m, n) == 1:
            if n == 1:
                parts += [box(x - 13, y - 13, 26, 26, "wash", 13), T(x, y + 5, m)]
            else:
                parts.append(T(x, y + 5, f"{m}/{n}", size=13))
write("decide", 150, parts)


def pair(p, q, c="l"):
    return [bow(p, q, 12, 12, c), bow(p, q, -12, 12, c)]


X0, A0, B0 = (36, 40), (128, 40), (220, 40)
write("fork", 74, [dot("a", *p) for p in (X0, A0, B0)], pair(X0, A0), arrow(A0, B0, 12), T(20, 45, it("X")), T(128, 64, it("A")), T(236, 45, it("B")),
      T(82, 18, it("u")), T(82, 70, it("v")), T(174, 32, it("f")))
write("mirror", 178, [dot("a", *p) for p in (X0, A0, B0)], pair(X0, A0), arrow(A0, B0, 12), T(20, 45, it("X")), T(128, 64, it("A")), T(236, 45, it("B")),
      T(82, 18, it("u")), T(82, 70, it("v")), T(174, 32, it("f")), line("h", (8, 90), (248, 90), dashed=True),
      [dot("a", x, 136) for x in (36, 128, 220)], pair((128, 136), (36, 136)), arrow((220, 136), (128, 136), 12), T(20, 141, it("X")), T(128, 160, it("A")), T(236, 141, it("B")),
      T(82, 114, it("u") + "*"), T(82, 166, it("v") + "*"), T(174, 128, it("f") + "*"))

LEFT = [(40, y) for y in (34, 70, 106)]
RIGHT = [(128, y) for y in (24, 58, 92, 126)]
parts = [dot("a", *p) for p in LEFT] + [arrow(a, b, 9) for a, b in zip(LEFT, (RIGHT[0], RIGHT[1], RIGHT[1]))]
parts += [dot("b", *p, 6) for p in RIGHT[:2]] + [dot("c", *p, 6) for p in RIGHT[2:]]
parts += [box(110, 6, 36, 138), T(40, 150, it("A")), T(162, 80, it("B")), dot("b", 196, 50, 6), T(208, 55, "blue", an="start", size=13), dot("c", 196, 104, 6), T(208, 109, "gold", an="start", size=13)]
write("paint", 158, parts)

# ------------------------------------------------ Do all the maps into a thing together determine it?
reading("dev.cat.maps.known-by-maps.ask-the-identity")

# Each group with eight elements as its elements and squares, computed.
import itertools


def product(*sizes):
    els = list(itertools.product(*[range(n) for n in sizes]))
    return els, lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, sizes))


def two_step(square):
    """Pairs (i, j) for r^i s^j with r^4 = 1, s r = r^-1 s and s^2 = r^square."""
    els = [(i, j) for i in range(4) for j in range(2)]
    return els, lambda a, b: ((a[0] + (-b[0] if a[1] else b[0]) + (square if a[1] and b[1] else 0)) % 4, (a[1] + b[1]) % 2)


GROUPS = (("cyclic", product(8)), ("4 times 2", product(4, 2)), ("2 times 2 times 2", product(2, 2, 2)), ("square", two_step(0)), ("quaternions", two_step(2)))
parts = []
for row, (name, (els, mul)) in enumerate(GROUPS):
    y = 20 + 27 * row
    one = next(e for e in els if all(mul(e, x) == x for x in els))
    good = sum(mul(x, x) == one for x in els)
    parts.append(T(112, y + 5, name, an="end", size=13))
    parts += [dot("a" if k < good else "c", 128 + 13 * k, y, 4.5) for k in range(8)]
    parts.append(T(244, y + 5, good))
write("five", 142, parts)

YY, XW, AW = (30, 106), (128, 106), (128, 30)
write("walk", 136, dot("a", *YY), dot("a", *XW), dot("a", *AW), arrow(YY, XW), arrow(XW, AW), arrow(YY, AW, c="x"), T(14, 111, it("Y")), T(146, 111, it("X")), T(146, 34, it("A")),
      T(79, 124, it("h")), T(138, 74, it("x"), an="start"), T(66, 60, it("x") + " ∘ " + it("h"), an="end"))

AL, BL = (64, 72), (196, 72)
parts = [arrow((64 + 44 * math.cos(math.radians(t)), 72 - 44 * math.sin(math.radians(t))), AL, 0, "h", end=9) for t in (150, 195, 240, 285)]
parts += [arrow((196 + 44 * math.cos(math.radians(t)), 72 - 44 * math.sin(math.radians(t))), BL, 0, "h", end=9) for t in (30, 345, 300, 255)]
parts += [dot("a", *AL), dot("a", *BL), loop(*AL, 90, 30, "x"), arrow(AL, BL, 10, "x"), T(64, 38, "1" + it("A"), size=13), T(130, 64, it("j")), T(82, 94, it("A")), T(180, 94, it("B")), T(14, 58, it("x")), T(250, 44, it("j") + "∘" + it("x"), size=12, an="end")]
write("list", 128, parts)

AF, BF = (74, 56), (182, 56)
write("four", 112, dot("a", *AF), dot("a", *BF), loop(*AF, 180, 34), loop(*BF, 0, 34), bow(AF, BF, 18, 10), bow(BF, AF, 18, 10), T(74, 84, it("A")), T(182, 84, it("B")), T(128, 34, it("s")), T(128, 88, it("s")), T(18, 61, "1" + it("A"), size=13), T(238, 61, "1" + it("B"), size=13))

# ------------------------------------------------ What is a group, seen from further away?
reading("dev.cat.maps.isomorphisms-torsor.which-does-nothing")

parts = []
for k, places in enumerate(itertools.permutations(range(3))):
    x0, y0 = 24 + 84 * (k % 3), 16 + 74 * (k // 3)
    parts += [arrow((x0 + 20 * i, y0), (x0 + 20 * j, y0 + 42), 7) for i, j in enumerate(places)]
    parts += [dot("a", x0 + 20 * i, y0, 4) for i in range(3)] + [dot("c", x0 + 20 * i, y0 + 42, 4) for i in range(3)]
write("six", 148, parts)

# The cells of the frame one after the other round the ring, and the tiles in them; 0 is the empty cell.
RING = ((0, 0), (1, 0), (1, 1), (0, 1))
tiles, parts = [0, 1, 2, 3], []
for k in range(5):
    x0 = 6 + 51 * k
    for (cx, cy), t in zip(RING, tiles):
        x, y = x0 + 20 * cx, 10 + 20 * cy
        parts.append(box(x, y, 20, 20, "h", 2))
        if t:
            parts += [box(x + 1.5, y + 1.5, 17, 17, "wash", 2), T(x + 10, y + 15, t, size=13)]
    e = k % 4
    tiles[e], tiles[(e + 1) % 4] = tiles[(e + 1) % 4], 0
write("frame", 60, parts)

CORNERS = [(128 + 62 * math.cos(math.radians(t)), 88 - 62 * math.sin(math.radians(t))) for t in (90, 210, 330)]
parts = [dot("a", *p) for p in CORNERS] + [loop(*p, t, 26) for p, t in zip(CORNERS, (90, 210, 330))]
parts += [bow(p, q, 13, 12) for p in CORNERS for q in CORNERS if p != q]
write("eighteen", 160, parts)

# ------------------------------------------------ What is an end of a category?
reading("dev.cat.quotients.initial-iso.counting-through-everything")

xs, parts = [22 + 52 * k for k in range(5)], []
for k, x in enumerate(xs):
    parts += [T(x, 26, k), arrow((x, 24), (x, 84), 12, "x" if k == 0 else "l"), T(x, 94, 2 ** k)]
    if k:
        parts += [arrow((xs[k - 1], 21), (x, 21), 13, "h"), arrow((xs[k - 1], 89), (x, 89), 13, "h")]
parts += [T(48, 12, "+1", size=12), T(48, 110, "double", size=12)]
write("count", 118, parts)

ZL, ZR, MID = (26, 70), (230, 70), [(128, y) for y in (24, 70, 116)]
write("far", 140, T(*ZL, "ℤ"), T(*ZR, "0"), [T(x, y + 5, s) for (x, y), s in zip(MID, ("ℤ[" + it("x") + "]", "ℚ", "ℤ/6"))],
      [arrow((26, 65), (x, y), 14, end=20) for x, y in MID], [arrow((x, y), (230, 65 + 9 * k), 20, end=14) for k, (x, y) in zip((-1, 0, 1), MID)])

GG, OO, HH = (36, 96), (128, 24), (220, 96)
write("zero", 116, dot("a", *GG), dot("a", *OO), dot("a", *HH), arrow(GG, OO), arrow(OO, HH), arrow(GG, HH, c="x"), T(36, 116, it("G")), T(128, 14, it("O")), T(220, 116, it("H")))

# ------------------------------------------------ How does one calculate with products that nobody has built?
reading("dev.cat.families.regroup.brackets")


def job(x, y, s):
    return [box(x - 13, y - 13, 26, 26, "l", 3), T(x, y + 5, it(s))]


write("wires", 112, arrow((8, 34), (43, 34), 2), job(58, 34, "f"), arrow((71, 34), (110, 34), 2), arrow((8, 80), (43, 80), 2), job(58, 80, "g"), arrow((71, 80), (110, 80), 2),
      line("l", (140, 57), (164, 57)), dot("a", 166, 57, 4), line("l", (166, 57), (178, 34)), arrow((178, 34), (194, 34), 0), line("l", (166, 57), (178, 80)), arrow((178, 80), (194, 80), 0),
      job(209, 34, "f"), job(209, 80, "g"), arrow((222, 34), (252, 34), 2), arrow((222, 80), (252, 80), 2))


def tree(x0, y0, d, names):
    """Three questions; the first two (d = 1) or the last two (d = -1) are asked together."""
    leaves = [(x0 + 36 * k, y0 + 76) for k in (-1, 0, 1)]
    inner, single = (x0 - 18 * d, y0 + 38), leaves[2] if d == 1 else leaves[0]
    two = leaves[:2] if d == 1 else leaves[1:]
    return [dot("a", x0, y0, 4), dot("c", *inner, 4), arrow((x0, y0), inner, 6), arrow((x0, y0), single, 6), [arrow(inner, p, 6) for p in two], [dot("b", *p, 4) for p in leaves],
            [T(p[0], p[1] + 19, n, size=12) for p, n in zip(leaves, names)]]


flat = []
for part in tree(62, 14, 1, ("1987", "6", "13")) + tree(194, 14, -1, ("1987", "6", "13")):
    flat.extend(part if isinstance(part, list) else [part])
write("brackets", 118, flat)

# ------------------------------------------------ What does a product look like in twelve places?
reading("dev.cat.product-examples.slice.twelve-places")

IL, IR, IT, IB = 86, 170, 24, 96
write("square", 124, [dot("a", x, y) for x in (IL, IR) for y in (IT, IB)], arrow((IL, IB), (IR, IT), 11, "x"),
      T(IL - 12, IB + 5, "(0, 0)", an="end", size=13), T(IR + 12, IB + 5, "(1, 0)", an="start", size=13), T(IL - 12, IT + 5, "(0, 1)", an="end", size=13), T(IR + 12, IT + 5, "(1, 1)", an="start", size=13))

# Two red and three blue gloves above, four red ones and a blue one below.
top, low = [("a", 40), ("a", 84), ("c", 158), ("c", 194), ("c", 230)], [("a", 14), ("a", 46), ("a", 78), ("a", 110), ("c", 194)]
write("gloves", 116, [line("h", (x, 24), (u, 92)) for c, x in top for d, u in low if c == d], [dot(c, x, 24, 6) for c, x in top], [dot(c, x, 92, 6) for c, x in low])

BOW = {"a": (86, 96), "b": (170, 96), "c": (86, 24), "d": (170, 24)}
write("bow", 124, [arrow(BOW[s], BOW[t], 11) for s in "ab" for t in "cd"], [dot("a", *p) for p in BOW.values()],
      [T(x + (-18 if x < 128 else 18), y + 5, it(s)) for s, (x, y) in BOW.items()])

# ------------------------------------------------ What can a pair encode?
reading("dev.cat.pairing.cantor.one-number-two-answers")

GX, GY = [58 + 40 * m for m in range(5)], [138 - 30 * n for n in range(5)]
parts = [line("h", (GX[0], GY[d]), (GX[d], GY[0])) for d in range(1, 5)]
for d in range(5):
    parts += [[box(GX[m] - 11, GY[d - m] - 10, 22, 20, "wash", 3), T(GX[m], GY[d - m] + 5, d * (d + 1) // 2 + m, size=13)] for m in range(d + 1)]
flat = []
for part in parts:
    flat.extend(part if isinstance(part, list) else [part])
write("grid", 178, flat, [T(x, 168, m, "faint", size=12) for m, x in enumerate(GX)], [T(24, y + 4, n, "faint", size=12) for n, y in enumerate(GY)], T(242, 168, it("m")), T(8, 22, it("n")))


def crossing(x):
    return [line("l", (x, 30), (x + 34, 74)), line("l", (x, 74), (x + 34, 30))]


write("cross", 104, line("l", (4, 30), (18, 30)), job(31, 30, "f"), line("l", (44, 30), (58, 30)), line("l", (4, 74), (18, 74)), job(31, 74, "g"), line("l", (44, 74), (58, 74)), crossing(58),
      arrow((90, 30), (110, 30), 2), arrow((90, 74), (110, 74), 2), T(128, 57, "="),
      line("l", (146, 30), (160, 30)), line("l", (146, 74), (160, 74)), crossing(160), line("l", (194, 30), (206, 30)), line("l", (194, 74), (206, 74)), job(219, 30, "g"), job(219, 74, "f"),
      arrow((232, 30), (254, 30), 2), arrow((232, 74), (254, 74), 2))

# ------------------------------------------------ What must a construction do to maps?
reading("dev.cat.natural.preserves.through-and-back")

CX, SX, KX = 34, 128, 222
SIGNS = [(SX - 14 + 28 * (k % 2), 20 + 24 * (k // 2)) for k in range(6)]
two = lambda x, c, y=32: [dot(c, x, y, 5), dot(c, x, y + 24, 5)]
write("centres", 176, two(CX, "a"), [dot("a" if k == 0 else "c", x, y, 5) for k, (x, y) in enumerate(SIGNS)], two(KX, "a"), arrow((CX, 44), (SX - 18, 44), 14), arrow((SX + 18, 44), (KX, 44), 14),
      T(CX, 94, it("C")), T(SX, 94, it("S") + "₃"), T(KX, 94, it("C")), two(CX, "a", 122), dot("a", SX, 134, 5), two(KX, "a", 122),
      arrow((CX, 134), (SX, 134), 16, dashed=True), arrow((SX, 134), (KX, 134), 16, dashed=True), T(82, 164, "?"), T(176, 164, "?"))

# ------------------------------------------------ What is a rule that works for all groups alike?
reading("dev.cat.natural.power-maps.a-rule-for-everyone")


def sub(s):
    return f'<tspan class="i" dy="4" font-size="11">{s}</tspan>'


UL, UR, LL, LR = (60, 26), (196, 26), (60, 112), (196, 112)
write("square", 140, T(60, 31, it("F") + "(" + it("X") + ")"), T(196, 31, it("G") + "(" + it("X") + ")"), T(60, 117, it("F") + "(" + it("Y") + ")"), T(196, 117, it("G") + "(" + it("Y") + ")"),
      arrow(UL, UR, 28, "x"), arrow(UR, LR, 16, "x"), arrow(UL, LL, 16), arrow(LL, LR, 28), T(128, 16, it("α") + sub("X")), T(128, 134, it("α") + sub("Y")),
      T(50, 74, it("F") + "(" + it("f") + ")", an="end", size=13), T(206, 74, it("G") + "(" + it("f") + ")", an="start", size=13))


def two_books(x, y, crossed):
    ends = (1, 0) if crossed else (0, 1)
    return [dot("a", x + 22 * k, y, 4) for k in (0, 1)] + [dot("a", x + 22 * k, y + 30, 4) for k in (0, 1)] + [arrow((x + 22 * k, y), (x + 22 * e, y + 30), 6) for k, e in enumerate(ends)]


write("books", 116, [T(x, y, it(b), size=11) for y in (18, 48, 74, 104) for x, b in ((27, "A"),)], [T(71, y, it("B"), size=11) for y in (18, 48, 74, 104)], two_books(38, 14, False), two_books(38, 70, True), loop(76, 29, 0, 24, "x"), loop(76, 85, 0, 24, "x"),
      [[box(x, y, 24, 20, "h", 2), T(x + 12, y + 15, it(s), size=13)] for y, row in ((18, "AB"), (76, "BA")) for x, s in zip((178, 202), row)],
      bow((190, 38), (190, 76), 12, 5, "x"), bow((214, 76), (214, 38), 12, 5, "x"))

# ------------------------------------------------ When are two categories the same?
reading("dev.cat.adjunction.equivalence.what-a-computer-misses")

ISLE = [(24, 30), (74, 30), (24, 80), (74, 80)]
write("islands", 118, box(8, 12, 82, 36, "h", 18), box(8, 62, 82, 36, "h", 18), [dot("a" if x < 50 else "c", x, y) for x, y in ISLE],
      bow(ISLE[0], ISLE[1], 7, 9), bow(ISLE[1], ISLE[0], 7, 9), bow(ISLE[2], ISLE[3], 7, 9), bow(ISLE[3], ISLE[2], 7, 9), arrow((49, 46), (49, 64), 1, "x"),
      T(140, 60, "≃"), dot("a", 200, 30), dot("a", 200, 80), arrow((200, 30), (200, 80), 9, "x"))

# ------------------------------------------------ What makes a solution the best one?
reading("dev.cat.universal.unique.whole-euros")

FAN = [(222, 26), (222, 80), (222, 134)]
write("fan", 160, T(26, 85, it("A")), T(124, 85, it("F") + "(" + it("X") + ")"), arrow((26, 80), (106, 80), 10, "x"), T(72, 75, it("u")),
      [T(x + 8, y + 5, it("F") + "(" + it("B") + sub(str(k + 1)) + ")") for k, (x, y) in enumerate(FAN)],
      [arrow((144, 80 + (y - 80) * 0.12), (x - 8, y), 8, "l", dashed=True) for x, y in FAN],
      arrow((26, 80), (206, 22), 14), arrow((26, 80), (206, 138), 14), T(104, 36, it("f") + sub("1")), T(104, 136, it("f") + sub("3")))

# ------------------------------------------------ Which questions about all groups does one group answer?
reading("dev.cat.universal.represented.ask-one-group")

COPIES = [(214, 24), (214, 72), (214, 120)]
write("copy", 146, box(8, 48, 60, 48, "h", 14), dot("a", 28, 72), dot("c", 48, 72), T(38, 114, "ℤ × ℤ", size=13),
      [box(x - 32, y - 18, 64, 36, "h", 12) for x, y in COPIES], [arrow((68, 72), (x - 32, y), 9, "x") for x, y in COPIES],
      dot("a", 200, 26), dot("c", 228, 18), dot("a", 202, 64), dot("c", 224, 80), dot("c", 214, 120, 7), dot("a", 214, 120, 3.5))

# ------------------------------------------------ Where is the best solution simply the first one?
reading("dev.cat.universal.initial.write-it-once")

CLOUD = [(108, 22), (176, 30), (232, 66), (196, 118), (120, 126)]
write("cloud", 148, dot("a", 30, 74, 6), [dot("c", x, y) for x, y in CLOUD], [arrow((30, 74), q, 10, "x") for q in CLOUD],
      arrow(CLOUD[0], CLOUD[1], 9), arrow(CLOUD[1], CLOUD[2], 9), arrow(CLOUD[4], CLOUD[3], 9), arrow(CLOUD[3], CLOUD[2], 9))

# ------------------------------------------------ When is there no best solution?
reading("dev.cat.universal.best-quotient.no-best-clock")


def clock(x, y, r, n):
    a = [(-math.pi / 2 + 2 * math.pi * k / n) for k in range(n)]
    return [f'<circle class="h" fill="none" cx="{x}" cy="{y}" r="{r}"/>',
            [dot("a" if k == 0 else "c", x + r * math.cos(t), y + r * math.sin(t), 3.5) for k, t in enumerate(a)],
            arrow((x, y), (x + r * math.cos(a[1]), y + r * math.sin(a[1])), 7, "x")]


write("clocks", 104, clock(44, 52, 32, 3), clock(128, 52, 32, 5), clock(212, 52, 32, 12))
