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


def write(name, height, *parts):
    flat = []
    for p in parts:
        flat.extend(p if isinstance(p, list) else [p])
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
