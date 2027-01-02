"""Draw the figures that the raised readings of the lane "categories" have got.

    python3 tools/reading_figures_raise_categories.py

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

# The quiz: from the dark each button leads to its own state, and there every press stays.
D, RED, BLUE = (128, 118), (58, 46), (198, 46)
write("buzzer", 146, arrow(D, RED, c="x"), arrow(D, BLUE, c="x"), loop(*RED, 90, 24), loop(*BLUE, 90, 24),
      dot("c", *D, 6), dot("a", *RED, 6), dot("a", *BLUE, 6),
      T(128, 141, "dark", size=13), T(44, 51, "red", an="end", size=13), T(212, 51, "blue", an="start", size=13),
      T(80, 94, "red button", an="end", size=13), T(176, 94, "blue button", an="start", size=13),
      T(76, 24, "both", an="start", size=13), T(180, 24, "both", an="end", size=13))

# Three presses, shortened from the front (above) and from the back (below).
WINNER = {frozenset("rs"): "r", frozenset("sp"): "s", frozenset("pr"): "p"}
beats = lambda x, y: WINNER[frozenset(x + y)]
xs = dict(zip("psr", (48, 128, 208)))
front, back = beats("p", "s"), beats("s", "r")
top, bottom = beats(front, "r"), beats("p", back)
parts = [T(x, 101, it(k)) for k, x in xs.items()]
parts += [line("l", (48, 84), (88, 62), (128, 84)), T(88, 55, it(front)), line("l", (88, 42), (148, 26), (208, 84)), T(148, 19, it(top)),
          line("l", (128, 108), (168, 130), (208, 108)), T(168, 147, it(back)), line("l", (168, 152), (108, 170), (48, 108)), T(108, 186, it(bottom))]
parts += [box(136, 3, 24, 22, "x", 6), box(96, 171, 24, 22, "x", 6)]
write("presses", 198, parts)

# A switch and an alarm: the button a on a lamp that is dark or lit.
L1, L2, L3, L4 = (26, 60), (104, 60), (152, 60), (214, 60)
write("switch", 112, bow(L1, L2, 30), bow(L2, L1, 30), arrow(L3, L4), loop(*L4, 90, 24),
      dot("c", *L1, 6), dot("a", *L2, 6), dot("c", *L3, 6), dot("a", *L4, 6),
      T(65, 36, it("a"), size=13), T(65, 94, it("a"), size=13), T(183, 54, it("a"), size=13), T(232, 32, it("a"), size=13),
      T(20, 82, "dark", size=13), T(106, 82, "lit", size=13), T(152, 82, "dark", size=13), T(214, 82, "lit", size=13))

# An arrow f from A to B carries the arrows that end at A to arrows that end at B.
A, B, ends = (128, 76), (226, 76), [(26, 24), (26, 128)]
write("over", 172, [arrow(e, A) for e in ends], arrow(A, B, c="l"), bow(ends[0], B, 30, c="x"), bow(ends[1], B, -30, c="x"), loop(*A, 90, 20),
      [dot("b", *e) for e in ends], dot("a", *A), dot("a", *B),
      T(128, 97, it("A")), T(240, 80, it("B"), an="start"), T(180, 70, it("f"), size=13), T(70, 61, it("u"), size=13), T(70, 99, it("v"), size=13),
      T(117, 51, '1<tspan class="i" dy="3" font-size="9">A</tspan>', an="end", size=13), T(168, 17, it("f") + " ∘ " + it("u"), size=13), T(168, 149, it("f") + " ∘ " + it("v"), size=13))

# Each divisor of 6 as the set of its own divisors.
places = {1: (128, 156), 2: (56, 92), 3: (200, 92), 6: (128, 26)}
half = {n: 11 + 9 * (sum(n % d == 0 for d in range(1, n + 1)) - 1) for n in places}
parts = [arrow(places[a], places[b], gap=22, end=22) for a in places for b in places if a < b and b % a == 0 and (a, b) != (1, 6)]
for n, (x, y) in places.items():
    s = ", ".join(str(d) for d in range(1, n + 1) if n % d == 0)
    parts += [box(x - half[n] - 5, y - 13, 2 * half[n] + 10, 26, "l"), T(x, y + 5, s)]
write("divisors", 176, parts)

# The texts that two letters can write. Each letter leads up, delete leads back down.
places = {"": (128, 166), "a": (68, 104), "b": (188, 104), "aa": (32, 40), "ab": (100, 40), "ba": (156, 40), "bb": (224, 40)}
parts = [line("h", (x, 24), (x + s * 9, 8)) for w, (x, _) in places.items() if len(w) == 2 for s in (-1, 1)]
for w, (x, y) in places.items():
    if w:
        u, v = places[w[:-1]]
        out = -1 if w[-1] == "a" else 1
        parts += [arrow((u, v), (x, y), gap=15), bow((x, y), (u, v), 18 * out, gap=15, c="x"), T((u + x) / 2 - 9 * out, (v + y) / 2 + 2, it(w[-1]), size=13)]
    parts.append(T(x, y + 5, it(w)) if w else T(x, y + 10, "empty", size=13))
write("texts", 178, parts)
