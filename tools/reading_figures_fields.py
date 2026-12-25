#!/usr/bin/env python3
"""Draw the figures of the readings on fields into library/developments/<id>/figures/.

    python3 tools/reading_figures_fields.py [reading name ...]

Every position that states something is computed. The classes are those of web/DESIGN.md: a, b, c for three kinds of dots, wash for a region,
l for a line, h for a hairline, i for a letter that stands for something. All drawings are 256 wide.
"""
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def save(reading, name, height, parts):
    f = ROOT / "library/developments" / reading / "figures" / f"{name}.svg"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(f'<svg class="fig" viewBox="0 0 256 {height}" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">\n' + "\n".join(parts) + "\n</svg>\n", encoding="utf-8")


def text(x, y, s, cls="", anchor="middle", size=0):
    style = f' style="font-size:{size}px"' if size else ""
    return "<text" + (f' class="{cls}"' if cls else "") + style + f' x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}">{s}</text>'


def sup(e):
    return f'<tspan dy="-6" font-size="11">{e}</tspan><tspan dy="6">&#8203;</tspan>'


def dot(cls, x, y, r=5):
    return f'<circle class="{cls}" cx="{x:.1f}" cy="{y:.1f}" r="{r}"/>'


def path(cls, *points, dashed=False):
    return f'<path class="{cls}" fill="none"' + (' stroke-dasharray="3 4"' if dashed else "") + ' d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in points) + '"/>'


def box(x, y, w, h, cls="h", r=8):
    return f'<rect class="{cls}"' + ("" if cls == "wash" else ' fill="none"') + f' x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="{r}"/>'


def circle(x, y, r, cls="h"):
    return f'<circle class="{cls}" fill="none" cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}"/>'


def head(u, v, ex, ey, cls="l"):
    a, b = [(u - 7 * ex - s * 4 * ey, v - 7 * ey + s * 4 * ex) for s in (1, -1)]
    return path(cls, a, (u, v), b)


def arrow(x, y, u, v, gap=9, cls="l"):
    d = math.hypot(u - x, v - y)
    ex, ey = (u - x) / d, (v - y) / d
    p, q = (x + ex * gap, y + ey * gap), (u - ex * gap, v - ey * gap)
    return path(cls, p, q) + head(*q, ex, ey, cls)


def bent(x, y, u, v, bend=20, gap=9, cls="l"):
    """An arrow that leaves the straight line by about half of bend, to the left of its direction when bend is positive."""
    d = math.hypot(u - x, v - y)
    mx, my = (x + u) / 2 + bend * (v - y) / d, (y + v) / 2 - bend * (u - x) / d
    a = math.hypot(mx - x, my - y)
    x, y = x + (mx - x) / a * gap, y + (my - y) / a * gap
    a = math.hypot(mx - u, my - v)
    ex, ey = (u - mx) / a, (v - my) / a
    u, v = u - ex * gap, v - ey * gap
    return f'<path class="{cls}" fill="none" d="M{x:.1f} {y:.1f}Q{mx:.1f} {my:.1f} {u:.1f} {v:.1f}"/>' + head(u, v, ex, ey, cls)


def room_to_divide():
    me = "dev.fld.extensions.finite-domain.room-to-divide"
    # Multiplication by 1 + i on the corners of a grid.
    unit, cx, cy = 40, 128, 100
    at = lambda z: (cx + unit * z.real, cy - unit * z.imag)
    corners = [-1, 0, 1]
    parts = []
    for turn, cls in ((1, "h"), (1 + 1j, "l")):
        for k in corners:
            parts.append(path(cls, *(at(turn * complex(k, t)) for t in (-1, 1))))
            parts.append(path(cls, *(at(turn * complex(t, k)) for t in (-1, 1))))
    for z, name in ((1, "1"), (1j, "i")):
        parts.append(dot("c", *at(z), 4))
        parts.append(dot("a", *at(z * (1 + 1j)), 4.5))
    parts += [dot("a", *at(0), 4.5), text(at(1)[0] + 9, at(1)[1] + 15, "1"), text(at(1j)[0] + 10, at(1j)[1] - 5, "i", "i"),
              text(at(1 + 1j)[0] + 25, at(1 + 1j)[1] - 2, "1 + i"), text(at(-1 + 1j)[0] - 29, at(-1 + 1j)[1] - 2, "−1 + i"), text(cx - 13, cy + 5, "0")]
    save(me, "turn", 192, parts)
    # Multiplication by X on the powers of X.
    xs, parts = [30 + 46 * k for k in range(5)], []
    names = ["1", "X", "X" + sup(2), "X" + sup(3), "X" + sup(4)]
    for k, x in enumerate(xs):
        parts += [dot("b", x, 34), dot("c" if k == 0 else "a", x, 96), text(x, 20, names[k], "i" if k else ""), text(x, 118, names[k], "i" if k else "")]
        if k < 4:
            parts.append(arrow(x, 34, xs[k + 1], 96))
    parts += [text(238, 39, "…"), text(238, 101, "…")]
    save(me, "shift", 126, parts)
    # Multiplication by (1, 0) on the pairs.
    parts = [path("h", (40, 128), (216, 128))]
    for k in range(4):
        x = 56 + 48 * k
        parts += [dot("b", x, 18 + 26 * j, 4.5) for j in range(3)]
        parts += [path("h", (x, 24), (x, 64)), arrow(x, 70, x, 128, 8), dot("a", x, 128)]
    save(me, "fold", 142, parts)
    # The products of two bases.
    parts = []
    names = [["1", "√2"], ["√3", "√6"]]
    for i in range(2):
        parts += [text(116 + 76 * i, 20, ["1", "√2"][i]), text(52, 60 + 50 * i, ["1", "√3"][i])]
        for j in range(2):
            parts += [box(82 + 76 * i, 34 + 50 * j, 68, 42, "wash"), text(116 + 76 * i, 60 + 50 * j, names[j][i])]
    parts += [path("h", (70, 28), (236, 28)), path("h", (70, 28), (70, 130))]
    save(me, "grid", 136, parts)
    # The two solutions of x^2 = x + 1 on the line.
    at = lambda t: 98 + 62 * t
    r = math.sqrt(5) / 2
    parts = [path("h", (10, 62), (246, 62))]
    for t in (-1, 0, 1, 2):
        parts += [path("h", (at(t), 58), (at(t), 66)), text(at(t), 84, str(t).replace("-", "−"))]
    parts += [path("l", (at(.5), 54), (at(.5), 70)), text(at(.5), 86, "½")]
    parts += [bent(at(.5), 58, at(.5 + r), 62, 24, 7), bent(at(.5), 58, at(.5 - r), 62, -24, 7), dot("a", at(.5 + r), 62), dot("a", at(.5 - r), 62)]
    parts += [text(at(.5 + r / 2), 34, "s", "i"), text(at(.5 - r / 2), 34, "−s", "i")]
    save(me, "middle", 94, parts)
    # The field with four elements: multiplication by w on the triangle.
    cx, cy, R = 128, 92, 62
    P = [(cx + R * math.sin(2 * math.pi * k / 3), cy - R * math.cos(2 * math.pi * k / 3)) for k in range(3)]
    parts = [bent(*P[k], *P[(k + 1) % 3], 26, 10) for k in range(3)] + [dot("a", *p) for p in P] + [dot("c", cx, cy)]
    parts += [text(P[0][0], P[0][1] - 12, "1"), text(P[1][0] + 16, P[1][1] + 14, "w", "i"), text(P[2][0] - 24, P[2][1] + 14, "w + 1", "i"), text(cx + 14, cy + 5, "0")]
    parts += [text(P[0][0] + 62, cy - 26, "· w", "i")]
    save(me, "four", 146, parts)


def cube_roots(cx, cy, r):
    """The three complex cube roots of 2 on a circle: the real one first, then turned by a third of a circle, once and twice."""
    return [(cx + r * math.cos(2 * math.pi * k / 3), cy - r * math.sin(2 * math.pi * k / 3)) for k in range(3)]


def one_equation_or_none():
    me = "dev.fld.extensions.one-element.one-equation-or-none"
    # Three numbers with one equation.
    cx, cy, r = 118, 84, 60
    P = cube_roots(cx, cy, r)
    parts = [path("h", (20, cy), (232, cy)), path("h", (cx, 8), (cx, 160)), circle(cx, cy, r)] + [dot("a", *p) for p in P]
    parts += [text(P[0][0] + 14, P[0][1] - 8, "c", "i"), text(cx + 9, cy + 16, "0")]
    save(me, "three", 168, parts)
    # Multiplication by a on 1, a, a^2 when a^3 = 2.
    xs = [52, 128, 204]
    parts = [arrow(xs[0], 78, xs[1], 78), arrow(xs[1], 78, xs[2], 78), bent(204, 78, 52, 78, -62, 10)]
    parts += [dot("a", x, 78) for x in xs] + [text(52, 102, "1"), text(128, 102, "a", "i"), text(204, 102, "a" + sup(2), "i"), text(128, 24, "a" + sup(3) + " = 2 · 1", "i")]
    save(me, "fold", 112, parts)
    # One orbit, and the same three points seen from Q(c).
    parts = []
    for k, x in enumerate((64, 188)):
        Q = cube_roots(x, 70, 38)
        if k == 0:
            parts.append(circle(x, 70, 54))
        else:
            parts += [circle(*Q[0], 14), box(Q[1][0] - 15, Q[1][1] - 15, 30, Q[2][1] - Q[1][1] + 30, "h", 15)]
        parts += [dot("a", *q) for q in Q] + [text(Q[0][0], Q[0][1] - 18 if k else Q[0][1] - 9, "c", "i")]
        parts.append(text(x, 146, "from ℚ" if k == 0 else "from ℚ(c)"))
    save(me, "breaks", 154, parts)
    # Two ways up.
    q = {"top": (128, 22), "c": (62, 80), "b": (194, 80), "Q": (128, 138)}
    parts = [path("l", q["Q"], q["c"]), path("l", q["Q"], q["b"]), path("l", q["c"], q["top"]), path("l", q["b"], q["top"])] + [dot("a", *p) for p in q.values()]
    parts += [text(158, 20, "ℚ(c, b)"), text(38, 85, "ℚ(c)"), text(219, 85, "ℚ(b)"), text(146, 146, "ℚ"), text(84, 122, "3"), text(172, 122, "3"), text(84, 48, "2"), text(172, 48, "2")]
    save(me, "diamond", 156, parts)
    # Powers that never fold back.
    xs = [24 + 48 * k for k in range(5)]
    parts = [arrow(xs[k], 26, xs[k + 1], 26, 8) for k in range(4)] + [dot("a", x, 26) for x in xs] + [text(x, 50, n, "i" if n != "1" else "") for x, n in zip(xs, ["1", "a", "a" + sup(2), "a" + sup(3), "a" + sup(4)])]
    parts.append(text(240, 31, "…"))
    save(me, "never", 60, parts)


def sum_of_two_roots():
    me = "dev.fld.extensions.algebraic-elements.sum-of-two-roots"
    # The products a^i b^j for a = sqrt 2 and b = the cube root of 3, and where a step out of the grid leads.
    X, Y = [92, 172], [140, 86, 32]
    names = [["1", "a"], ["b", "ab"], ["b" + sup(2), "ab" + sup(2)]]
    parts = []
    for j, y in enumerate(Y):
        parts += [arrow(X[0], y, X[1], y), dot("a", X[0], y), dot("a", X[1], y)]
        at = y - 11 if j == 2 else y + 17
        parts += [text(X[0] - (0 if j == 2 else 15), at, names[j][0], "" if names[j][0] == "1" else "i"), text(X[1] + (0 if j == 2 else 17), at, names[j][1], "i")]
        if j < 2:
            parts += [arrow(X[0], y, X[0], Y[j + 1]), arrow(X[1], y, X[1], Y[j + 1])]
    parts += [bent(X[1], Y[0], X[0], Y[0], 34, 9, "h"), text(132, 176, "· 2", size=13), bent(X[0], Y[2], X[0], Y[0], -84, 9, "h"), text(34, 90, "· 3", size=13)]
    save(me, "grid", 194, parts)
    # A tower without a top.
    ys = [150, 112, 74, 36]
    parts = [path("l", (100, ys[0]), (100, ys[-1])), path("l", (100, ys[-1]), (100, 10), dashed=True)]
    for k, y in enumerate(ys):
        parts.append(dot("a", 100, y))
        parts.append(text(116, y + 5, ["ℚ", "ℚ(√2)", "ℚ(⁴√2)", "ℚ(⁸√2)"][k], anchor="start"))
        if k:
            parts.append(text(84, y + 24, "2", size=13))
    save(me, "halving", 164, parts)


def no_preferred_root():
    me = "dev.fld.embeddings.splitting-unique.no-preferred-root"
    # Two planes, each with its two square roots of -1. The friend's y sits at a third of a turn.
    r, cy = 36, 82
    A, B = (56, cy), (200, cy)
    parts = [box(8, 14, 96, 136, "wash", 10), box(152, 14, 96, 136, "wash", 10)]
    for cx, _ in (A, B):
        parts += [path("h", (cx - 44, cy), (cx + 44, cy)), path("h", (cx, 20), (cx, 144)), text(cx + 32, cy + 16, "1"), dot("c", cx + r, cy, 3)]
    up, down = cy - r, cy + r
    parts += [arrow(A[0], up, B[0], up, 27), arrow(A[0], down, B[0], down, 27), arrow(A[0], up, B[0], down, 27, "h"), arrow(A[0], down, B[0], up, 27, "h")]
    parts += [dot("a", A[0], up), dot("b", A[0], down), dot("a", B[0], up), dot("a", B[0], down)]
    parts += [text(A[0] - 14, up + 2, "x", "i"), text(A[0] - 18, down + 8, "−x", "i")]
    y = (B[0] + r * math.cos(2 * math.pi / 3), cy - r * math.sin(2 * math.pi / 3))
    parts += [dot("c", *y, 3), text(y[0] - 11, y[1] + 11, "y", "i")]
    save(me, "planes", 158, parts)
    # Climbing: each step on the left asks for a root on the right.
    ys = [142, 94, 46]
    parts = [path("l", (62, ys[0]), (62, ys[2])), path("l", (194, ys[0]), (194, ys[2]))]
    for k, y in enumerate(ys):
        parts += [arrow(62, y, 194, y, 12), dot("a", 62, y), dot("b", 194, y)]
        parts.append(text(52, y + 5, ["K", "K(a<tspan dy=\"4\" font-size=\"11\">1</tspan><tspan dy=\"-4\">)</tspan>", "L"][k], "i", anchor="end"))
    parts += [path("l", (194, ys[2]), (194, 14), dashed=True), text(206, 24, "Ω", "", anchor="start"), text(128, ys[0] - 8, "σ", "i"), text(128, ys[1] - 8, "choose a root", size=12), text(128, ys[2] - 8, "choose a root", size=12)]
    save(me, "climb", 156, parts)
    # The four roots of X^4 - 2.
    cx, cy, r = 128, 78, 54
    parts = [path("h", (28, cy), (228, cy)), path("h", (cx, 8), (cx, 148)), circle(cx, cy, r)]
    parts += [dot("a", cx + r, cy), dot("a", cx - r, cy), dot("b", cx, cy - r), dot("b", cx, cy + r)]
    parts += [text(cx + r + 8, cy - 9, "⁴√2", anchor="start"), text(cx - r - 8, cy - 9, "−⁴√2", anchor="end"), text(cx + 10, cy - r - 6, "i⁴√2", anchor="start"), text(cx + 10, cy + r + 16, "−i⁴√2", anchor="start")]
    save(me, "stuck", 156, parts)
    # There and back.
    parts = [bent(66, 78, 194, 78, 46, 9), bent(194, 78, 66, 78, 46, 9), text(56, 84, "L", "i"), text(204, 84, "L′", "i"), text(130, 46, "τ", "i"), text(130, 122, "τ′" + sup("−1"), "i")]
    parts += ['<path class="l" fill="none" d="M44 70C8 40 8 116 44 88"/>', head(44, 88, 0.8, -0.6), text(10, 84, "σ", "i")]
    save(me, "compare", 134, parts)


def all_or_none():
    me = "dev.fld.embeddings.normal.all-or-none"
    # One place for both square roots, three places for three cube roots. The three discs meet only around the centre.
    parts = [circle(50, 84, 44), dot("c", 50, 84, 3), text(50, 102, "ℚ", size=13), dot("a", 28, 72), dot("a", 72, 72), text(28, 62, "−√2", size=13), text(72, 62, "√2", size=13)]
    cx, cy, d = 168, 84, 34
    names = ["c", "ωc", "ω²c"]
    for k in range(3):
        t = 2 * math.pi * k / 3
        x, y = cx + d * math.cos(t), cy - d * math.sin(t)
        # Drops that share only the centre.
        r = 28
        a, b = t + 0.62, t - 0.62
        p, q = (cx + 62 * math.cos(a), cy - 62 * math.sin(a)), (cx + 62 * math.cos(b), cy - 62 * math.sin(b))
        parts.append(f'<path class="h" fill="none" d="M{cx:.1f} {cy:.1f}L{p[0]:.1f} {p[1]:.1f}A{r + 10} {r + 10} 0 0 1 {q[0]:.1f} {q[1]:.1f}Z"/>')
        parts += [dot("a", cx + 54 * math.cos(t), cy - 54 * math.sin(t)), text(cx + 34 * math.cos(t), cy - 34 * math.sin(t) + 5, names[k], "i", size=13)]
    parts.append(dot("c", cx, cy, 3))
    parts.append(text(cx - 12, cy + 4, "ℚ", size=13))
    save(me, "places", 168, parts)
    # The round of three implications.
    V = [(128, 26), (214, 122), (42, 122)]
    parts = [box(66, 8, 124, 34), box(156, 106, 96, 40), box(4, 106, 96, 40)]
    parts += [text(128, 30, "(a) all roots or none", size=13), text(204, 123, "(b) one", size=13), text(204, 139, "polynomial", size=13), text(52, 131, "(c) one place", size=13)]
    parts += [arrow(158, 42, 200, 106, 6), arrow(156, 126, 100, 126, 6), arrow(56, 106, 98, 42, 6)]
    save(me, "round", 154, parts)
    # Fields inside Q(c, w). The four in the middle all lie between the bottom and the top; the height is the degree.
    q = {"L": (128, 22), "w": (38, 112), "c1": (120, 76), "c2": (174, 76), "c3": (226, 76), "Q": (128, 152)}
    parts = [path("l", q["Q"], q[k]) for k in ("w", "c1", "c2", "c3")] + [path("l", q[k], q["L"]) for k in ("w", "c1", "c2", "c3")]
    parts += [dot("b" if k == "w" else "a", *v) for k, v in q.items()]
    parts += [text(128, 12, "ℚ(c, ω)", size=13), text(20, 100, "ℚ(ω)", size=13), text(100, 74, "ℚ(c)", size=12), text(149, 83, "ℚ(ωc)", size=12), text(230, 64, "ℚ(ω²c)", size=12), text(142, 164, "ℚ", size=13)]
    parts += [text(78, 142, "2", size=13), text(76, 58, "3", size=13), text(116, 122, "3", size=13), text(118, 54, "2", size=13)]
    save(me, "between", 172, parts)


def consistent_choices():
    me = "dev.fld.embeddings.count.consistent-choices"
    # The eight choices of signs as the corners of a cube; the four with product + are filled.
    def corner(e, d, s):
        return 104 + 40 * e + 26 * s, 78 - 36 * d - 18 * s
    V = [(e, d, s) for e in (1, -1) for d in (1, -1) for s in (1, -1)]
    parts = [path("h", corner(*v), corner(*w)) for i, v in enumerate(V) for w in V[i + 1:] if sum(a != b for a, b in zip(v, w)) == 1]
    for v in V:
        x, y = corner(*v)
        parts.append(dot("a" if v[0] * v[1] == v[2] else "c", x, y, 5 if v[0] * v[1] == v[2] else 4))
        right = v[0] == 1
        parts.append(text(x + (11 if right else -11), y + (-6 if v[2] == 1 else 14), "".join("+" if k == 1 else "−" for k in v), anchor="start" if right else "end", size=13))
    save(me, "signs", 164, parts)
    # A tree that branches twice.
    top, mid, low = 24, 78, 132
    X1, X2 = [70, 186], [36, 104, 152, 220]
    parts = [path("l", (128, top), (x, mid)) for x in X1] + [path("l", (X1[k // 2], mid), (x, low)) for k, x in enumerate(X2)]
    parts += [dot("a", 128, top)] + [dot("a", x, mid) for x in X1] + [dot("a", x, low) for x in X2]
    parts += [text(142, top + 2, "ℚ", anchor="start"), text(82, 48, "√2", size=13), text(178, 48, "−√2", size=13)]
    parts += [text(x, low + 20, n, size=13) for x, n in zip(X2, ["√3", "−√3", "√3", "−√3"])]
    save(me, "tree", 160, parts)
    # Five branches, and five in one.
    parts = []
    for cx, spread in ((66, 22), (190, 0)):
        xs = [cx + spread * (k - 2) for k in range(5)]
        parts += [path("l", (cx, 22), (x, 104)) for x in (xs if spread else xs[:1])] + [dot("a", cx, 22)] + [dot("a", x, 104) for x in (xs if spread else xs[:1])]
    parts += [circle(190, 104, 9 + 3 * k) for k in range(4)]
    parts += [text(66, 134, "five roots", size=13), text(190, 140, "one root, five times", size=13)]
    save(me, "line", 150, parts)
    # The values of sqrt 6 under four embeddings.
    X = [40, 98, 158, 216]
    lab = [("+", "+"), ("−", "−"), ("+", "−"), ("−", "+")]
    parts = []
    for k, x in enumerate(X):
        u = 69 if k < 2 else 187
        parts += [arrow(x, 44, u, 108, 9), dot("a", x, 44), text(x, 30, lab[k][0] + lab[k][1], size=13)]
    parts += [dot("b", 69, 108), dot("b", 187, 108), text(69, 130, "√6", size=13), text(187, 130, "−√6", size=13)]
    save(me, "values", 140, parts)


def roots_coincide():
    me = "dev.fld.embeddings.perfect.roots-coincide"
    # The graph of (x - 2)^2 (x + 3), 26 units to 1 across, 1.7 units to 1 upwards.
    ox, oy = 126, 112
    P = [(ox + 26 * x, oy - 1.7 * (x - 2) ** 2 * (x + 3)) for x in [-3.42 + 0.06 * k for k in range(125)] if (x - 2) ** 2 * (x + 3) < 62]
    parts = [path("h", (20, oy), (240, oy)), path("h", (ox, 10), (ox, 160)), path("l", *P)]
    parts += [dot("b", ox - 78, oy), dot("a", ox + 52, oy), text(ox - 66, oy + 18, "−3", size=13), text(ox + 52, oy + 20, "2", size=13), text(ox - 8, oy + 16, "0", size=13)]
    save(me, "touch", 170, parts)
    # Squaring in the field with four elements.
    pts = {"0": (40, 48), "1": (96, 48), "a": (152, 48), "a+1": (222, 48)}
    parts = [dot("a", *v) for v in pts.values()] + [text(v[0], v[1] + 24, k.replace("+", " + "), "" if k in "01" else "i") for k, v in pts.items()]
    for k in "01":
        x, y = pts[k]
        parts += [f'<path class="l" fill="none" d="M{x - 6} {y - 8}C{x - 20} {y - 38} {x + 20} {y - 38} {x + 6} {y - 8}"/>', head(x + 6, y - 8, -0.35, 0.94)]
    parts += [bent(152, 48, 222, 48, 30, 10), bent(222, 48, 152, 48, 30, 10)]
    save(me, "four", 84, parts)


def which_permutations():
    me = "dev.fld.symmetry.relations.which-permutations"
    # The roots of x^4 = 2, 62 units to 1.
    c, u, ox, oy = 2 ** 0.25, 62, 128, 98
    P = [(ox + u * c * math.cos(k * math.pi / 2), oy - u * c * math.sin(k * math.pi / 2)) for k in range(4)]
    names = [("c", 14, 5, "start"), ("ic", 12, 0, "start"), ("−c", -12, 5, "end"), ("−ic", 12, 10, "start")]
    parts = [path("h", P[k], P[(k + 1) % 4]) for k in range(4)] + [path("l", P[0], P[2], dashed=True), path("l", P[1], P[3], dashed=True)]
    parts += [dot("a", *p) for p in P] + [text(p[0] + n[1], p[1] + n[2], n[0], "i", n[3]) for p, n in zip(P, names)]
    save(me, "square", 194, parts)
    # The two orbits of (x^2 - 2)(x^2 - 3), 62 units to 1.
    parts = [path("h", (8, 60), (248, 60)), path("h", (128, 55), (128, 65)), text(128, 80, "0", size=13)]
    for r, cls, bend, n, dy in ((2 ** 0.5, "a", 1, "2", -9), (3 ** 0.5, "b", -1, "3", 19)):
        x = 62 * r
        h = 48 * bend
        parts += [f'<path class="l" fill="none" d="M{128 - x:.1f} {60 - 9 * bend}C{128 - x * 0.7:.1f} {60 - h} {128 + x * 0.7:.1f} {60 - h} {128 + x:.1f} {60 - 9 * bend}"/>']
        parts += [dot(cls, 128 + s * x, 60) for s in (1, -1)]
        parts += [text(128 + s * (x + (-14 if n == "2" else 6)), 60 + (19 if n == "2" else -10), ("" if s == 1 else "−") + "√" + n, size=13) for s in (1, -1)]
    save(me, "orbits", 116, parts)
    # The quarter turn of the roots; 1, i and 0 do not move, sqrt 2 and its negative change places.
    parts = [path("h", (18, oy), (238, oy)), path("h", (ox, 10), (ox, 186))]
    for k in range(4):
        a, b = k * math.pi / 2 + 0.17, (k + 1) * math.pi / 2 - 0.17
        R = u * c
        p, q = (ox + R * math.cos(a), oy - R * math.sin(a)), (ox + R * math.cos(b), oy - R * math.sin(b))
        parts += [f'<path class="l" fill="none" d="M{p[0]:.1f} {p[1]:.1f}A{R:.1f} {R:.1f} 0 0 0 {q[0]:.1f} {q[1]:.1f}"/>', head(*q, -math.sin(b), -math.cos(b))]
    parts += [dot("a", *p) for p in P]
    parts += [dot("b", ox + u, oy, 4), dot("b", ox, oy - u, 4), text(ox + u - 4, oy + 17, "1", size=13), text(ox - 8, oy - u + 4, "i", "i", "end", 13)]
    r = u * 2 ** 0.5
    parts += [dot("c", ox + r, oy, 4), dot("c", ox - r, oy, 4), text(ox + r + 9, oy - 9, "√2", size=13), text(ox - r - 9, oy - 9, "−√2", size=13)]
    save(me, "turn", 196, parts)
    # The regular pentagon and the star of its diagonals.
    parts = []
    for cx, step in ((64, 1), (192, 2)):
        V = [(cx + 48 * math.cos(2 * math.pi * k / 5), 62 - 48 * math.sin(2 * math.pi * k / 5)) for k in range(5)]
        parts += [path("l", V[k], V[(k + step) % 5]) for k in range(5)] + [dot("b" if k == 0 else "a", *V[k], 4) for k in range(5)]
    save(me, "pentagon", 124, parts)


def as_many_as_the_degree():
    me = "dev.fld.symmetry.torsor.as-many-as-the-degree"
    # Doubling an angle: 40, 80, 160, 320 degrees, with their cosines on the axis.
    ox, oy, R = 128, 100, 82
    parts = [circle(ox, oy, R), path("h", (ox - R - 14, oy), (ox + R + 14, oy))]
    P = {d: (ox + R * math.cos(math.radians(d)), oy - R * math.sin(math.radians(d))) for d in (40, 80, 160, 320)}
    for d, (x, y) in P.items():
        parts += [path("l", (x, y), (x, oy), dashed=True)]
    for d, (x, y) in P.items():
        parts += [dot("c" if d == 320 else "a", x, y), dot("b", x, oy, 4) if d != 320 else ""]
        parts += [text(ox + (R + (28 if d == 320 else 20)) * math.cos(math.radians(d)), oy - (R + (24 if d == 320 else 14)) * math.sin(math.radians(d)) + 5, f"{d}°", size=13)]
    save(me, "doubling", 200, [q for q in parts if q])
    # Embeddings as dots; those with the same image are joined.
    parts = []
    for y, groups, name in ((30, [[40, 92, 144, 196]], "ℚ(√2, √3)"), (92, [[40, 92], [144, 196]], "ℚ(∜2)"), (154, [[40], [92], [144]], "ℚ(∛2)")):
        for g in groups:
            parts += [box(g[0] - 14, y - 14, g[-1] - g[0] + 28, 28, "wash", 14)]
            parts += [path("l", (a, y), (b, y)) for a, b in zip(g, g[1:])] + [dot("a", x, y) for x in g]
        parts += [text(26, y + 31, name, size=13, anchor="start")]
    save(me, "rows", 192, parts)


def what_is_left():
    me = "dev.fld.symmetry.larger-base.what-is-left"
    # The square of the roots with the axis that a real base leaves.
    c, u, ox, oy = 2 ** 0.25, 62, 128, 98
    P = [(ox + u * c * math.cos(k * math.pi / 2), oy - u * c * math.sin(k * math.pi / 2)) for k in range(4)]
    names = [("c", 12, -8, "start"), ("ic", 12, 0, "start"), ("−c", -12, -8, "end"), ("−ic", 12, 10, "start")]
    parts = [path("h", P[k], P[(k + 1) % 4]) for k in range(4)] + [path("l", (12, oy), (244, oy))]
    parts += [arrow(*P[1], *P[3], 12), head(P[1][0], P[1][1] + 12, 0, -1)]
    parts += [dot("b" if k % 2 == 0 else "a", *p) for k, p in enumerate(P)] + [text(p[0] + n[1], p[1] + n[2], n[0], "i", n[3]) for p, n in zip(P, names)]
    save(me, "square", 194, parts)
    # The parallelogram of the fields, with equal marks on the sides that have the same group.
    A, B, C, D = (128, 26), (58, 86), (198, 118), (128, 178)
    parts = [path("l", A, B), path("l", A, C), path("l", B, D), path("l", C, D)]
    for p, q in ((A, C), (B, D)):
        d = math.hypot(q[0] - p[0], q[1] - p[1])
        ex, ey = (q[0] - p[0]) / d, (q[1] - p[1]) / d
        for t in (-3, 3):
            mx, my = (p[0] + q[0]) / 2 + t * ex, (p[1] + q[1]) / 2 + t * ey
            parts += [path("l", (mx - 7 * ey, my + 7 * ex), (mx + 7 * ey, my - 7 * ex))]
    parts += [dot("a", *v) for v in (A, B, C)] + [dot("b", *D)]
    parts += [text(128, 14, "LE", "i"), text(44, 91, "L", "i", "end"), text(212, 123, "E", "i", "start"), text(128, 201, "L ∩ E", "i")]
    save(me, "diamond", 210, parts)


def one_coordinate_each():
    me = "dev.fld.symmetry.tensor.one-coordinate-each"
    # Pairs of roots as arrays. Two pairs have the same dot if an automorphism of the splitting field carries one to the other.
    parts = []
    for x0, n, kind, name in ((14, 2, lambda i, j: (j - i) % 2, "X² − 2"), (80, 3, lambda i, j: int(i != j), "X³ − 2"), (176, 3, lambda i, j: (j - i) % 3, "X³ − 3X + 1")):
        d = 26
        parts += [box(x0 - 11, 100 - (n - 1) * d - 11, (n - 1) * d + 22, (n - 1) * d + 22)]
        parts += [dot("abc"[kind(i, j)], x0 + i * d, 100 - j * d) for i in range(n) for j in range(n)]
        parts += [text(x0 + (n - 1) * d / 2, 134, name, size=13)]
    save(me, "arrays", 144, parts)
    # The square of all pairs of points for a cyclic group with three elements: one broken diagonal for each element.
    ox, oy, d = 76, 158, 52
    P = lambda i, j: (ox + i * d, oy - j * d)
    parts = []
    for g, cls in ((0, "a"), (1, "b"), (2, "c")):
        pts = [(i, (i + g) % 3) for i in range(3)]
        parts += [path("l", P(*p), P(*q), dashed=g > 0) for p, q in zip(pts, pts[1:]) if q[1] == p[1] + 1]
        parts += [dot(cls, *P(*p)) for p in pts]
    parts += [text(ox + d, oy + 32, "your point", size=13), text(16, oy - 2 * d - 20, "my point", anchor="start", size=13)]
    save(me, "diagonals", 200, parts)


FIGURES = {"room-to-divide": room_to_divide, "one-equation-or-none": one_equation_or_none, "sum-of-two-roots": sum_of_two_roots, "no-preferred-root": no_preferred_root, "all-or-none": all_or_none, "consistent-choices": consistent_choices, "roots-coincide": roots_coincide, "which-permutations": which_permutations, "as-many-as-the-degree": as_many_as_the_degree, "what-is-left": what_is_left, "one-coordinate-each": one_coordinate_each}

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        FIGURES[name]()
