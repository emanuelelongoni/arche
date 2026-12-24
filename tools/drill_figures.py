"""Draw the figures of library/drills, in the style of the readings (web/DESIGN.md).

    python3 tools/drill_figures.py

Margin figures are 256 wide. A region is a wash, a set of points is dots, a map runs downward. Positions that
state something (which element lies in which coset) are computed here and not placed by hand.
"""
import itertools as it
import math
import pathlib

HERE = pathlib.Path(__file__).resolve().parents[1] / "library/drills/figures"
KIND = "abc"
n1 = lambda x: f"{x:.1f}".rstrip("0").rstrip(".")


class Fig:
    def __init__(self, name, h, w=256):
        self.name, self.h, self.w, self.out = name, h, w, []

    def __enter__(self):
        return self

    def __exit__(self, kind, *_):
        if kind is None:
            (HERE / f"{self.name}.svg").write_text(
                f'<svg class="fig" viewBox="0 0 {self.w} {self.h}" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">\n'
                + "\n".join(self.out) + "\n</svg>\n")

    def raw(self, s):
        self.out.append(s)

    def dot(self, x, y, k="a", r=4.6):
        self.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{r}"/>')

    def path(self, d, k="l", more=""):
        self.raw(f'<path class="{k}" d="{d}"{more}/>')

    def line(self, x, y, u, v, k="l"):
        self.path(f"M{n1(x)} {n1(y)}L{n1(u)} {n1(v)}", k)

    def box(self, x, y, w, h, k="wash", r=16):
        self.raw(f'<rect class="{k}" x="{n1(x)}" y="{n1(y)}" width="{n1(w)}" height="{n1(h)}" rx="{r}"/>')

    def text(self, x, y, s, at="middle", size=None):
        """Between underscores: italic mathematics."""
        parts = s.split("_")
        body = "".join(f'<tspan class="i">{p}</tspan>' if i % 2 else p for i, p in enumerate(parts))
        extra = f' style="font-size:{size}px"' if size else ""
        self.raw(f'<text x="{n1(x)}" y="{n1(y)}" text-anchor="{at}"{extra}>{body}</text>')

    def arrow(self, x, y, u, v, bend=0, k="l", cut=(8, 8), head=4.2):
        """A curved arrow, stopping short of both ends, its head along the curve."""
        d = math.hypot(u - x, v - y)
        nx, ny = -(v - y) / d, (u - x) / d
        cx, cy = (x + u) / 2 + nx * bend, (y + v) / 2 + ny * bend
        a, b = math.hypot(cx - x, cy - y), math.hypot(u - cx, v - cy)
        x, y = x + (cx - x) / a * cut[0], y + (cy - y) / a * cut[0]
        tx, ty = (u - cx) / b, (v - cy) / b
        u, v = u - tx * cut[1], v - ty * cut[1]
        self.path(f"M{n1(x)} {n1(y)}Q{n1(cx)} {n1(cy)} {n1(u)} {n1(v)}", k)
        p = [(u - head * (tx * 1.25 + s * ty * .8), v - head * (ty * 1.25 - s * tx * .8)) for s in (1, -1)]
        self.path(f"M{n1(p[0][0])} {n1(p[0][1])}L{n1(u)} {n1(v)}L{n1(p[1][0])} {n1(p[1][1])}", k)

    def loop(self, x, y, k="l"):
        self.path(f"M{n1(x - 4)} {n1(y - 8)}C{n1(x - 15)} {n1(y - 28)} {n1(x + 15)} {n1(y - 28)} {n1(x + 4)} {n1(y - 8)}", k)
        self.path(f"M{n1(x + 3)} {n1(y - 13.5)}L{n1(x + 4)} {n1(y - 8)}L{n1(x + 9)} {n1(y - 11)}", k)


mul = lambda a, b: tuple(a[i] for i in b)
inv = lambda a: tuple(a.index(i) for i in range(len(a)))
e, s, t, u, r, q = (0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)
NAME = {e: "_e_", s: "(1 2)", t: "(1 3)", u: "(2 3)", r: "(1 2 3)", q: "(1 3 2)"}
S3, H = [e, s, t, u, r, q], [e, s]
assert mul(t, s) == r and mul(s, t) == q

# What (1 3)(1 2) does to each number, right factor first.
with Fig("strands", 148) as f:
    xs = (70, 128, 186)
    for i, x in enumerate(xs):
        k = KIND[i]
        y1, y2 = xs[s[i]], xs[t[s[i]]]
        f.path(f"M{x} 26C{x} 46 {y1} 44 {y1} 66C{y1} 86 {y2} 86 {y2} 108")
        for a, b in ((x, 26), (y1, 66), (y2, 108)):
            f.dot(a, b, k)
        f.text(x, 14, str(i + 1)); f.text(x, 130, str(i + 1))
    f.text(26, 50, "(1 2)"); f.text(26, 91, "(1 3)")

# Left cosets are the rows; right cosets lie across them.
with Fig("sides", 172) as f:
    rows = [[g, mul(g, s)] for g in (e, t, u)]
    pos = {g: (84 + 92 * j, 30 + 48 * i) for i, row in enumerate(rows) for j, g in enumerate(row)}
    for i in range(3):
        f.box(34, 12 + 48 * i, 188, 36, r=18)
    for i, g in enumerate((e, t, u)):
        a, b = pos[g], pos[mul(s, g)]
        f.dot(*a, KIND[i]); f.dot(*b, KIND[i])
        if a[1] != b[1]:
            f.line(a[0] + 5, a[1] + (3 if b[1] > a[1] else -3), b[0] - 5, b[1] - (3 if b[1] > a[1] else -3))
        else:
            f.line(a[0] + 7, a[1], b[0] - 7, b[1])
    for g, (x, y) in pos.items():
        f.text(x + (-11 if x < 128 else 11), y + 4.5, NAME[g], "end" if x < 128 else "start", 11.5)
    f.text(128, 166, "rows: _gH_ · lines: _Hg_")

# gH, Hg and gHg^-1 for g = (1 3).
with Fig("three", 150) as f:
    sets = [("_gH_", {mul(t, h) for h in H}), ("_Hg_", {mul(h, t) for h in H}), ("_gHg_⁻¹", {mul(mul(t, h), inv(t)) for h in H})]
    order = [e, u, t, r, q]
    for j, g in enumerate(order):
        f.text(74 + 40 * j, 14, NAME[g], size=11.5)
    for i, (label, S) in enumerate(sets):
        y = 40 + 40 * i
        f.text(22, y + 4.5, label)
        js = [j for j, g in enumerate(order) if g in S]
        f.path(f"M56 {y}H246", "h")
        for j in js:
            f.dot(74 + 40 * j, y, KIND[i], 6)

# The line y = 2x through the origin, with equal scales, and its translate by v.
with Fig("line", 172) as f:
    (ox, oy), v = (112, 104), (52, 12)
    f.path(f"M14 {oy}H246M{ox} 162V8", "h")
    for x, y in ((ox, oy), (ox + v[0], oy + v[1])):
        f.line(x - (160 - y) / 2, 160, x + (y - 8) / 2, 8)
    for k in (-1, 0, 1):
        x, y = ox + 20 * k, oy - 40 * k
        f.dot(x, y, "a"); f.dot(x + v[0], y + v[1], "b")
        f.arrow(x, y, x + v[0], y + v[1], 0)
    f.text(148, 18, "_H_", "end"); f.text(202, 62, "_v_ + _H_", "start")
    f.text(104, 120, "0", "end")

# Cosets of the circle in the non-zero complex numbers.
with Fig("circles", 184) as f:
    f.path("M22 92H234M128 6V178", "h")
    for i, R in enumerate((25, 50, 75)):
        f.raw(f'<circle class="l" cx="128" cy="92" r="{R}"/>')
        for a in ((20, 140, 255), (65, 200), (120, 330, 235))[i]:
            f.dot(128 + R * math.cos(math.radians(a)), 92 - R * math.sin(math.radians(a)), KIND[i])
    f.dot(128, 92, "x", 2.6)
    for i, R in enumerate((25, 50, 75)):
        f.text(128 + R + 4, 106, str(i + 1), "start", 12)
    f.text(112, 62, "_H_", "end")

# Every coset has as many names as elements.
with Fig("names", 128) as f:
    f.box(150, 14, 74, 84, r=34)
    ys = (34, 56, 78)
    for i, y in enumerate(ys):
        f.dot(176, y, "b"); f.arrow(70, y, 150, 56, 0, cut=(6, 4)); f.text(56, y + 4.5, ("_aH_", "_bH_", "_cH_")[i])
        f.text(190, y + 4.5, ("_a_", "_b_", "_c_")[i], "start")
    f.text(187, 118, "one coset"); f.text(56, 118, "three names")

# S4 cut by the question where 4 goes.
with Fig("where4", 176) as f:
    f.text(128, 14, "Where does 4 go?")
    S4 = list(it.permutations(range(4)))
    for j in range(4):
        x = 36 + 61 * j
        f.arrow(128, 16, x, 48, 0, cut=(10, 4))
        f.box(x - 22, 50, 44, 98, r=20)
        cell = [g for g in S4 if g[3] == j]
        assert len(cell) == 6
        for m in range(6):
            f.dot(x - 8 + 16 * (m % 2), 70 + 28 * (m // 2), "a" if j == 3 else "b" if j % 2 else "c", 4.2)
        f.text(x, 168, "to " + str(j + 1), size=12)

# Two sets of shape {0, x, y} in Z/12: four translates that fit.
with Fig("tiles", 178) as f:
    X, Y, R = 128, 88, 62
    P = lambda i, R=R: (X + R * math.sin(math.radians(30 * i)), Y - R * math.cos(math.radians(30 * i)))
    for j in range(4):
        a, b = P(3 * j), P(3 * j + 2)
        f.path(f"M{n1(a[0])} {n1(a[1])}A{R} {R} 0 0 1 {n1(b[0])} {n1(b[1])}", "band", ' fill="none" stroke="var(--moss-soft)" stroke-width="21" stroke-linecap="round"')
        for i in range(3):
            f.dot(*P(3 * j + i), "abcb"[j])
    for i in range(12):
        x, y = P(i, 41); f.text(x, y + 4.5, str(i), size=12)
    f.text(X, Y + 4.5, "4 × 3")

# The three properties, each broken once, in a relation given by a set.
with Fig("properties", 196) as f:
    f.dot(54, 38); f.dot(100, 38); f.loop(54, 38); f.loop(100, 38); f.text(134, 40, "reflexive: _e_ ∈ _H_", "start", 13)
    f.dot(54, 98); f.dot(100, 98); f.arrow(54, 98, 100, 98, -11); f.arrow(100, 98, 54, 98, -11); f.text(134, 102, "symmetric: inverses", "start", 13)
    f.dot(40, 172); f.dot(77, 146); f.dot(114, 172)
    f.arrow(40, 172, 77, 146, -6); f.arrow(77, 146, 114, 172, -6); f.arrow(40, 172, 114, 172, 8); f.text(134, 162, "transitive: products", "start", 13)

# Equal fibres and unequal ones, over the same three points.
with Fig("uneven", 146) as f:
    for i, (x, m) in enumerate(((56, 1), (128, 4), (200, 2))):
        top = 100 - 20 * m
        f.box(x - 17, top - 12, 34, 20 * m + 10, r=17)
        for j in range(m):
            f.dot(x, top + 5 + 20 * j, KIND[i])
        f.path(f"M{x} {100}V122"); f.dot(x, 127, KIND[i], 5.4)

# Points of Y that no x is sent to.
with Fig("missed", 146) as f:
    for i, x in enumerate((44, 92, 140)):
        f.box(x - 17, 12, 34, 74, r=17)
        for j in range(3):
            f.dot(x, 29 + 20 * j, KIND[i])
        f.path(f"M{x} 86V112"); f.dot(x, 118, KIND[i], 5.4)
    f.box(20, 104, 224, 28, "h", 14)
    f.raw('<circle class="x" cx="188" cy="118" r="5"/>'); f.raw('<circle class="x" cx="218" cy="118" r="5"/>')
    f.text(12, 122, "_Y_", "end"); f.text(12, 54, "_X_", "end")

# Powers of one element in a group with seven.
with Fig("prime", 176) as f:
    P = lambda i, R=64: (128 + R * math.sin(2 * math.pi * i / 7), 90 - R * math.cos(2 * math.pi * i / 7))
    for i in range(7):
        f.arrow(*P(3 * i), *P(3 * i + 3), 0, cut=(7, 8))
    for i in range(7):
        f.dot(*P(i), "b" if i else "a")
    names = ["_e_", "_g_", "_g_²", "_g_³", "_g_⁴", "_g_⁵", "_g_⁶"]
    for i in range(7):
        x, y = P(3 * i, 81); f.text(x, y + 4.5, names[i])

# The divisors of 24, those that are multiples of 4 and of 6 marked.
with Fig("divisors", 178) as f:
    D = {d: None for d in range(1, 25) if 24 % d == 0}
    for d in D:
        two = next(k for k in range(5) if d % 2 ** (k + 1)); three = d % 3 == 0
        D[d] = (92 + 72 * three, 152 - 38 * two - 19 * three)
    for d, x in D.items():
        for c in (2, 3):
            if d * c in D:
                f.line(*x, *D[d * c])
    for d, (x, y) in D.items():
        ok = d % 4 == 0 and d % 6 == 0
        f.raw(f'<circle class="{"a" if ok else "c"}" cx="{x}" cy="{y}" r="12"/>')
        f.raw(f'<text x="{x}" y="{y + 4.5}" text-anchor="middle"' + (' style="fill:var(--air)"' if ok else "") + f">{d}</text>")

# Where can g²H be, when g is not in H? With two cosets one place is left, with three there are two.
with Fig("twothree", 168) as f:
    for x, k in ((56, 2), (174, 3)):
        hh = 108 / k
        for j in range(k):
            f.box(x - 34, 12 + j * hh, 68, hh - 6, r=14)
            f.text(x, 12 + j * hh + hh / 2 + 1.5, "_H_" if j == k - 1 else ("_gH_" if j == 0 else "?"))
        y0 = 12 + hh / 2 - 3
        for j in range(1, k):
            f.arrow(x + 20, y0, x + 20, y0 + j * hh, -26 if j == k - 1 else -12, cut=(8, 8))
        f.text(x + 41, 66, "_g_²_H_" + (" ?" if k == 3 else ""), "start", 12)
        f.text(x, 142, f"index {k}")
    f.text(128, 162, "_g_ not in _H_", size=12)

# Transversals {0,1,2} and {0,1,-1} of 3Z.
with Fig("transversal", 142) as f:
    for j in range(-3, 6):
        x, y = 128 + 56 * ((j % 3) - 1), 34 + 34 * (j // 3 + 1)
        if j == 0:
            for c in range(3):
                f.box(128 + 56 * (c - 1) - 19, 14, 38, 108, r=19)
    for j in range(-3, 6):
        x, y = 128 + 56 * ((j % 3) - 1), 34 + 34 * (j // 3 + 1)
        chosen = j in (0, 1, -1)
        if chosen:
            f.dot(x, y, "a", 12)
        f.raw(f'<text x="{x}" y="{y + 4.5}" text-anchor="middle"' + (' style="fill:var(--air)"' if chosen else "") + f'>{str(j).replace("-", "−")}</text>')
    f.text(128, 138, "_T_ = {0, 1, −1}")

# All of Z matched with 2Z.
with Fig("half", 104) as f:
    for i in range(-2, 4):
        x = 109 + 38 * i
        f.text(x, 14, str(i).replace("-", "−")); f.dot(x, 26, "b"); f.line(x, 33, x, 65); f.dot(x, 72, "a"); f.text(x, 94, str(2 * i).replace("-", "−"))
    for x in (8, 248):
        f.text(x, 30, "…"); f.text(x, 76, "…")

# The odd integers and their two translates.
with Fig("odds", 98) as f:
    for i in range(9):
        x = 60 + 22 * i
        f.dot(x, 18, "b" if i % 2 else "c", 4.6 if i % 2 else 2.2)
        f.dot(x, 50, "a" if i % 2 == 0 else "c", 4.6 if i % 2 == 0 else 2.2)
        f.text(x, 80, str(i))
    f.text(40, 22, "_O_", "end"); f.text(40, 54, "1 + _O_", "end")

# n + 1 cosets among n: the walk H, gH, g²H, … comes back.
with Fig("comesback", 158) as f:
    P = [(128 + 62 * math.sin(2 * math.pi * i / 5), 82 - 56 * math.cos(2 * math.pi * i / 5)) for i in range(5)]
    for i, (x, y) in enumerate(P):
        f.box(x - 23, y - 14, 46, 28, r=14)
        f.text(x, y + 4.5, ("_H_", "_gH_", "_g_²_H_", "_g_³_H_", "…")[i], size=12.5)
    for i in range(4):
        f.arrow(*P[i], *P[i + 1], -8, cut=(24, 24))
    f.arrow(*P[4], *P[0], -8, cut=(24, 24), k="x")

# A group cut into equal pieces.
with Fig("pieces", 128) as f:
    for i in range(4):
        x = 38 + 60 * i
        f.box(x - 23, 10, 46, 90, r=22)
        for j in range(6):
            f.dot(x - 8 + 16 * (j % 2), 30 + 25 * (j // 2), "a" if i == 0 else "b" if i % 2 else "c", 4.2)
        f.text(x, 120, ("_H_", "_aH_", "_bH_", "_cH_")[i])

# G carries the coset H to every other one, and H itself to its conjugates.
for name, labels in (("movecosets", ("_aH_", "_bH_", "_cH_", "_dH_")), ("moveconjugates", ("_aHa_⁻¹", "_bHb_⁻¹", "_cHc_⁻¹", "_dHd_⁻¹"))):
    with Fig(name, 140) as f:
        P = [(128, 112), (42, 66), (96, 32), (160, 32), (214, 66)]
        for i in range(1, 5):
            f.arrow(*P[0], *P[i], 0, cut=(14, 10))
        for i, (x, y) in enumerate(P):
            f.dot(x, y, "a" if i == 0 else "b", 6)
        f.text(128, 134, "_H_")
        for p, l in zip(P[1:], labels):
            f.text(p[0], p[1] - 12, l)

# A group moves points round in circles of one size: H from the left, H from the right, and a group of seven.
for name, n, X0, step, R, labels in (("moveelements", 4, 46, 82, 27, ("_H_", "_Ha_", "_Hb_")), ("moveright", 4, 46, 82, 27, ("_H_", "_aH_", "_bH_")),
                                     ("seven", 7, 70, 116, 40, ("7 points", "7 points"))):
    with Fig(name, 62 + 2 * R) as f:
        for i, label in enumerate(labels):
            X, Y = X0 + step * i, R + 17
            P = [(X + R * math.sin(2 * math.pi * j / n), Y - R * math.cos(2 * math.pi * j / n)) for j in range(n)]
            for j in range(n):
                f.arrow(*P[j], *P[(j + 1) % n], -6, cut=(7, 8), head=3.4)
            for p in P:
                f.dot(*p, KIND[i])
            f.text(X, 2 * R + 46, label)

# Conjugates of H in S3 all contain e.
with Fig("conjugates", 162) as f:
    for i, a in enumerate((0, 120, 240)):
        f.raw(f'<ellipse cx="128" cy="55" rx="19" ry="45" fill="var(--moss-soft)" opacity=".75" transform="rotate({a} 128 84)"/>')
    f.dot(128, 84, "a", 5.4); f.text(128, 102, "_e_")
    for i, (a, g) in enumerate(((0, s), (120, t), (240, u))):
        x, y = 128 + 56 * math.sin(math.radians(a)), 84 - 56 * math.cos(math.radians(a))
        f.dot(x, y, "b")
        dx = {0: 24, 120: 8, 240: -8}[a]
        f.text(x + dx, y + (4.5 if a == 0 else 26), NAME[g], "start" if a != 240 else "end", 12)

# Two cuts of Z/12: columns by remainder mod 4, rows mod 6; a cell is empty or one class mod 12.
with Fig("twocuts", 186) as f:
    for c in range(4):
        f.text(74 + 48 * c, 14, str(c))
        f.box(74 + 48 * c - 17, 22, 34, 158, r=17)
    for w in range(6):
        f.text(30, 40 + 25 * w + 4.5, str(w))
        f.path(f"M44 {40 + 25 * w}H244", "h")
    for x in range(12):
        X, Y = 74 + 48 * (x % 4), 40 + 25 * (x % 6)
        f.raw(f'<circle class="c" cx="{X}" cy="{Y}" r="10.5"/>'); f.text(X, Y + 4.5, str(x), size=12)
    f.text(14, 14, "mod", "start", 11)

# Double cosets of H in S3: sizes 2 and 4.
with Fig("double", 132) as f:
    D = {frozenset(mul(mul(a, g), b) for a in H for b in H) for g in S3}
    small, big = sorted(D, key=len)
    assert (len(small), len(big)) == (2, 4)
    f.box(24, 8, 72, 94, r=26); f.box(112, 8, 120, 94, r=26)
    for i, g in enumerate(sorted(small)):
        f.dot(60, 28 + 42 * i, "a"); f.text(60, 48 + 42 * i, NAME[g], size=12)
    for i, g in enumerate(sorted(big)):
        X, Y = 144 + 56 * (i % 2), 28 + 42 * (i // 2)
        f.dot(X, Y, "b"); f.text(X, Y + 20, NAME[g], size=12)
    f.text(60, 122, "_HeH_"); f.text(172, 122, "_HgH_")

# One seating and its four turns.
with Fig("turns", 124) as f:
    for i in range(4):
        X = 34 + 62.6 * i
        f.raw(f'<circle class="wash" cx="{n1(X)}" cy="42" r="11"/>')
        for j, who in enumerate("ABCD"):
            a = math.radians(90 * ((j + i) % 4))
            f.text(X + 19 * math.sin(a), 42 - 20 * math.cos(a) + 4.5, who, size=12)
        f.path(f"M{n1(X)} 76Q{n1(X)} 92 {n1(128 + (X - 128) * .1)} 100")
    f.dot(128, 106, "a", 5.4)
    f.text(140, 118, "one arrangement", "start", 12)

# The six necklaces with four beads, and how many strings give each.
with Fig("necklaces", 150) as f:
    words = ["".join(w) for w in it.product("bw", repeat=4)]
    classes = {}
    for w in words:
        classes.setdefault(min(w[i:] + w[:i] for i in range(4)), set()).add(w)
    reps = sorted(classes, key=lambda w: (len(classes[w]), w.count("w")))
    assert [len(classes[w]) for w in reps] == [1, 1, 2, 4, 4, 4]
    for i, w in enumerate(reps):
        X, Y = 50 + 78 * (i % 3), 28 + 74 * (i // 3)
        f.raw(f'<circle class="l" cx="{X}" cy="{Y}" r="17"/>')
        for j, c in enumerate(w):
            a = math.radians(90 * j)
            f.dot(X + 17 * math.sin(a), Y - 17 * math.cos(a), "a" if c == "b" else "c", 5.2)
        f.text(X, Y + 38, str(len(classes[w])))

# Six people, three pairs.
with Fig("pairs", 104) as f:
    for i in range(3):
        X = 58 + 70 * i
        f.box(X - 28, 12, 56, 32, r=16); f.dot(X - 12, 28, KIND[i], 6); f.dot(X + 12, 28, KIND[i], 6)
        f.arrow(X - 12, 28, X + 12, 28, 26, cut=(9, 9), head=3.4); f.text(X, 62, "2", size=12)
    f.path("M58 74Q128 92 198 74"); f.text(128, 100, "3!", size=12)

# A set that g carries onto itself is made of circles of g.
with Fig("fixedset", 112) as f:
    f.box(14, 8, 228, 82, r=36)
    for i in range(3):
        X = 56 + 72 * i
        P = [(X + 22 * math.sin(2 * math.pi * j / 3), 52 - 22 * math.cos(2 * math.pi * j / 3)) for j in range(3)]
        for j in range(3):
            f.arrow(*P[j], *P[(j + 1) % 3], -5, cut=(7, 8), head=3.4)
        for p in P:
            f.dot(*p, KIND[i])
    f.text(128, 108, "_S_")

# A step in H leads from one element of a coset to another.
with Fig("steps", 108) as f:
    f.box(20, 12, 98, 66, r=32); f.box(138, 12, 98, 66, r=32)
    f.dot(48, 45, "a"); f.dot(92, 45, "a"); f.dot(166, 45, "b"); f.dot(210, 45, "b")
    f.arrow(48, 45, 92, 45, -16); f.arrow(92, 45, 48, 45, -16); f.arrow(166, 45, 210, 45, -16); f.arrow(210, 45, 166, 45, -16)
    f.text(48, 100, "_a_"); f.text(92, 100, "_ah_"); f.text(166, 100, "_b_"); f.text(210, 100, "_bk_")

# Eight 3-cycles, and room for six.
with Fig("room", 118) as f:
    for i in range(8):
        f.dot(37 + 26 * i, 20, "a" if i < 6 else "x", 5.4)
    f.box(20, 58, 164, 34, r=17)
    for i in range(6):
        f.dot(37 + 26 * i, 75, "c", 5.4); f.arrow(37 + 26 * i, 20, 37 + 26 * i, 75, 0)
    f.text(198, 80, "_H_"); f.text(128, 112, "eight 3-cycles, six places", size=12)

# The Klein group: every element is its own inverse.
with Fig("klein", 150) as f:
    K = [(0, 0), (1, 0), (0, 1), (1, 1)]
    L = ["_e_", "_x_", "_y_", "_xy_"]
    for i in range(4):
        f.text(92 + 40 * i, 18, L[i]); f.text(52, 46 + 28 * i, L[i])
        for j in range(4):
            p = K.index(((K[i][0] + K[j][0]) % 2, (K[i][1] + K[j][1]) % 2))
            if p == 0:
                f.dot(92 + 40 * j, 41.5 + 28 * i, "wash", 12)
            f.text(92 + 40 * j, 46 + 28 * i, L[p])
    f.path("M70 26H232M70 26V140", "h")
print(len(list(HERE.glob("*.svg"))), "figures")
