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

    def box(self, x, y, w, h, k="wash", r=16, digits=1):
        """More digits where an edge must meet another one exactly."""
        n = n1 if digits == 1 else lambda v: f"{round(v, digits):g}"
        self.raw(f'<rect class="{k}" x="{n(x)}" y="{n(y)}" width="{n(w)}" height="{n(h)}" rx="{r}"/>')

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


def doubling(f, parts, top=22, step=40):
    """v -> v + v among the remainders by n, from a left column to a right one. `parts`: the left edge and n of each."""
    for x, n in parts:
        for v in range(n):
            y, w = top + step * v, 2 * v % n
            f.text(x, y + 5, str(v)); f.text(x + 76, y + 5, str(v))
            f.arrow(x, y, x + 76, top + step * w, cut=(12, 12))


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

# The cut of G by K, seen in H and in aH: multiplication by a carries one to the other.
with Fig("chapters", 150) as f:
    for i, label in enumerate(("_H_", "_aH_")):
        X = 66 + 124 * i
        f.box(X - 36, 12, 72, 106, r=20)
        for j, small in enumerate((("_K_", "_hK_", "_h_′_K_"), ("_aK_", "_ahK_", "_ah_′_K_"))[i]):
            f.box(X - 28, 20 + 31 * j, 56, 27, "ab"[i], 10)
            f.raw(f'<text x="{X}" y="{38 + 31 * j}" text-anchor="middle"' + ' style="fill:var(--air);font-size:12px">' + "".join(f'<tspan class="i">{p}</tspan>' if n % 2 else p for n, p in enumerate(small.split("_"))) + "</text>")
        f.text(X, 138, label)
    for j in range(3):
        f.arrow(94, 33.5 + 31 * j, 162, 33.5 + 31 * j, 0, cut=(5, 5))
    f.text(128, 28, "_a_", size=12)

# The six remainders modulo 6, sorted first by parity.
with Fig("remainders", 144) as f:
    for i, label in enumerate(("even", "odd")):
        X = 76 + 104 * i
        f.box(X - 32, 10, 64, 110, r=20); f.text(X, 138, label, size=12.5)
        for j, rest in enumerate(x for x in range(6) if x % 2 == i):
            f.box(X - 24, 18 + 32 * j, 48, 28, "ab"[i], 10)
            f.raw(f'<text x="{X}" y="{36.5 + 32 * j}" text-anchor="middle" style="fill:var(--air);font-size:12.5px">{rest}</text>')

# Left cosets of the stabiliser above the points of the orbit.
with Fig("orbitmap", 158) as f:
    for i, (up, down) in enumerate((("_G_ₓ", "_x_"), ("_aG_ₓ", "_a_·_x_"), ("_bG_ₓ", "_b_·_x_"))):
        X = 52 + 76 * i
        f.box(X - 24, 24, 48, 66, r=20)
        for j in range(4):
            f.dot(X - 9 + 18 * (j % 2), 44 + 26 * (j // 2), KIND[i])
        f.arrow(X, 90, X, 126, 0, cut=(4, 9)); f.dot(X, 128, KIND[i], 5.4)
        f.text(X, 16, up); f.text(X, 151, down)

# The sums h + k modulo 12, h even and k a multiple of 3: every sum twice, the pairs with sum 5 marked.
with Fig("sums", 172) as f:
    hs, ks = range(0, 12, 2), range(0, 12, 3)
    all_sums = [(h + k) % 12 for h in hs for k in ks]
    assert all(all_sums.count(x) == 2 for x in range(12))
    f.text(26, 24, "+")
    for i, h in enumerate(hs):
        f.text(62 + 33 * i, 24, str(h))
    f.path("M42 32H244M42 12V160", "h")
    for j, k in enumerate(ks):
        f.text(26, 56 + 32 * j, str(k))
        for i, h in enumerate(hs):
            x, y, v = 62 + 33 * i, 51.5 + 32 * j, (h + k) % 12
            if v == 5:
                f.dot(x, y, "a", 12)
            f.raw(f'<text x="{x}" y="{y + 4.5}" text-anchor="middle"' + (' style="fill:var(--air)"' if v == 5 else "") + f">{v}</text>")

# The subgroup H across the left cosets of K. It reaches three of the five.
with Fig("crossing", 160) as f:
    for i in range(5):
        x = 26 + 44 * i
        f.box(x, 10, 38, 118, r=14)
    f.raw('<rect class="l" x="18" y="52" width="140" height="36" rx="16"/>')
    for i in range(3):
        for j in range(2):
            f.dot(37 + 44 * i + 16 * j, 70, KIND[i])
    f.text(8, 75, "_H_", "middle"); f.text(45, 148, "_K_"); f.text(89, 148, "_hK_"); f.text(133, 148, "_h_′_K_")

# HK in S3 for two subgroups with two elements: four products, two elements left out.
with Fig("closing", 156) as f:
    K2 = [e, t]
    HK = [mul(a, b) for a in H for b in K2]
    assert len(set(HK)) == 4 and q in HK and r not in HK and mul(q, q) == r
    f.box(14, 10, 152, 116, r=26); f.text(90, 146, "_HK_")
    for n, g in enumerate((e, s, t, q)):
        x, y = 54 + 72 * (n % 2), 38 + 50 * (n // 2)
        f.dot(x, y, "a" if g != q else "b"); f.text(x, y + 20, NAME[g], size=12)
    for n, g in enumerate((u, r)):
        x, y = 212, 38 + 50 * n
        f.dot(x, y, "c"); f.text(x, y + 20, NAME[g], size=12)
    f.arrow(126, 88, 212, 88, -14); f.text(189, 75, "inverse", size=11.5)

# Five points of a line, named from two origins; the arrow between two points is 2 in both.
with Fig("origin", 142) as f:
    for row, zero in ((0, 1), (1, 2)):
        y = 34 + 68 * row
        f.path(f"M12 {y}H244", "h")
        for i in range(5):
            x = 32 + 48 * i
            f.dot(x, y, "a" if i == zero else "b"); f.text(x, y + 21, str(i - zero).replace("-", "−"))
        f.arrow(32 + 48 * 2, y, 32 + 48 * 4, y, -18); f.text(32 + 48 * 3, y - 14, "+2", size=12)

# From x to z by way of y.
with Fig("triangle", 138) as f:
    x, y, z = (36, 104), (128, 28), (220, 104)
    f.arrow(*x, *y, -10); f.arrow(*y, *z, -10); f.arrow(*x, *z, 12)
    for p, k in ((x, "a"), (y, "b"), (z, "c")):
        f.dot(*p, k)
    f.text(20, 108, "_x_"); f.text(128, 17, "_y_"); f.text(236, 108, "_z_")
    f.text(66, 52, "δ(_y_, _x_)", "end", 12.5); f.text(190, 52, "δ(_z_, _y_)", "start", 12.5); f.text(128, 130, "δ(_z_, _x_)", size=12.5)

# 7 + 5 is not one of the digits 0 to 9: it is 2 and a carried 10.
with Fig("carry", 128) as f:
    f.box(10, 69, 166, 30, r=15)
    for i in range(14):
        x = 20 + 16.4 * i
        f.dot(x, 84, "a" if i in (7, 2) else "b" if i == 12 else "c", 4.6 if i in (2, 7, 12) else 3)
        if i in (0, 2, 7, 12):
            f.text(x, 119, str(i))
    f.arrow(20 + 16.4 * 7, 84, 20 + 16.4 * 12, 84, -40); f.text(20 + 16.4 * 9.5, 59, "+5", size=12)
    f.arrow(20 + 16.4 * 12, 84, 20 + 16.4 * 2, 84, 110); f.text(20 + 16.4 * 7, 21, "−10", size=12)

# Three lines through the origin.
with Fig("threelines", 176) as f:
    X, Y = 128, 92
    for a, name in ((8, "_H_"), (68, "_K_"), (128, "_L_")):
        c, d = math.cos(math.radians(a)), -math.sin(math.radians(a))
        f.line(X - 74 * c, Y - 74 * d, X + 74 * c, Y + 74 * d); f.text(X + 88 * c, Y + 84 * d + 4.5, name)
    f.dot(X, Y, "a", 5.4)

# x = hk in L with h in L: so k is in L too.
with Fig("sift", 142) as f:
    f.box(96, 12, 146, 104, r=30); f.text(169, 134, "_L_")
    f.box(110, 26, 118, 32, "a", 14)
    f.raw('<text x="169" y="47" text-anchor="middle" style="fill:var(--air)"><tspan class="i">h</tspan> in <tspan class="i">H</tspan></text>')
    f.text(169, 78, "_x_ = _hk_"); f.text(169, 104, "_k_ = _h_⁻¹_x_")
    f.text(42, 47, "_H_ ≤ _L_"); f.arrow(66, 43, 110, 43, 0, cut=(4, 4))
print(len(list(HERE.glob("*.svg"))), "figures")

# A film: a picture and a sound at each moment. Its two tracks are read off above and below.
with Fig("film", 178) as f:
    f.box(24, 66, 196, 60, "wash", 10)
    moments = [46, 84, 122, 160, 198]
    pictures, sounds = [0, 1, 2, 1, 0], [6, 13, 9, 15, 4]
    for x, pic, snd in zip(moments, pictures, sounds):
        for y in (14, 74):
            f.box(x - 15, y, 30, 24, "l", r=3)
            f.dot(x - 8 + 8 * pic, y + 12, KIND[pic], 3.6)
        for y in (112, 148):
            f.line(x, y - snd / 2, x, y + snd / 2)
    f.arrow(122, 66, 122, 40, 0, cut=(2, 2))
    f.arrow(122, 126, 122, 140, 0, cut=(2, 1), head=3.4)
    f.text(236, 30, "_a_"); f.text(236, 100, "_u_"); f.text(236, 152, "_b_")
    f.text(134, 57, "_p_", "start", 12); f.text(134, 137, "_q_", "start", 12)
    f.text(122, 174, "time _S_")

# A clock that shows 3, and the hours from 0 to 47 that it cannot tell apart.
with Fig("clockface", 150) as f:
    cx, cy, R = 62, 66, 46
    f.raw(f'<circle class="wash" cx="{cx}" cy="{cy}" r="{R}"/>')
    for k in range(12):
        a = math.radians(30 * k)
        f.dot(cx + (R - 7) * math.sin(a), cy - (R - 7) * math.cos(a), "a" if k == 3 else "h", 4.2 if k == 3 else 2)
    f.arrow(cx, cy, cx + R - 13, cy, 0, cut=(0, 0))
    for row in range(4):
        for k in range(12):
            f.dot(136 + 9.4 * k, 24 + 28 * row, "a" if k == 3 else "h", 4.2 if k == 3 else 1.8)
        f.text(136 + 9.4 * 3, 15 + 28 * row, str(12 * row + 3), size=11)
    f.text(62, 138, "what it shows"); f.text(188, 138, "what it may mean")

# Seven weeks. The first row is one choice of a day from each column, the ringed days are another.
with Fig("weekdays", 176) as f:
    for k in range(7):
        f.box(23 + 31 * k, 8, 24, 142, r=12)
    assert sorted(8 * j % 7 for j in range(7)) == list(range(7))
    for d in range(49):
        x, y = 35 + 31 * (d % 7), 22 + 19 * (d // 7)
        if d % 8 == 0:
            f.raw(f'<circle class="l" cx="{x}" cy="{y}" r="8.6"/>')
        f.text(x, y + 4, str(d), size=11 if d > 6 else 12.5)
        if d < 7:
            f.dot(x, y + 7, "a", 1.8)
    f.text(128, 170, "one column for each day of the week")

# The three proofs of the tower law, for 6Z < 2Z < Z: names, then a map, then a number.
with Fig("forget", 190) as f:
    for j, a in enumerate((0, 1)):
        f.box(18 + 42 * j, 10, 36, 82, r=14)
        f.box(118 + 34 * j, 10, 26, 82, r=13)
        for i, h in enumerate((0, 2, 4)):
            f.text(36 + 42 * j, 30 + 24 * i, f"{a}+{h}", size=12.5)
            f.dot(131 + 34 * j, 26 + 24 * i, KIND[j])
        f.line(131 + 34 * j, 96, 131 + 34 * j, 118)
        f.dot(131 + 34 * j, 124, KIND[j])
    f.text(224, 58, "6 = 2 · 3")
    f.arrow(60, 134, 128, 134, -14, cut=(2, 6)); f.arrow(170, 134, 224, 74, -22, cut=(2, 8))
    f.text(57, 112, "a list"); f.text(148, 156, "a map"); f.text(224, 40, "a number")
    f.text(76, 162, "forget"); f.text(76, 177, "the names")
    f.text(216, 128, "forget"); f.text(216, 143, "who goes where", size=11)

# Two products of a set with two and a set with three elements, and the arrow between them; and the sum.
with Fig("turned", 172) as f:
    f.box(14, 22, 100, 66, r=16)
    for i in range(3):
        for j in range(2):
            f.dot(38 + 26 * i, 42 + 26 * j, KIND[i])
    f.arrow(64, 92, 64, 124, 0, cut=(2, 4))
    f.text(76, 112, "_p_", "start", 12)
    for i in range(3):
        f.dot(38 + 26 * i, 132, KIND[i])
    f.box(142, 22, 100, 66, r=16)
    for i in range(3):
        f.dot(166 + 26 * i, 42, KIND[i]); f.dot(166 + 26 * i, 132, KIND[i])
    for i in range(2):
        f.dot(179 + 26 * i, 68, "l")
    f.arrow(192, 128, 192, 94, 0, cut=(2, 4))
    f.text(204, 114, "_i_", "start", 12)
    f.text(64, 14, "3 · 2 points"); f.text(192, 14, "3 + 2 points")
    f.text(64, 158, "the product"); f.text(192, 158, "the sum")


# White made with three sets of lamps. The amounts are solved for, not placed.
def _solve(cols, v):
    """The coordinates of v in a basis of three vectors, by Cramer's rule."""
    from fractions import Fraction
    det = lambda a, b, c: (a[0] * (b[1] * c[2] - b[2] * c[1]) - b[0] * (a[1] * c[2] - a[2] * c[1])
                           + c[0] * (a[1] * b[2] - a[2] * b[1]))
    d = det(*cols)
    return [Fraction(det(*[v if j == i else c for j, c in enumerate(cols)]), d) for i in range(3)]


with Fig("whitelamps", 206) as f:
    lamp = {"red": (1, 0, 0), "green": (0, 1, 0), "blue": (0, 0, 1), "yellow": (1, 1, 0), "cyan": (0, 1, 1)}
    for row, names in enumerate((("red", "green", "blue"), ("yellow", "green", "blue"), ("yellow", "green", "cyan"))):
        y = 42 + 64 * row
        f.path(f"M24 {y}H232", "h")
        for j, (nm, c) in enumerate(zip(names, _solve([lamp[n] for n in names], (1, 1, 1)))):
            x, high = 58 + 70 * j, 26 * float(c)
            if high:
                f.raw(f'<rect class="{"a" if nm == "green" else "wash"}" x="{x - 9}" y="{n1(y - max(high, 0))}" width="18" height="{n1(abs(high))}" rx="2"/>')
            f.text(x + 15, y + (-7 if c >= 0 else 20), str(c).replace("-", "−"), "start")
            f.text(x - (13 if c < 0 else 0), y + 17, nm, "end" if c < 0 else "middle", 12)

# One vector v and one basis vector b1. The coordinate of v at b1 depends on the direction of the other.
with Fig("streets", 196) as f:
    ox, oy, ux, uy = 40, 150, 38, 0
    at = lambda a, b: (ox + a * ux + b * 0, oy - b * 38)          # the plane, b1 = (1, 0)
    v = (3, 2)
    f.path(f"M14 {oy}H246", "l")
    for k, (d, lab) in enumerate((((0, 1), "_b_₂"), ((1, 1), "_b_₂′"))):
        for a in range(0, 6):
            p, q = at(a - .35 * d[0], -.35), at(a + 3.1 * d[0], 3.1)
            if q[0] <= 250 or True:
                t = min(1, (250 - p[0]) / (q[0] - p[0])) if q[0] > 250 else 1
                if p[0] < 246:
                    f.path(f"M{n1(p[0])} {n1(p[1])}L{n1(p[0] + t * (q[0] - p[0]))} {n1(p[1] + t * (q[1] - p[1]))}",
                           "h", ' stroke-dasharray="3 4"' if k else "")
        foot = v[0] - v[1] * d[0]                                  # v = foot * b1 + 2 * b2
        x, y = at(foot, 0)
        f.line(x, y, *at(*v), "x" if k else "l")
        f.dot(x, y, "c" if k else "a", 4)
        f.text(x, y + 20, str(foot))
    f.arrow(*at(0, 0), *at(1, 0), 0, cut=(0, 0)); f.arrow(*at(0, 0), *at(0, 1), 0, cut=(0, 0)); f.arrow(*at(0, 0), *at(1, 1), 0, cut=(0, 0))
    f.dot(*at(*v), "b", 5); f.text(at(*v)[0] + 10, at(*v)[1] - 8, "_v_", "start")
    f.text(at(1, 0)[0] - 21, oy + 20, "_b_₁"); f.text(at(0, 1)[0] - 9, at(0, 1)[1] + 4, "_b_₂", "end")
    f.text(at(1, 1)[0] + 8, at(1, 1)[1] + 2, "_b_₂′", "start")

# Years of birth and ages in 2030 on one line. The ages are computed from the years.
with Fig("birthyears", 150) as f:
    px = lambda y: 44 + (y - 1987) * 7
    for y, name in ((44, "born"), (104, "age in 2030")):
        f.path(f"M14 {y}H242", "l"); f.text(14, y - 28 if y < 60 else y + 40, name, "start", 12)
    for c, k in ((1990, "a"), (1995, "b"), (2000, "a"), (2010, "c")):
        f.path(f"M{n1(px(c))} 44V104", "h")
        f.dot(px(c), 44, k); f.dot(px(c), 104, k)
        f.text(px(c), 32, str(c), size=12); f.text(px(c), 124, str(2030 - c), size=12)

# The average of three corners, found in two steps.
with Fig("stepwise", 172) as f:
    A, B, C = (62, 22), (26, 146), (226, 146)
    M = tuple((b + c) / 2 for b, c in zip(B, C)); S = tuple((a + b + c) / 3 for a, b, c in zip(A, B, C))
    f.path(f"M{A[0]} {A[1]}L{B[0]} {B[1]}L{C[0]} {C[1]}Z", "l")
    f.line(*A, *M, "x")
    for P, Q, R in ((B, A, C), (C, A, B)):
        f.line(*P, *[(q + r) / 2 for q, r in zip(Q, R)], "h")
    for P in (A, B, C):
        f.dot(*P, "a")
    f.dot(*M, "c"); f.dot(*S, "b", 5.4)
    f.text(A[0], A[1] - 9, "_A_"); f.text(B[0] - 4, B[1] + 20, "_B_"); f.text(C[0] + 4, C[1] + 20, "_C_")
    f.text(M[0], M[1] + 20, "_M_"); f.text(S[0] + 12, S[1] - 6, "_S_", "start")

# The signs of the three weights. The lines through the sides cut the plane into seven parts.
with Fig("weightsigns", 216) as f:
    A, B, C = (128, 84), (84, 158), (172, 158)
    at = lambda a, b, c: tuple(a * p + b * q + c * r for p, q, r in zip(A, B, C))
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (A, B, C)) + "Z", "wash")
    for P, Q in ((A, B), (B, C), (C, A)):
        t = .92
        f.line(*[p + t * (p - q) for p, q in zip(P, Q)], *[q + t * (q - p) for p, q in zip(P, Q)])
    third = 1 / 3
    for w in ((third, third, third), (.75, .75, -.5), (.75, -.5, .75), (-.5, .75, .75), (2, -.5, -.5), (-.5, 2, -.5), (-.5, -.5, 2)):
        x, y = at(*w)
        f.text(x, y + 4, "".join("+" if v > 0 else "−" for v in w), size=13)
    for P, n, dx, dy in ((A, "_A_", 14, 4), (B, "_B_", -3, -10), (C, "_C_", 3, -10)):
        f.dot(*P, "a", 4); f.text(P[0] + dx, P[1] + dy, n)

# A linear map of the plane V to a line. The kernel k runs along (1, 2) and T(x, y) = 2x - y, so each line along k
# goes to one point. C is any line through 0 in another direction, and meets each of them once.
with Fig("kernellines", 222) as f:
    ox, oy, u = 122, 100, 17
    at = lambda x, y: (ox + u * x, oy - u * y)
    T = lambda x, y: 2 * x - y
    c = (2.2, .4)                                   # the direction of C
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (at(-7, -4.6), at(7.2, -4.6), at(7.2, 4.6), at(-7, 4.6))) + "Z", "wash")
    for v in range(-2, 3):
        t = v * 3.4                                  # the line where T = t
        f.line(*at((t - 4.6) / 2, -4.6), *at((t + 4.6) / 2, 4.6), "l" if t == 0 else "h")
        s = t / T(*c)
        f.dot(*at(s * c[0], s * c[1]), "a" if t else "c", 4)
        f.dot(ox + .62 * u * t, 200, "a" if t else "c", 4)
    f.line(*at(-6.6, -6.6 * c[1] / c[0]), *at(6.6, 6.6 * c[1] / c[0]), "x")
    f.path("M22 200H234", "l")
    f.arrow(ox - 96, 178, ox - 96, 198, 0, cut=(0, 0)); f.text(ox - 88, 194, "_T_", "start")
    x, y = at(2.3, 4.6); f.text(x, y - 5, "ker _T_")
    f.text(at(6.6, 0)[0] + 2, at(6.6, 6.6 * c[1] / c[0])[1] - 6, "_C_", "end"); f.text(236, 192, "im _T_", "end")

# Baskets of apples (to the right, one is 14 wide) and loaves (upwards, one is 34 high). A loaf is exchanged for 4 apples,
# so baskets with the same x + 4y are worth the same.
with Fig("fairlines", 190) as f:
    ox, oy = 66, 130
    at = lambda x, y: (ox + 14 * x, oy - 34 * y)
    f.path("M8 130H248", "h"); f.path("M66 14V178", "h")
    for w in (0, 4, 8, 12):
        a, b = (-4 if w < 12 else -1), (min(12.5, w + 5))
        f.line(*at(a, (w - a) / 4), *at(b, (w - b) / 4), "x" if w == 8 else "l" if w == 0 else "h")
    for p in ((8, 0), (4, 1), (0, 2)):
        f.dot(*at(*p), "a")
    f.dot(*at(0, 0), "c")
    f.text(at(8, 0)[0] + 6, at(8, 0)[1] - 9, "8 apples", "start", 12)
    f.text(at(4, 1)[0] + 8, at(4, 1)[1] - 6, "4 apples, 1 loaf", "start", 12)
    f.text(at(0, 2)[0] + 8, at(0, 2)[1] - 6, "2 loaves", "start", 12)
    f.text(at(5, -1.25)[0] + 6, at(5, -1.25)[1] + 6, "_W_", "start")

# Two cosets L and M of W, and two choices of a vector from each. Both sums lie on L + M.
with Fig("twopairs", 190) as f:
    O = (36, 168)
    at = lambda a, k: (O[0] + a, O[1] - .28 * a - 34 * k)
    for k, n, c in ((0, "_W_", "l"), (1, "_L_", "h"), (2, "_M_", "h"), (3, "_L_ + _M_", "x")):
        f.line(*at(-24, k), *at(170, k), c); f.text(at(170, k)[0] + 6, at(170, k)[1] + 4, n, "start", 13)
    f.dot(*at(0, 0), "c"); f.text(O[0], O[1] + 18, "0", size=13)
    for a, b, c in ((20, 0, "a"), (84, 56, "b")):
        p, q, r = at(a, 1), at(b, 2), at(a + b, 3)
        f.line(*at(0, 0), *p, "h"); f.line(*at(0, 0), *q, "h"); f.line(*p, *r, "h"); f.line(*q, *r, "h")
        for z in (p, q, r):
            f.dot(*z, c, 4.2)

# x = (1 - k) / ((1 - k)^2 - 4), the first coordinate of the solution of (A - k)v = (1, 0) for A = (1 2; 2 1).
with Fig("knob", 200) as f:
    px, py = lambda k: 128 + 26 * (k - 1), lambda x: 96 - 30 * x
    f.path(f"M8 {py(0)}H248", "l")
    for k in (-1, 3):
        f.path(f"M{px(k)} 10V182", "h"); f.text(px(k), 196, "−1" if k < 0 else "3", size=13)
    val = lambda k: (1 - k) / ((1 - k) ** 2 - 4)
    for a, b in ((-3.5, -1), (-1, 3), (3, 5.5)):
        ks = [a + (b - a) * i / 400 for i in range(401)]
        pts = [(px(k), py(val(k))) for k in ks if abs((1 - k) ** 2 - 4) > 1e-9 and abs(val(k)) < 2.8]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "x")
    f.dot(px(0), py(val(0)), "a", 4); f.text(px(0) - 2, py(val(0)) + 18, "0", size=13)
    f.text(244, 88, "_λ_", "end")

# The five complex numbers with the fifth power 1.
with Fig("fiveroots", 176) as f:
    ox, oy, R = 128, 88, 62
    f.path("M34 88H222", "h"); f.path("M128 6V170", "h")
    f.raw(f'<circle class="l" cx="{ox}" cy="{oy}" r="{R}" fill="none"/>')
    for i in range(5):
        a = 2 * math.pi * i / 5
        f.dot(ox + R * math.cos(a), oy - R * math.sin(a), "b" if i == 0 else "a")
    f.text(ox + R + 10, oy - 8, "1", "start", 13)

# Three copies, each halfway to a corner, put together again and again: after one step and after five, beginning with a
# square and with a disc.
with Fig("threecopies", 216) as f:
    for i, form in enumerate(("square", "disc")):
        for j, n in enumerate((1, 5)):
            dx, dy = 8 + 128 * i, 6 + 108 * j
            T = [(dx + 56, dy), (dx, dy + 97), (dx + 112, dy + 97)]
            at = [(dx + 56, dy + 62)]
            for _ in range(n):
                at = [((x + a) / 2, (y + b) / 2) for x, y in at for a, b in T]
            s = 30 / 2 ** n
            f.path("".join(f"M{n1(x - s)} {n1(y - s)}h{2 * s:.3g}v{2 * s:.3g}h{-2 * s:.3g}z" if form == "square" else
                           f"M{n1(x - s)} {n1(y)}a{s:.3g} {s:.3g} 0 1 0 {2 * s:.3g} 0a{s:.3g} {s:.3g} 0 1 0 {-2 * s:.3g} 0z" for x, y in at), "a")
            for x, y in T:
                f.dot(x, y, "c", 2)

# A meadow with four corners, and the triangles that the origin forms with its sides.
with Fig("meadowwalk", 196) as f:
    at = lambda x, y: (28 + 38 * x, 178 - 32 * y)
    O, Q = at(0, 0), [at(*p) for p in ((1, 1), (5, 2), (4, 5), (2, 4))]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in Q) + "Z", "wash")
    for x, y in Q:
        f.line(*O, x, y, "h")
    for i in range(4):
        f.arrow(*Q[i], *Q[(i + 1) % 4], 0, "x" if i in (1, 2) else "h", (4, 4))
    f.dot(*O, "c"); f.text(O[0] - 12, O[1] + 4, "_O_")
    for (x, y), n, dx, dy in zip(Q, ("(1, 1)", "(5, 2)", "(4, 5)", "(2, 4)"), (8, 6, 8, -8), (18, 16, -4, -8)):
        f.dot(x, y, "a", 4); f.text(x + dx, y + dy, n, "end" if dx < 0 else "start", 12)

# A recording of four numbers, cut into 3 times one pattern, 2 times another, and a rest.
with Fig("tworhythms", 236) as f:
    rows = [((6, 0, -2, -4), "_v_"), ((3, 3, -3, -3), "3_a_"), ((2, -2, 2, -2), "2_b_"), ((1, -1, -1, 1), "rest")]
    y0 = 40
    for k, (row, name) in enumerate(rows):
        f.line(44, y0, 224, y0, "h"); f.text(34, y0 + 4, name, "end")
        for i, x in enumerate(row):
            if x:
                f.path(f"M{66 + 44 * i} {y0}V{y0 - 6 * x}", "x" if k == 3 else "band", "" if k == 3 else ' fill="none" stroke="var(--moss-soft)" stroke-width="7"')
            f.dot(66 + 44 * i, y0 - 6 * x, "a", 3)
        y0 += (56, 48, 40, 0)[k]

# Temperatures of three rooms now and one hour later, cut into the three patterns that keep their shape.
with Fig("threerooms", 262) as f:
    rows = [("", (12, 0, 0), (9, 3, 0)), ("_a_", (4, 4, 4), (4, 4, 4)), ("_b_", (6, 0, -6), (4.5, 0, -4.5)), ("_c_", (2, -4, 2), (.5, -1, .5))]
    assert all(sum(r[k][i] for r in rows[1:]) == rows[0][k][i] for k in (1, 2) for i in range(3))
    f.text(84, 14, "now", size=12.5); f.text(198, 14, "an hour later", size=12.5)
    for (name, *cols), y0 in zip(rows, (72, 118, 172, 226)):
        k = 4
        f.text(20, y0 + 4, name)
        for x0, row in zip((56, 170), cols):
            f.line(x0 - 18, y0, x0 + 74, y0, "h")
            for i, t in enumerate(row):
                if t:
                    f.path(f"M{x0 + 28 * i} {y0}V{n1(y0 - k * t)}", "band", ' fill="none" stroke="var(--moss-soft)" stroke-width="13"')
                f.dot(x0 + 28 * i, y0 - k * t, "a", 3)

# The contour lines of the height 2x + y, and the same map printed twice as wide.
with Fig("widemap", 262) as f:
    for wide, base in ((1, 112), (2, 246)):
        X, u = 26 if wide == 2 else 77, 25.5
        at = lambda x, y: (X + wide * u * x, base - u * y)
        f.path("M" + "L".join(f"{n1(a)} {n1(b)}" for a, b in (at(0, 0), at(4, 0), at(4, 3.6), at(0, 3.6))) + "Z", "wash")
        for c in range(1, 12):
            pts = [(x, c - 2 * x) for x in (0, 4) if 0 <= c - 2 * x <= 3.6] + [((c - y) / 2, y) for y in (0, 3.6) if 0 < (c - y) / 2 < 4]
            f.line(*at(*pts[0]), *at(*pts[1]), "h")
        s, t = ((.3, .8), (1.3, 2.8)), ((2.1, .7), (3.5, 1.4))
        assert (s[1][0] - s[0][0]) * 2 + s[1][1] - s[0][1] == 4 and abs((t[1][0] - t[0][0]) - 2 * (t[1][1] - t[0][1])) < 1e-9
        f.arrow(*at(*s[0]), *at(*s[1]), 0, "l", (0, 0)); f.arrow(*at(*t[0]), *at(*t[1]), 0, "x", (0, 0))

# Doubling among the remainders by 5, where it hits each once, and by 6, where it does not.
with Fig("doubling-five-six", 212) as f:
    assert len({2 * v % 5 for v in range(5)}) == 5 and 2 * 3 % 6 == 0 != 2 * 1 % 6
    doubling(f, ((24, 5), (156, 6)), 16, 36)
