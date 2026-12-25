"""Draw the figures of the readings on algebras of every kind. Positions are computed from the maps themselves.

    python3 tools/reading_figures_algebra.py
"""
import math

import drill_figures as df

DEV = df.HERE.parents[2] / "library/developments"
Fig = df.Fig
MIN = "−"


def folder(name):
    df.HERE = DEV / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def closure(start, keys, inside):
    """All that the keys, maps of two arguments, make of the numbers in start, within the set inside."""
    got = set(start)
    while True:
        new = {k(x, y) for k in keys for x in got for y in got} & set(inside) - got
        if not new:
            return got
        got |= new


# ---------------------------------------------------------------- What does one have to name?
folder("dev.alg.structures.homomorphisms.which-keys")

with Fig("sheet", 96) as f:
    lo, hi = -6, 20
    X = lambda k: 11 + 9 * (k - lo)
    plus = closure({6, 10}, [lambda x, y: x + y], range(0, 60))
    both = closure({6, 10}, [lambda x, y: x + y, lambda x, y: x - y], range(-60, 60))
    assert [k for k in range(2, 60, 2) if k not in plus] == [2, 4, 8, 14] and both == set(range(-60, 60, 2))
    for y, S in ((30, plus), (74, both)):
        for k in range(lo, hi + 1):
            f.dot(X(k), y, "a" if k in S else "c", 3.4 if k in S else 2.4)
    for k in (0, 6, 10, 20):
        f.text(X(k), 54, str(k), size=12)
    f.text(6, 16, "+", "start"); f.text(6, 92, "+ and " + MIN, "start", 13)

with Fig("places", 120) as f:
    for x, name, args, out in ((44, "+", ("6", "10"), "16"), (128, "±", ("6",), MIN + "6"), (212, "1", (), "1")):
        f.box(x - 22, 44, 44, 32, "wash", 9); f.box(x - 22, 44, 44, 32, "l", 9)
        f.text(x, 65, name)
        xs = [x + 24 * (i - (len(args) - 1) / 2) for i in range(len(args))]
        for u, a in zip(xs, args):
            f.text(u, 14, a); f.arrow(u, 18, u, 44, cut=(2, 2))
        f.arrow(x, 76, x, 102, cut=(2, 2)); f.text(x, 116, out)

with Fig("twelve", 158) as f:
    P = {1: (128, 140), 2: (88, 100), 3: (168, 100), 4: (48, 60), 6: (128, 60), 12: (88, 20)}
    for a in P:
        for b in P:
            if a < b and b % a == 0 and not any(c not in (a, b) and c % a == 0 and b % c == 0 for c in P):
                f.line(*P[a], *P[b])
    for a, (x, y) in P.items():
        f.dot(x, y, "a" if a in (4, 6) else "b", 5)
        f.text(x + (14 if a not in (4, 2, 12) else -14), y + 5, str(a))

with Fig("step", 84) as f:
    X = lambda k: 30 + 32 * (k + 1)
    step = lambda k: k + 2 if k % 2 == 0 else k
    for k in range(-1, 6):
        f.dot(X(k), 50, "b" if k % 2 else "a"); f.text(X(k), 74, str(k).replace("-", MIN), size=13)
    for k in (0, 2):
        assert step(k) == k + 2
        f.arrow(X(k), 50, X(k + 2), 50, bend=-50)
    f.arrow(X(4), 50, 252, 26, bend=-10)
    for k in (-1, 1, 3, 5):
        assert step(k) == k
        x = X(k); f.path(f"M{x - 4} 46C{x - 13} 32 {x + 13} 32 {x + 4} 46"); f.path(f"M{x + 10:.1f} 42.5L{x + 4} 46.5L{x + 4:.1f} 39.4")

with Fig("square", 134) as f:
    a, b, c, d = (64, 26), (192, 26), (64, 104), (192, 104)
    f.text(a[0], a[1] + 5, "_a_, _a_′"); f.text(b[0], b[1] + 5, "_f_(_a_), _f_(_a_′)")
    f.text(c[0], c[1] + 5, "_a_ + _a_′"); f.text(d[0], d[1] + 5, "one element")
    f.arrow(92, 26, 146, 26, cut=(0, 0)); f.arrow(100, 104, 148, 104, cut=(0, 0))
    f.arrow(64, 40, 64, 88, cut=(0, 0)); f.arrow(192, 40, 192, 88, cut=(0, 0))
    f.text(120, 18, "send", size=12); f.text(122, 122, "send", size=12)
    f.text(57, 68, "press", "end", 12); f.text(199, 68, "press", "start", 12)

with Fig("rule", 96) as f:
    u, x0 = 56, 20
    at = lambda v, off=0: x0 + u * (math.log2(v) + off)
    assert abs(at(4, 1) - at(8)) < 1e-9
    f.path(f"M8 62H248"); f.path(f"M{df.n1(at(1, 1))} 58H248", "h")
    for v in (1, 2, 3, 4, 6, 8, 12, 16):
        if at(v) <= 246:
            f.line(at(v), 62, at(v), 70); f.text(at(v), 86, str(v), size=13)
    for v in (1, 2, 3, 4, 6):
        if at(v, 1) <= 246:
            f.line(at(v, 1), 58, at(v, 1), 50); f.text(at(v, 1), 45, str(v), size=13)
    f.arrow(at(1), 24, at(2), 24, cut=(0, 0)); f.arrow(at(2), 24, at(8), 24, cut=(0, 0))
    f.text((at(1) + at(2)) / 2, 16, "2", size=13); f.text((at(2) + at(8)) / 2, 16, "4", size=13)

with Fig("two", 158) as f:
    N = (1, 2, 3, 6)
    P = {1: (56, 122), 2: (26, 76), 3: (86, 76), 6: (56, 30)}
    Q = {k: (204, 131 - 36 * i) for i, k in enumerate(N)}
    div = {(a, b) for a in N for b in N if b % a == 0}; le = {(a, b) for a in N for b in N if a <= b}
    assert div < le and le - div == {(2, 3)}
    for a, b in ((1, 2), (1, 3), (2, 6), (3, 6)):
        f.line(*P[a], *P[b])
    for a, b in ((1, 2), (2, 3), (3, 6)):
        f.line(*Q[a], *Q[b])
    for k in N:
        f.dot(*P[k]); f.dot(*Q[k])
        f.text(P[k][0] + (-13 if k == 2 else 13), P[k][1] + 5, str(k)); f.text(Q[k][0] + 14, Q[k][1] + 5, str(k))
    f.arrow(114, 76, 180, 76, cut=(0, 0))
    f.text(56, 152, "divides", size=13); f.text(204, 152, "is at most", size=13)

with Fig("lamp", 112) as f:
    for x, name in ((66, "∧"), (190, "≤")):
        f.box(x - 24, 42, 48, 32, "wash", 9); f.box(x - 24, 42, 48, 32, "l", 9); f.text(x, 63, name)
        for u, a in ((x - 13, "2"), (x + 13, "3")):
            f.text(u, 14, a); f.arrow(u, 18, u, 42, cut=(2, 2))
    f.arrow(66, 74, 66, 96, cut=(2, 2)); f.text(66, 110, "2")
    f.dot(190, 88, "b", 7); f.text(204, 93, "yes", "start", 13)

# ---------------------------------------------------------------- Which equivalence relations let the classes calculate?
folder("dev.alg.structures.quotient.what-one-may-forget")
RING = lambda k, n, r, cx, cy: (cx + r * math.sin(2 * math.pi * k / n), cy - r * math.cos(2 * math.pi * k / n))

with Fig("names", 132) as f:
    for y, a, b in ((28, "_a_", "_a_′"), (84, "_b_", "_b_′")):
        f.box(16, y - 20, 92, 40, "wash", 18)
        f.text(40, y + 5, a); f.text(84, y + 5, b)
    f.box(168, 36, 76, 40, "wash", 18); f.dot(188, 56, "a"); f.dot(222, 56, "b")
    f.path("M40 38L40 58M84 38L84 58", "h")
    f.arrow(108, 50, 168, 54, cut=(4, 4)); f.arrow(108, 66, 168, 60, cut=(4, 4))
    f.text(138, 40, "+"); f.text(206, 98, "_a_ + _b_", size=13); f.text(206, 116, "_a_′ + _b_′", size=13)

with Fig("clock", 176) as f:
    P = [RING(k, 12, 64, 128, 88) for k in range(12)]
    f.raw('<circle class="h" fill="none" cx="128" cy="88" r="64"/>')
    for r in range(4):
        heap = [k for k in range(12) if k % 4 == r]
        assert len(heap) == 3
        f.path("M" + "L".join(f"{df.n1(P[k][0])} {df.n1(P[k][1])}" for k in heap) + "Z", "x" if r == 0 else "l" if r == 1 else "h")
    for k, (x, y) in enumerate(P):
        f.dot(x, y, "abcb"[k % 4] if k % 4 != 3 else "a", 5 if k % 4 != 3 else 3)
        u, v = RING(k, 12, 80, 128, 88); f.text(u, v + 5, str(k), size=13)

with Fig("steps", 128) as f:
    X, Y = (84, 134, 184), (36, 70, 104)
    f.box(62, 16, 144, 108, "wash", 14)
    for i, y in enumerate(Y):
        for j, x in enumerate(X):
            f.dot(x, y, "a" if (i, j) in ((0, 0), (2, 2)) else "b", 4.4)
    f.arrow(X[0], Y[0], X[0], Y[2]); f.arrow(X[0], Y[2], X[2], Y[2], bend=-14)
    for y, a in zip(Y, ("_a_", "", "_a_′")): f.text(46, y + 5, a)
    for x, a in zip(X, ("_b_", "", "_b_′")): f.text(x, 12, a)

with Fig("chain", 124) as f:
    for x0, parts in ((70, ((0,), (1,), (2,))), (186, ((0,), (1, 2)))):
        Y = [100, 62, 24]
        f.line(x0, Y[0], x0, Y[2])
        for p in parts:
            f.box(x0 - 15, Y[max(p)] - 15, 30, Y[min(p)] - Y[max(p)] + 30, "l" if len(p) > 1 else "h", 15)
        for k in range(3):
            f.dot(x0, Y[k]); f.text(x0 - 26, Y[k] + 5, str(k))

# ---------------------------------------------------------------- Why need the isomorphism theorems be proved only once?
folder("dev.alg.structures.first.once-for-all")
GRADE = lambda p: 0 if p < 10 else 1 if p < 15 else 2

with Fig("two", 150) as f:
    vals = sorted({3 * a % 12 for a in range(12)})
    for i, v in enumerate(vals):
        x = 20 + 29 * i
        heap = [a for a in range(12) if 3 * a % 12 == v]
        assert len(heap) == 3
        for j, a in enumerate(heap):
            f.text(x, 98 - 21 * j, str(a), size=13)
        f.line(x - 10, 108, x + 10, 108, "h"); f.dot(x, 122, "a", 4.4); f.text(x, 143, str(v), size=13)
    for i, name in enumerate(("failed", "passed", "good")):
        x = 154 + 40 * i
        heap = [p for p in range(21) if GRADE(p) == i]
        assert len(heap) == (10, 5, 6)[i]
        for j, p in enumerate(heap):
            f.dot(x, 100 - 9.6 * j, "b", 3)
        f.line(x - 10, 108, x + 10, 108, "h"); f.dot(x, 122, "a", 4.4); f.text(x, 143, name, size=12)

with Fig("triangle", 112) as f:
    f.text(56, 28, "_A_"); f.text(200, 28, "_B_"); f.text(56, 102, "_A_/α")
    f.arrow(68, 23, 188, 23, cut=(0, 0)); f.arrow(56, 36, 56, 84, cut=(0, 0)); f.arrow(78, 92, 192, 36, cut=(0, 0))
    f.text(128, 16, "_f_"); f.text(45, 64, "π"); f.text(150, 80, "_f_"); f.line(147, 66, 155, 66)

with Fig("wind", 118) as f:
    cx, cy, r = 196, 60, 40
    f.raw(f'<circle class="l" fill="none" cx="{cx}" cy="{cy}" r="{r}"/>')
    f.line(12, 60, 128, 60)
    for t, k in ((0, "a"), (.25, "b"), (.5, "b"), (.75, "b"), (.87, "b"), (.93, "b")):
        f.dot(12 + 116 * t, 60, k, 4 if t < .8 else 3)
        f.dot(cx + r * math.cos(2 * math.pi * t), cy - r * math.sin(2 * math.pi * t), k, 4 if t < .8 else 3)
    f.dot(128, 60, "c", 4); f.text(12, 82, "0", size=13); f.text(128, 82, "1", size=13)
    f.text(cx + r - 12, 65, "0", size=13)

with Fig("touch", 112) as f:
    for i in range(3):
        y = 22 + 34 * i
        f.box(44, y - 14, 168, 28, "wash", 14)
        for j, a in enumerate(a for a in range(12) if a % 3 == i):
            x = 68 + 40 * j
            f.dot(x - 8, y, "c" if a % 2 else "a", 4.6); f.text(x + 7, y + 5, str(a), size=13)

with Fig("twice", 128) as f:
    xs = lambda p: 14 + 11.4 * p
    g = {0: 14 + 11.4 * 4.5, 1: 14 + 11.4 * 12, 2: 14 + 11.4 * 17.5}
    h = {0: g[0], 1: (g[1] + g[2]) / 2}
    for p in range(21):
        f.line(xs(p), 18, g[GRADE(p)], 66, "h"); f.dot(xs(p), 14, "b", 3.2)
    for i, x in g.items():
        assert (i > 0) == all(p >= 10 for p in range(21) if GRADE(p) == i)
        f.line(x, 66, h[int(i > 0)], 112); f.dot(x, 66, "a", 4.6)
    for x in h.values():
        f.dot(x, 112, "a", 4.6)
    f.text(xs(0), 34, "0", size=12); f.text(xs(20) + 4, 36, "20", size=12)
    f.text(h[0] - 12, 117, "no", "end", 13); f.text(h[1] + 12, 117, "yes", "start", 13)

# ---------------------------------------------------------------- When do two quotients of a thing make up the whole?
folder("dev.alg.structures.two-factors.three-corners")


def table(f, x0, y0, w, h, m, n, rows=None, mark=()):
    """The hours 0 to 11 in the places given by the remainders by m (rows) and by n (columns)."""
    rows = list(rows if rows is not None else range(m))
    for i, r in enumerate(rows):
        for j in range(n):
            here = [a for a in range(12) if a % m == r and a % n == j]
            x, y = x0 + w * j, y0 + h * i
            if here:
                f.box(x + 1, y + 1, w - 2, h - 2, "wash", 5)
            f.box(x + 1, y + 1, w - 2, h - 2, "h", 5)
            f.text(x + w / 2, y + h / 2 + 5, ", ".join(map(str, here)), size=13)
            for a in here:
                if a in mark:
                    f.box(x + 2, y + 2, w - 4, h - 4, "l", 4)
                    f.box(x + 3.5, y + 3.5, w - 7, h - 7, "l", 3)
        f.text(x0 - 9, y0 + h * i + h / 2 + 5, str(r), size=12)
    for j in range(n):
        f.text(x0 + w * j + w / 2, y0 - 5, str(j), size=12)


with Fig("tables", 176) as f:
    table(f, 24, 24, 30, 24, 4, 3)
    table(f, 152, 24, 46, 24, 6, 2)

with Fig("corner", 128) as f:
    table(f, 76, 24, 36, 25, 4, 3, mark=(9, 4))

with Fig("chain", 112) as f:
    P = {0: (92, 30), 1: (164, 30), 2: (164, 86)}
    f.box(76, 14, 104, 32, "wash", 14); f.box(76, 70, 104, 32, "wash", 14)
    f.line(*P[0], *P[1]); f.line(*P[1], *P[2])
    for a, (x, y) in P.items():
        f.dot(x, y, "a"); f.text(x + (-28 if a == 0 else 28), y + 5, str(a), size=13)
    f.dot(92, 86, "c")

with Fig("fourth", 130) as f:
    A, B, C, E = (70, 34), (178, 34), (178, 100), (70, 100)
    f.arrow(*A, *B, cut=(8, 8)); f.arrow(*B, *C, cut=(8, 8))
    f.arrow(*A, *E, cut=(8, 8), k="x"); f.arrow(*E, *C, cut=(8, 8), k="x")
    for (x, y), t, dx, dy in ((A, "_a_", 0, -12), (B, "_b_", 0, -12), (C, "_c_", 0, 22), (E, "_ab_⁻¹_c_", 0, 22)):
        f.dot(x, y, "a" if t != "_ab_⁻¹_c_" else "b"); f.text(x + dx, y + dy, t)

with Fig("blocks", 176) as f:
    table(f, 80, 24, 54, 24, 6, 2, rows=(0, 2, 4, 1, 3, 5))

# ---------------------------------------------------------------- Which algebras cannot be taken apart any further?
folder("dev.alg.structures.distributive.eight-cases")

with Fig("eight", 142) as f:
    X = lambda i: 62 + 25 * i
    for i in range(8):
        a, b, c = i >> 2 & 1, i >> 1 & 1, i & 1
        left = max(min(a, b), min(b, c), min(c, a)); right = min(max(a, b), max(b, c), max(c, a))
        assert left == right == (a + b + c >= 2)
        for y, v in ((22, a), (44, b), (66, c), (102, left), (126, right)):
            f.dot(X(i), y, "a" if v else "c", 5.4)
    f.line(12, 84, 248, 84, "h")
    for y, t in ((22, "_a_"), (44, "_b_"), (66, "_c_"), (102, "left"), (126, "right")):
        f.text(8, y + 5, t, "start", 14 if len(t) < 4 else 13)

with Fig("square", 116) as f:
    pos = lambda x: (92 + 72 * (x >= 1), 92 - 66 * (x == 2))
    f.box(92, 26, 72, 66, "h", 1)
    f.line(*pos(0), *pos(1)); f.line(*pos(1), *pos(2))
    for x in range(3):
        u, v = pos(x); f.dot(u, v, "a"); f.text(u + (-14 if x == 0 else 14), v + 5, str(x), size=13)
    f.dot(92, 26, "c")

with Fig("four", 150) as f:
    f.dot(56, 128); f.dot(56, 76); f.dot(56, 24); f.line(56, 128, 56, 76); f.line(56, 76, 56, 24)
    f.text(68, 133, "equality", "start", 12); f.text(68, 81, "modulo 2", "start", 12); f.text(68, 29, "all", "start", 12)
    P = {6: (186, 128), 3: (158, 76), 2: (214, 76), 1: (186, 24)}
    for a in P:
        for b in P:
            if a > b and a % b == 0 and not (a == 6 and b == 1):
                f.line(*P[a], *P[b])
    for a, (x, y) in P.items():
        f.dot(x, y)
    f.text(198, 133, "equality", "start", 12); f.text(198, 29, "all", "start", 12)
    f.text(158, 100, "modulo 3", "middle", 12); f.text(224, 100, "modulo 2", "middle", 12)

with Fig("cut", 118) as f:
    for k, x in enumerate((64, 192)):
        F, X = (x - 16, 58, 34), (x + 16, 58, 34)
        half = f"M{x} 28.0A34 34 0 0 1 {x} 88.0A34 34 0 0 1 {x} 28.0Z"
        assert abs(math.hypot(16, 30) - 34) < 1e-9
        if k == 0:
            f.raw(f'<path class="wash" d="{half}"/>')
        else:
            f.raw(f'<path class="wash" d="M{x} 28A34 34 0 1 0 {x} 88A34 34 0 1 0 {x} 28Z"/>')
        for cx, cy, r in (F, X):
            f.raw(f'<circle class="l" fill="none" cx="{cx}" cy="{cy}" r="{r}"/>')
        f.text(x - 44, 24, "_F_"); f.text(x + 44, 24, "_X_")
        f.text(x, 114, "_X_ ∩ _F_" if k == 0 else "_X_ ∪ _F_", size=14)


def stairs(f, word, arity, base, x0=40, dx=34, dy=17):
    """The open places after each symbol of a word, as a flight of stairs above the ground at height base."""
    n, x = 1, x0
    f.line(x0 - 8, base, x0 + dx * (len(word) + 1) + 4, base, "h")
    d = f"M{x} {base - dy * n}H{x + dx}"
    for s in word:
        x += dx
        f.text(x, base + 18, s)
        n += arity.get(s, 0) - 1
        d += f"V{base - dy * n}H{x + dx * (.55 if s is word[-1] and n == 0 else 1):g}"
        f.text(x + 13, base - dy * n - 5, str(n), size=12)
    assert n == 0
    f.path(d)
    f.text(x0 + 13, base - dy - 5, "1", size=12)


# ---------------------------------------------------------------- What does a formula need besides its symbols?
folder("dev.alg.laws.unique-reading.open-places")

with Fig("stairs", 192) as f:
    stairs(f, ["·", "+", "2", "3", "4"], {"·": 2, "+": 2}, 72, dx=33)
    stairs(f, ["+", "2 ", "·", "3", "4"], {"·": 2, "+": 2}, 166, dx=33)

with Fig("trees", 138) as f:
    ops = {"·": lambda a, b: a * b, "+": lambda a, b: a + b}

    def tree(t, x, y, spread):
        """Draw a term, each inner symbol with its value beside it, and give the value back."""
        if isinstance(t, int):
            f.text(x, y + 5, str(t))
            return t
        s, a, b = t
        f.line(x - 5, y + 8, x - spread + 5, y + 36, "h"); f.line(x + 5, y + 8, x + spread - 5, y + 36, "h")
        v = ops[s](tree(a, x - spread, y + 46, spread * .72), tree(b, x + spread, y + 46, spread * .72))
        f.text(x, y + 5, s); f.text(x + 11, y + 1, str(v), "start", 12)
        return v

    assert tree(("·", ("+", 2, 3), 4), 72, 22, 34) == 20
    assert tree(("+", 2, ("·", 3, 4)), 176, 22, 34) == 14

# ---------------------------------------------------------------- Which statements pass to parts, images and products?
folder("dev.alg.laws.preserved.none-and-some")

with Fig("fold", 118) as f:
    X = lambda n: 40 + 38 * n
    for n in range(5):
        f.dot(X(n), 32); f.text(X(n), 18, str(n))
        f.arrow(X(n), 32, X(0) if n == 0 else 135, 90, cut=(8, 9))
    f.text(X(5) + 2, 37, "…")
    f.dot(X(0), 90, "b"); f.dot(135, 90, "b")
    f.text(X(0), 113, "none"); f.text(135, 113, "some")

# ---------------------------------------------------------------- What is the freest algebra with given laws?
folder("dev.alg.laws.free-unique.nothing-equal-without-reason")

with Fig("folds", 262) as f:
    words = [w for k in (1, 2, 3) for w in __import__("itertools").product("ab", repeat=k)]
    assert len(words) == 14
    W = {w: (30 + 198 * (int("".join("01"[c == "b"] for c in w), 2) + .5) / 2 ** len(w), 26 + 26 * (len(w) - 1)) for w in words}
    for w, (x, y) in W.items():
        f.text(x, y, "_" + "".join(w) + "_", size=13)
    grid = sorted({(w.count("a"), w.count("b")) for w in words})
    assert len(grid) == 9
    P = lambda i, j: (94 + 24 * i, 190 - 24 * j)
    f.arrow(128, 84, 128, 112, cut=(2, 2))
    for i, j in grid:
        f.dot(*P(i, j), "a", 4)
    f.dot(*P(0, 0), "c", 3)
    f.text(P(3, 0)[0] + 12, 195, "_a_³", "start", 13); f.text(P(0, 3)[0] - 10, P(0, 3)[1] + 5, "_b_³", "end", 13)
    f.text(P(1, 2)[0] + 10, P(1, 2)[1] + 1, "_ab_²", "start", 13)
    f.arrow(128, 200, 128, 224, cut=(2, 2))
    letters = sorted({frozenset(w) for w in words}, key=lambda s: (len(s), sorted(s)))
    assert len(letters) == 3
    for x, s in zip((88, 168, 128), letters):
        f.dot(x, 238, "b"); f.text(x, 257, "_" + "".join(sorted(s)) + "_", size=13)

# ---------------------------------------------------------------- Can one see how many generators a free algebra has?
folder("dev.alg.laws.rank.one-equals-two")

with Fig("walk", 186) as f:
    number = lambda x, y: (x + y) * (x + y + 1) // 2 + y
    P = lambda x, y: (60 + 42 * x, 158 - 42 * y)
    order = sorted(((x, y) for x in range(4) for y in range(4) if x + y < 4), key=lambda p: number(*p))
    assert [number(*p) for p in order] == list(range(10)) and number(1, 1) == 4
    for p, q in zip(order, order[1:]):
        f.arrow(*P(*p), *P(*q), cut=(7, 7), k="h" if sum(p) != sum(q) else "l")
    for p in order:
        x, y = P(*p); f.dot(x, y, "b" if p == (1, 1) else "a", 4); f.text(x + 8, y - 6, str(number(*p)), "start", 12)
    for i in range(4):
        f.text(60 + 42 * i, 181, str(i), size=12); f.text(40, 162 - 42 * i, str(i), size=12)

with Fig("unpack", 136) as f:
    f.text(100, 22, "_z_"); f.text(58, 74, "_l_(_z_)"); f.text(142, 74, "_r_(_z_)")
    f.text(98, 126, "_l_(_r_(_z_))"); f.text(190, 126, "_r_(_r_(_z_))")
    for a, b, c, d in ((95, 28, 66, 60), (105, 28, 134, 60), (136, 80, 106, 112), (148, 80, 180, 112)):
        f.arrow(a, b, c, d, cut=(1, 1))

# ---------------------------------------------------------------- How does one show that an equation does not follow?
folder("dev.alg.laws.derivation.rock-scissors-paper")

with Fig("game", 136) as f:
    beats = {"r": "s", "s": "p", "p": "r"}
    P = {"r": (128, 28), "s": (186, 112), "p": (70, 112)}
    win = lambda x, y: x if x == y or beats[x] == y else y
    assert win(win("r", "s"), "p") == "p" and win("r", win("s", "p")) == "r"
    for x, y in beats.items():
        f.arrow(*P[x], *P[y], cut=(10, 10))
    for x, (u, v) in P.items():
        f.dot(u, v)
    f.text(142, 26, "rock", "start"); f.text(198, 117, "scissors", "start", 13); f.text(58, 117, "paper", "end", 13)

with Fig("steps", 118) as f:
    def draw(t, x, y, s, marks):
        """A tree whose marked branch, given by its address, is drawn red."""
        def go(t, x, y, s, at, red):
            red = red or at == marks
            k = "x" if red else "l"
            if isinstance(t, str):
                f.text(x, y + 5, f"_{t}_", size=14)
                return
            f.line(x - 4, y + 7, x - s + 3, y + 19, k); f.line(x + 4, y + 7, x + s - 3, y + 19, k)
            f.text(x, y + 5, t[0], size=14)
            go(t[1], x - s, y + 28, s * .8, at + "0", red); go(t[2], x + s, y + 28, s * .8, at + "1", red)
        go(t, x, y, s, "", False)
        if marks is not None:
            u, v = x, y
            for c in marks:
                u += s if c == "1" else -s; v += 28; s *= .8
            f.raw(f'<circle class="x" fill="none" cx="{u:g}" cy="{v:g}" r="10"/>')
    J = ("∨", "x", "x")
    draw(J, 36, 20, 17, "1")
    draw(("∨", "x", ("∧", "x", J)), 116, 20, 18, "")
    draw("x", 226, 20, 0, None)
    f.text(76, 25, "≈"); f.text(182, 25, "≈")

# ---------------------------------------------------------------- Which operations can be composed from given ones?
folder("dev.alg.laws.boolean-operations.box-of-gates")

SLOT = {(0, 0, 0): (128, 140), (1, 0, 0): (76, 100), (0, 1, 0): (128, 100), (0, 0, 1): (180, 100),
        (1, 1, 0): (76, 60), (1, 0, 1): (128, 60), (0, 1, 1): (180, 60), (1, 1, 1): (128, 20)}


def corners(f, on):
    for p, a in SLOT.items():
        for q, b in SLOT.items():
            if sum(q) == sum(p) + 1 and all(i <= j for i, j in zip(p, q)):
                f.line(*a, *b, "h")
    for p, (x, y) in SLOT.items():
        f.dot(x, y, "a" if on(p) else "c", 6)
        left = x < 128
        f.text(x - 12 if left else x + 12, y + 5, "".join(map(str, p)), "end" if left else "start", 12)


with Fig("one", 162) as f:
    corners(f, lambda p: min(p[0], 1 - p[1], p[2]))

with Fig("cube", 162) as f:
    major = lambda p: max(min(p[0], p[1]), min(p[1], p[2]), min(p[2], p[0]))
    assert all(major(p) == (sum(p) >= 2) for p in SLOT)
    corners(f, major)

# ---------------------------------------------------------------- When does every set have a best bound?
folder("dev.grp.order.complete-lattice.wall-of-lamps")

with Fig("flash", 112) as f:
    X = lambda t: 34 + 8 * t
    for y, n, k in ((20, 4, "b"), (46, 6, "b"), (80, 12, "a")):
        f.line(X(0), y, X(25.5), y, "h")
        for t in range(26):
            if t % n == 0:
                assert n != 12 or (t % 4 == 0 and t % 6 == 0)
                f.dot(X(t), y, k)
        f.text(16, y + 5, str(n))
    for t in (0, 12, 24):
        f.text(X(t), 104, str(t), size=12)

with Fig("twelve", 150) as f:
    P = {1: (128, 132), 2: (92, 94), 3: (164, 94), 4: (92, 56), 6: (164, 56), 12: (128, 18)}
    for a, u in P.items():
        for b, v in P.items():
            if a < b and b % a == 0 and not any(a < c < b and c % a == 0 and b % c == 0 for c in P):
                f.line(*u, *v)
    for a, (x, y) in P.items():
        f.dot(x, y); f.text(x + (13 if x > 100 else -13), y + 5, str(a), "start" if x > 100 else "end")

with Fig("above", 172) as f:
    top, low, m = [(84, 34), (128, 26), (172, 34)], [(92, 142), (128, 148), (164, 142)], (128, 88)
    f.box(60, 10, 136, 92); f.box(66, 126, 124, 36)
    for x, y in top:
        f.line(*m, x, y, "h"); f.dot(x, y)
    for x, y in low:
        f.line(*m, x, y, "h"); f.dot(x, y)
    f.dot(*m, "b", 5.6)
    f.text(206, 35, "_U_", "start"); f.text(200, 149, "_S_", "start"); f.text(142, 93, "⋀ _U_", "start")

# ---------------------------------------------------------------- When is there a smallest closed set around every set?
folder("dev.grp.order.closure-operator.rubber-band")

with Fig("discs", 180) as f:
    c, a = (104, 90), 34
    r = a * math.sqrt(2)
    d, R = (140, 90), 0
    R = max(math.hypot(d[0] - c[0] - s * a, t * a) for s in (1, -1) for t in (1, -1)) + 1
    assert math.hypot(d[0] - c[0] + r, 0) > R  # the leftmost point of the first disc lies outside the second
    f.raw(f'<circle class="wash" cx="{c[0]}" cy="{c[1]}" r="{r:.1f}"/>')
    f.raw(f'<circle class="l" fill="none" cx="{c[0]}" cy="{c[1]}" r="{r:.1f}"/>')
    f.raw(f'<circle class="x" fill="none" cx="{d[0]}" cy="{d[1]}" r="{R:.1f}"/>')
    f.box(c[0] - a, c[1] - a, 2 * a, 2 * a, "h", 0)
    for s in (1, -1):
        for t in (1, -1):
            f.dot(c[0] + s * a, c[1] + t * a)

with Fig("joins", 110) as f:
    for k, x in enumerate((14, 105, 196)):
        T = [(x, 86), (x + 46, 78), (x + 20, 32)]
        if k == 2:
            f.raw('<path class="wash" d="M' + "L".join(f"{u} {v}" for u, v in T) + 'Z"/>')
            for i in range(3):
                f.line(*T[i], *T[(i + 1) % 3])
        if k == 1:
            f.line(*T[0], *T[1])
        for u, v in T:
            f.dot(u, v)
        f.text(T[0][0], T[0][1] + 20, "_p_"); f.text(T[1][0], T[1][1] + 20, "_q_"); f.text(T[2][0], T[2][1] - 12, "_r_")

# ---------------------------------------------------------------- Which closures come from operations?
folder("dev.grp.order.algebraic-closure-operator.who-is-responsible")

with Fig("nobody", 62) as f:
    X = lambda t: 20 + 214 * t
    f.line(X(0) - 8, 28, X(1) + 8, 28, "h")
    for n in range(1, 40):
        f.dot(X(1 / n), 28, "a", 4.2 if n < 6 else 3)
    f.dot(X(0), 28, "c", 5)
    for n, s in ((1, "1"), (2, "½"), (3, "⅓"), (4, "¼")):
        f.text(X(1 / n), 52, s, size=13)
    f.text(X(0), 52, "0", size=13)

with Fig("chain", 208) as f:
    P = lambda k: (128 + 84 * math.sin(math.pi * k / 6), 104 - 84 * math.cos(math.pi * k / 6))
    for k in range(12):
        f.line(*P(k), *P((k + 4) % 12), "l")
        if k < 6:
            f.line(*P(k), *P(k + 6), "x")
    for k in range(12):
        x, y = P(k)
        f.dot(x, y, "a" if k % 2 == 0 else "b")
        f.text(128 + (x - 128) * 1.2, 104 + (y - 104) * 1.17 + 5, str(k), size=13)

with Fig("cells", 150) as f:
    s, x0, y0 = 28, 72, 14
    cell = lambda i, j: (x0 + s * i, y0 + s * (3 - j))   # first entry to the right, second upwards
    given = [(0, 1), (1, 3)]
    for i in range(4):
        f.raw(f'<rect class="wash" x="{cell(i, i)[0]}" y="{cell(i, i)[1]}" width="{s}" height="{s}"/>')
    for k in range(5):
        f.line(x0 + s * k, y0, x0 + s * k, y0 + 4 * s, "h"); f.line(x0, y0 + s * k, x0 + 4 * s, y0 + s * k, "h")
    mid = lambda p: (cell(*p)[0] + s / 2, cell(*p)[1] + s / 2)
    for i, j in given:
        f.dot(*mid((i, j))); f.dot(*mid((j, i)), "c")
    f.dot(*mid((0, 3)), "b")
    for i, t in enumerate("abcd"):
        f.text(x0 + s * i + s / 2, y0 + 4 * s + 17, f"_{t}_"); f.text(x0 - 12, y0 + s * (3 - i) + s / 2 + 5, f"_{t}_")

# ---------------------------------------------------------------- What happens if one asks for everything that fits, and then asks back?
folder("dev.alg.closure.from-relation.who-speaks-what")

SPEAKS = {"A": "EFG", "B": "EFI", "C": "EG", "D": "FIS", "E": "EFGS"}


def speakers(f, order, full=None):
    """The table of the five people, one row for each, with a frame around the first rows and columns of `full`."""
    X, Y = (lambda j: 88 + 32 * j), (lambda i: 40 + 26 * i)
    if full:
        rows, cols = full
        assert all(c in SPEAKS[p] for p in order[:rows] for c in "EFGIS"[:cols])
        assert not all("EFGIS"[cols] in SPEAKS[p] for p in order[:rows])
        assert not any(all(c in SPEAKS[p] for c in "EFGIS"[:cols]) for p in order[rows:])
        f.raw(f'<rect class="wash" x="{X(0) - 14}" y="{Y(0) - 13}" width="{32 * cols - 4}" height="{26 * rows}" rx="9"/>')
    for j, c in enumerate("EFGIS"):
        f.text(X(j), 18, c, size=13)
    for i, p in enumerate(order):
        f.text(66, Y(i) + 5, {"A": "Ada", "B": "Ben", "C": "Cem", "D": "Dora", "E": "Eva"}[p], "end", 13)
        for j, c in enumerate("EFGIS"):
            f.dot(X(j), Y(i), "a" if c in SPEAKS[p] else "c", 5 if c in SPEAKS[p] else 2.4)


with Fig("table", 160) as f:
    speakers(f, "ABCDE")

with Fig("rectangle", 160) as f:
    speakers(f, "ABECD", (3, 2))

with Fig("cut", 74) as f:
    X = lambda q: 20 + 216 * (q - 1)
    f.line(8, 30, 248, 30, "h")
    for n in range(1, 9):
        for m in range(n, 2 * n + 1):
            if math.gcd(m, n) == 1:
                f.dot(X(m / n), 30, "a" if m * m < 2 * n * n else "b", 4)
    x = X(math.sqrt(2))
    f.line(x, 14, x, 46, "x")
    f.text(X(1), 62, "1"); f.text(X(2), 62, "2"); f.text(x, 64, "√2", size=13)

# ---------------------------------------------------------------- When can a map be undone as well as possible?
folder("dev.alg.closure.adjoint-exists.how-many-coffees")

with Fig("stairs", 150) as f:
    X, Y = (lambda y: 34 + 17 * y), (lambda x: 122 - 24 * x)
    best = lambda y: max(x for x in range(20) if 3 * x <= y)
    f.line(X(0), Y(0), X(12.6), Y(0), "h"); f.line(X(0), Y(0), X(0), Y(4.4), "h")
    for y in range(13):
        f.dot(X(y), Y(best(y)), "b" if y % 3 == 0 else "a", 4.4)
        if y % 3 == 0:
            assert best(y) == y // 3
            f.text(X(y), 143, str(y), size=12); f.text(18, Y(y // 3) + 4, str(y // 3), size=12)

with Fig("middle", 160) as f:
    h = {1: 0, 2: 0, 3: 1, 4: 2, 5: 2}
    dark = {1, 2, 4}
    P, Q = (lambda i: (70, 24 + 28 * (i - 1))), (lambda j: (186, 32 + 32 * j))
    for i, j in h.items():
        f.arrow(*P(i), *Q(j), cut=(8, 12))
    for i in h:
        f.dot(*P(i), "a" if i in dark else "c")
    ring = [j for j in range(4) if all(i in dark for i in h if h[i] == j)]
    assert ring == [0, 3]
    for j in range(4):
        f.dot(*Q(j), "b")
        if j in ring:
            x, y = Q(j); f.raw(f'<circle class="x" fill="none" cx="{x}" cy="{y}" r="10"/>')

# ---------------------------------------------------------------- Which laws and which algebras answer each other?
folder("dev.alg.closure.models-laws.two-lists")

with Fig("sides", 150) as f:
    f.text(62, 18, "laws", size=13); f.text(194, 18, "groups", size=13)
    for i, (a, b) in enumerate(((30, 104), (62, 66), (100, 30))):
        y = 34 + 40 * i
        f.box(62 - a / 2, y, a, 26, "wash", 9); f.box(62 - a / 2, y, a, 26, "l", 9)
        f.box(194 - b / 2, y, b, 26, "wash", 9); f.box(194 - b / 2, y, b, 26, "l", 9)
        f.line(62 + a / 2 + 4, y + 13, 194 - b / 2 - 4, y + 13, "h")

# ---------------------------------------------------------------- Is there always a reason why an operation cannot be built?
folder("dev.alg.closure.pol-inv.a-reason-for-every-no")

with Fig("rows", 126) as f:
    rows = [(0, 1, 1, 0), (1, 1, 0, 0)]
    X = lambda j: 92 + 34 * j
    for i, r in enumerate(rows + [tuple(map(min, *rows))]):
        y = 26 + 32 * i + (14 if i == 2 else 0)
        for j, v in enumerate(r):
            f.text(X(j), y, str(v))
    f.line(74, 72, 212, 72)
    f.text(50, 63, "∧")
    for j in range(4):
        f.box(X(j) - 12, 8, 24, 56, "h", 8)


# ---------------------------------------------------------------- What does it mean that an arrow kills exactly what arrives?
folder("dev.mod.sequences.ends.twice-on-four-hours")

with Fig("four", 128) as f:
    X, Y = (lambda i: 40 + 88 * i), (lambda h: 20 + 28 * h)
    hit = {2 * h % 4 for h in range(4)}
    assert hit == {h for h in range(4) if 2 * h % 4 == 0} == {0, 2}
    for i in range(3):
        for h in range(4):
            if i < 2:
                f.arrow(X(i), Y(h), X(i + 1), Y(2 * h % 4), cut=(9, 9))
        for h in range(4):
            f.dot(X(i), Y(h), "a" if i == 0 else "b" if h in hit else "c")
            f.text(X(i) - 14 if i == 0 else X(i) + 14, Y(h) + 5, str(h), size=13) if i != 1 else f.text(X(i), Y(h) - 8, str(h), size=12)

with Fig("ovals", 150) as f:
    # Four modules, drawn as columns: height, height of the part that arrives.
    K, A, I, B = 34, 92, 58, 104
    cols = [(24, K, 0), (88, A, K), (152, B, I), (216, B - I, B - I)]
    assert A - K == I
    base = 122
    for x, h, s in cols:
        if s:
            f.raw(f'<rect class="wash" x="{x - 17}" y="{base - s}" width="34" height="{s}" rx="7"/>')
        f.box(x - 17, base - h, 34, h, "l", 7)
    for (x, h, s), (u, k, t) in zip(cols, cols[1:]):
        f.line(x + 18, base - s, u - 18, base, "h"); f.line(x + 18, base - h, u - 18, base - t, "h")
    for (x, _, _), t in zip(cols, ("kernel", "_A_", "_B_", "cokernel")):
        f.text(x, 142, t, size=13)

# ---------------------------------------------------------------- How much do the two ends of a short sequence tell about the middle?
folder("dev.mod.sequences.short.lock-and-counter")

with Fig("cover", 132) as f:
    def device(x, rows):
        for i, (p, q) in enumerate(rows):
            y = 26 + 34 * i + (10 if i == 2 else 0)
            f.box(x - 25, y - 17, 24, 25, "h", 4); f.box(x + 1, y - 17, 24, 25, "h", 4)
            f.text(x - 13, y + 1, str(p)); f.text(x + 13, y + 1, str(q))
        f.text(x - 38, 61, "+"); f.line(x - 30, 79, x + 30, 79)
    lock = (0, (7 + 5) % 10)
    count = divmod((7 + 5) % 100, 10)
    assert lock == (0, 2) and count == (1, 2)
    device(68, [(0, 7), (0, 5), lock]); device(196, [(0, 7), (0, 5), count])

with Fig("carry", 124) as f:
    P = lambda h: (84 + 88 * (h % 2), 88 - 52 * (h // 2))
    for h in range(4):
        f.arrow(*P(h), *P((h + 1) % 4), k="x" if h % 2 else "l")
    for h in range(4):
        x, y = P(h); f.dot(x, y); f.text(x + (14 if h % 2 else -14), y + 5, str(h))
    f.text(84, 118, "even", size=13); f.text(172, 118, "odd", size=13)

with Fig("cut", 106) as f:
    top = [(28, "ℤ/4"), (96, "ℤ/12"), (166, "ℤ/12"), (234, "ℤ/4")]
    for (x, s), (u, t) in zip(top, top[1:]):
        f.arrow(x, 26, u, 26, cut=(22, 22))
    for x, s in top:
        f.text(x, 31, s, size=14)
    f.arrow(100, 34, 128, 84, cut=(4, 12)); f.arrow(134, 84, 162, 34, cut=(12, 4))
    f.text(131, 94, "_Z_")
    f.path("M131 8V70", "x")

# ---------------------------------------------------------------- When does the middle fall apart into the two ends?
folder("dev.mod.sequences.sections.two-small-clocks")

with Fig("table", 136) as f:
    X, Y = (lambda i: 92 + 40 * i), (lambda j: 50 + 32 * j)
    place = {(h % 4, h % 3): h for h in range(12)}
    assert len(place) == 12 and place[3, 2] == 11
    for i in range(4):
        f.text(X(i), 18, str(i), size=13)
    for j in range(3):
        f.text(56, Y(j) + 5, str(j), size=13)
    for i in range(5):
        f.line(X(i) - 20, Y(0) - 16, X(i) - 20, Y(2) + 16, "h")
    for j in range(4):
        f.line(X(0) - 20, Y(j) - 16, X(3) + 20, Y(j) - 16, "h")
    for (i, j), h in place.items():
        f.text(X(i), Y(j) + 5, str(h))

with Fig("lines", 176) as f:
    O, s = (128, 90), 26
    for k in range(-3, 4):
        f.line(O[0] + s * k, 12, O[0] + s * k, 168, "h")
    t = (.3, .9)
    for m in t:
        f.line(O[0] - 3.2 * s, O[1] + 3.2 * s * m, O[0] + 3.2 * s, O[1] - 3.2 * s * m)
    for k in (-3, -2, -1, 1, 2, 3):
        x = O[0] + s * k
        f.line(x, O[1] - s * k * t[0], x, O[1] - s * k * t[1], "x")
    for k in range(-3, 4):
        for m in t:
            f.dot(O[0] + s * k, O[1] - s * k * m, "a" if m == t[0] else "b", 3.6)

# ---------------------------------------------------------------- How does one follow an element through a diagram?
folder("dev.mod.sequences.short-five.not-yet-right")

with Fig("plane", 112) as f:
    s = 15
    beta = lambda x, y: (3 * x + 5 * y, 2 * y)
    P, Q = (lambda x, y: (22 + s * x, 84 - s * y)), (lambda x, y: (106 + s * x, 84 - s * y))
    sq = [(0, 0), (1, 0), (1, 1), (0, 1)]
    for R, pts in ((P, sq), (Q, [beta(*p) for p in sq])):
        f.raw('<path class="wash" d="M' + "L".join(f"{u} {v}" for u, v in (R(*p) for p in pts)) + 'Z"/>')
    for y in range(3):
        f.line(8, P(0, y)[1], 66, P(0, y)[1], "l" if y == 0 else "h")
        f.line(94, Q(0, y)[1], 250, Q(0, y)[1], "l" if y == 0 else "h")
    for p in sq:
        k = "a" if p[1] == 0 else "b"
        f.dot(*P(*p), k); f.dot(*Q(*beta(*p)), k)
    f.arrow(66, 100, 100, 100, cut=(2, 2)); f.text(83, 94, "_β_", size=13)


def ladder(f, steps):
    """The diagram with its two rows; the steps are drawn red and numbered. A step is a pair of places."""
    P = {n: (44 + 84 * i, 34 + 74 * j) for j, r in enumerate((("A", "B", "C"), ("A′", "B′", "C′"))) for i, n in enumerate(r)}
    taken = {frozenset(s) for s in steps}
    arrows = [("A", "B"), ("B", "C"), ("A′", "B′"), ("B′", "C′"), ("A", "A′"), ("B", "B′"), ("C", "C′")]
    for p, q in arrows:
        if frozenset((p, q)) not in taken:
            f.arrow(*P[p], *P[q], cut=(15, 15), k="h")
    for i, (p, q) in enumerate(steps):
        assert (p, q) in arrows or (q, p) in arrows
        f.arrow(*P[p], *P[q], cut=(15, 15), k="x")
        x, y = (P[p][0] + P[q][0]) / 2, (P[p][1] + P[q][1]) / 2
        f.text(x if P[p][1] == P[q][1] else x + 11, y - 7 if P[p][1] == P[q][1] else y + 5, str(i + 1), size=13)
    for n, (x, y) in P.items():
        f.text(x, y + 5, f"_{n[0]}_" + n[1:])


with Fig("first", 130) as f:
    ladder(f, [("B", "C"), ("B", "A"), ("A", "A′")])

with Fig("second", 130) as f:
    ladder(f, [("B′", "C′"), ("C", "C′")[::-1], ("C", "B"), ("B′", "A′"), ("A′", "A")])

# ---------------------------------------------------------------- What is left over if a sequence is not exact?
folder("dev.mod.sequences.graph.nine-junctions")


def window(f):
    """The nine junctions with their twelve wires; gives back the places."""
    P = {(i, j): (72 + 56 * i, 20 + 56 * j) for i in range(3) for j in range(3)}
    wires = [(p, q) for p in P for q in P if q in ((p[0] + 1, p[1]), (p[0], p[1] + 1))]
    assert len(P) == 9 and len(wires) == 12
    for p, q in wires:
        f.line(*P[p], *P[q])
    for x, y in P.values():
        f.dot(x, y)
    return P


with Fig("grid", 152) as f:
    window(f)

with Fig("round", 152) as f:
    P = window(f)
    for i in range(2):
        for j in range(2):
            x, y, r = P[i, j][0] + 28, P[i, j][1] + 28, 13
            f.raw(f'<path class="x" fill="none" d="M{x + r} {y}A{r} {r} 0 1 0 {x} {y + r}"/>')
            f.path(f"M{x - 6} {y + r - 5}L{x} {y + r}L{x - 6} {y + r + 5}", "x")

with Fig("triangle", 134) as f:
    P = {1: (76, 108), 2: (128, 24), 3: (180, 108)}
    for a, b in ((1, 2), (2, 3), (1, 3)):
        f.arrow(*P[a], *P[b], cut=(8, 8))
    for k, (x, y) in P.items():
        f.dot(x, y)
        f.text(x + {1: -14, 2: 14, 3: 14}[k], y + 5, str(k))
    f.text(90, 62, "_a_"); f.text(166, 62, "_b_"); f.text(128, 128, "_c_")
