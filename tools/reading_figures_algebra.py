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
