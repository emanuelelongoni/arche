"""Draw the figures of the readings on modules over principal ideal domains and on elements that never finish factoring.
Positions are computed from the numbers they show.

    python3 tools/reading_figures_pid.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def ring(f, x, y, r, k="h"):
    f.path(f"M{x - r} {y}a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-2 * r} 0", k)


def primes(n):
    out, p = [], 2
    while n > 1:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    return out


# ---------------------------------------------------------------- how far elimination gets
folder("dev.mod.grid.diagonal.six-ten-fifteen")
with Fig("needed", 208) as f:
    corner = {6: (52, 168), 10: (128, 40), 15: (204, 168)}
    for u, v in ((6, 10), (6, 15), (10, 15)):
        (a, b), (c, d) = corner[u], corner[v]
        shared = math.gcd(u, v)
        assert shared in (2, 3, 5)
        f.line(a, b, c, d, "h")
        mx, my = (a + c) / 2, (b + d) / 2
        out = {2: (-16, 0), 3: (0, 24), 5: (16, 0)}[shared]
        f.text(mx + out[0], my + out[1], str(shared), size=16)
    for n, (x, y) in corner.items():
        f.box(x - 21, y - 18, 42, 36, "wash", 14)
        f.text(x, y + 6, str(n))
    assert math.gcd(6, 10, 15) == 1
    f.text(128, 132, "1")
with Fig("factors", 196) as f:
    a = 60
    for i, b in enumerate((None, 24, 18, 4)):
        if b:
            a = math.gcd(a, b)
        x = 30 + 64 * i
        for j, p in enumerate(primes(a)):
            y = 142 - 31 * j
            f.dot(x, y, "b" if p == 2 else "a" if p == 3 else "c", 5)
            f.text(x + 15, y + 6, str(p), size=15)
        f.text(x, 182, str(a))
        if i < 3:
            f.arrow(x, 177, x + 64, 177, 0, "h", cut=(15, 15))
    assert a == 2

# ---------------------------------------------------------------- when whole numbers solve a system
folder("dev.mod.grid.solve.a-hidden-half")
with Fig("did", 178) as f:
    xs = (38, 88, 138, 218)
    rows = ((1, 2, 3, 1), (3, 2, 1, 1))
    for r, y in zip(rows, (36, 78)):
        for x, v in zip(xs, r):
            f.text(x, y, str(v))
    f.line(178, 14, 178, 166, "h")
    f.line(18, 98, 242, 98, "h")
    total = [sum(c) for c in zip(*rows)]
    assert total == [4, 4, 4, 2]
    for x in xs[:3]:
        f.text(x, 142, "1")
    f.text(xs[3], 142, "½", size=20)
with Fig("lines", 256) as f:
    p = lambda a, b: (128 + 24 * a, 128 - 24 * b)
    for s in (-8, -4, 0, 4, 8):
        lo, hi = max(-5, s - 5), min(5, s + 5)
        f.line(*p(lo, s - lo), *p(hi, s - hi), "h")
    for a in range(-5, 6):
        for b in range(-5, 6):
            f.dot(*p(a, b), "a" if (a + b) % 4 == 0 else "h", 4.6 if (a + b) % 4 == 0 else 1.8)
    ring(f, *p(1, 1), 8, "l")

# ---------------------------------------------------------------- bases
folder("dev.mod.grid.bases.four-and-six")
with Fig("rows", 214) as f:
    p = lambda a, b: (72 + 21 * a, 168 - 21 * b)
    f.line(*p(-3, 0), *p(8.4, 0), "h")
    for b in range(0, 7, 2):
        for a in range(-2, 9):
            f.dot(*p(a, b), "c", 3.2)
    f.arrow(*p(0, 0), *p(1, 0), 0, cut=(5, 0))
    f.arrow(*p(0, 0), *p(3, 2), 0, cut=(5, 6))
    f.dot(*p(1, 0), "b", 5)
    f.dot(*p(3, 2), "a", 5)
    f.dot(*p(0, 0), "a", 5)
    f.text(p(1, 0)[0] + 2, 192, "(1, 0)", size=15)
    f.text(p(3, 2)[0] + 36, p(3, 2)[1] + 19, "(3, 2)", size=15)
with Fig("two", 206) as f:
    for y, u, v, w in ((22, "4", "6", "2"), (124, "_x_", "_y_", "?")):
        f.box(18, y, 90, 56, "wash", 18)
        f.dot(44, y + 18, "a", 5)
        f.dot(82, y + 18, "a", 5)
        f.text(44, y + 45, u)
        f.text(82, y + 45, v)
        f.arrow(108, y + 28, 172, y + 28, 0, "l" if w == "2" else "h", cut=(6, 6))
        if w == "2":
            f.dot(204, y + 18, "b", 5)
        else:
            ring(f, 204, y + 18, 5)
        f.text(204, y + 45, w)
with Fig("shrink", 170) as f:
    X = lambda v: 22 + 106 * v
    f.line(8, 52, 250, 52, "h")
    for k in range(13):
        whole = k % 6 == 0
        f.dot(X(k / 6), 52, "a" if whole else "c", 5 if whole else 3.4)
    for k, s in ((3, "½"), (6, "1"), (12, "2")):
        f.text(X(k / 6), 32, s, size=19 if k < 6 else None)
    f.line(8, 128, 250, 128, "h")
    for k in range(13):
        f.dot(22 + 212 / 12 * k, 128, "a", 4)
    for k in (0, 3, 12):
        f.text(22 + 212 / 12 * k, 154, str(k))
    f.arrow(128, 60, 128, 118, 0, "h", cut=(4, 4))
    f.text(152, 96, "· 6")

# ---------------------------------------------------------------- boxes
folder("dev.mod.grid.boxes.two-moves")


def moves(p, q):
    """Whole k, l with k(3,1) + l(1,2) = (p, q), if there are any."""
    k, l = 2 * p - q, 3 * q - p
    return k % 5 == 0 and l % 5 == 0


with Fig("usual", 240) as f:
    p = lambda a, b: (72 + 26 * a, 166 - 26 * b)
    for a in range(-2, 7):
        for b in range(-2, 7):
            on = moves(a, b)
            x, y = p(a, b)
            if y > 10:
                f.dot(x, y, "a" if on else "h", 5 if on else 1.8)
    f.arrow(*p(0, 0), *p(3, 1), 0, cut=(6, 7))
    f.arrow(*p(0, 0), *p(1, 2), 0, cut=(6, 7))
    f.text(p(3, 1)[0] + 30, p(3, 1)[1] + 6, "(3, 1)", size=15)
    f.text(p(1, 2)[0] + 30, p(1, 2)[1] - 4, "(1, 2)", size=15)
with Fig("new", 250) as f:
    p = lambda k, l: (46 + 30 * k, 200 - 30 * l)
    f.box(p(0, 0)[0], p(0, 5)[1], 30, 150, "wash", 4)
    for k in range(0, 7):
        for l in range(-1, 6):
            on = moves(k, 2 * k + l)
            assert on == (l % 5 == 0)
            f.dot(*p(k, l), "a" if on else "h", 5 if on else 1.8)
    f.arrow(*p(0, 0), *p(1, 0), 0, cut=(6, 7))
    f.arrow(*p(0, 0), *p(0, 1), 0, cut=(6, 3))
    f.text(p(1, 0)[0], p(1, 0)[1] + 24, "_y_₁")
    f.text(p(0, 1)[0] - 20, p(0, 1)[1] + 6, "_y_₂")
with Fig("split", 236) as f:
    p = lambda a, b: (62 + 26 * a, 178 - 26 * b)
    f.line(*p(-1.6, -1.6), *p(6.2, 6.2), "l")
    f.line(*p(-1.6, -0.6), *p(5.2, 6.2), "h")
    for a in range(-1, 7):
        for b in range(-1, 7):
            x, y = p(a, b)
            on = a % 2 == 0 and b % 3 == 0
            f.dot(x, y, "a" if on else "h", 5 if on else 1.8)
    ring(f, *p(2, 3), 9, "l")
    f.text(p(-1.6, -0.6)[0] - 9, p(-1.6, -0.6)[1] + 5, "1")
    f.text(p(-1.6, -1.6)[0] - 9, p(-1.6, -1.6)[1] + 5, "0")
with Fig("count", 178) as f:
    for j, s in enumerate(("3", "2", "1")):
        f.line(48, 122 - 38 * j, 232, 122 - 38 * j, "h")
        f.text(28, 128 - 38 * j, s)
    for x, n, e in ((92, 2, 1), (150, 12, 2), (208, 24, 3)):
        assert n % 2**e == 0 and n % 2 ** (e + 1)
        f.text(x, 160, str(n))
        for j in range(e):
            f.dot(x, 122 - 38 * j, "a", 6)

# ---------------------------------------------------------------- constants
folder("dev.mod.grid.constants.no-constant-left")
with Fig("boxes", 210) as f:
    f.box(10, 34, 96, 120, "wash", 24)
    for i, s in enumerate(("1", "_D_", "_D_² + 1")):
        f.text(58, 68 + 34 * i, s, size=16)
    f.text(58, 184, "scalars", size=15)
    f.box(150, 22, 96, 60, "wash", 24)
    f.box(150, 106, 96, 60, "wash", 24)
    f.box(158, 60, 34, 14, "wash", 7)
    f.arrow(198, 82, 198, 106, 0, cut=(3, 3))
    f.text(226, 100, "_D_ − _λ_", size=14)
    f.dot(175, 67, "b", 4)
    f.arrow(175, 67, 175, 136, 0, "h", cut=(6, 7))
    f.dot(175, 136, "c", 4)
    f.text(218, 50, "_y_")
    f.text(218, 142, "_f_")
    f.text(188, 142, "0", size=15)
    f.text(198, 190, "functions", size=15)

# ---------------------------------------------------------------- similar matrices
folder("dev.mod.grid.similar.one-basis-or-two")
with Fig("relations", 180) as f:
    for x, top, low, dst in ((74, "_t_ − 1", "−3", "_e_₁"), (184, "−2", "_t_ − 4", "_e_₂")):
        f.box(x - 40, 14, 80, 92, "wash", 16)
        f.text(x, 48, top)
        f.text(x, 86, low)
    f.text(74, 134, "_te_₁ =", size=15)
    f.text(74, 158, "_e_₁ + 3_e_₂", size=15)
    f.text(184, 134, "_te_₂ =", size=15)
    f.text(184, 158, "2_e_₁ + 4_e_₂", size=15)
with Fig("four", 164) as f:
    for x0, sizes in ((30, (2, 2)), (146, (2, 1, 1))):
        for i, n in enumerate(sizes):
            x = x0 + (18 if len(sizes) == 2 else 0) + 38 * i
            for j in range(n):
                f.dot(x, 100 - 52 * j, "a", 5.6)
            if n == 2:
                f.arrow(x, 48, x, 100, 0, cut=(8, 9))
    f.line(128, 24, 128, 116, "h")
    f.text(67, 146, "_N_, _N_")
    f.text(184, 146, "_N_, 0, 0")

# ---------------------------------------------------------------- integer matrices
folder("dev.mod.grid.integers.smallest-parallelogram")


def image(m, v):
    return m[0][0] * v[0] + m[0][1] * v[1], m[1][0] * v[0] + m[1][1] * v[1]


A, B = ((0, -5), (1, 0)), ((-1, -3), (2, 1))
with Fig("areas", 188) as f:
    for m, x0, area in ((A, 34, 1), (B, 182, 2)):
        p = lambda a, b: (x0 + 28 * a, 118 - 28 * b)
        w = image(m, (1, 0))
        assert w[1] == area
        P = [(0, 0), (1, 0), (1 + w[0], w[1]), w]
        f.path("M" + "L".join(f"{p(*q)[0]} {p(*q)[1]}" for q in P) + "Z", "wash")
        for a in range(-1, 3):
            for b in range(-1, 4):
                if m is A and a < 0 or m is B and a > 2:
                    continue
                f.dot(*p(a, b), "h", 1.8)
        f.arrow(*p(0, 0), *p(1, 0), 0, cut=(0, 0))
        f.arrow(*p(0, 0), *p(*w), 0, cut=(0, 0))
        f.text(p(0.5, 0)[0], 118 + 20, "_v_")
        f.text(p(0.5, 0)[0], 178, str(area))
    f.text(p(-1, 2)[0] - 20, p(-1, 2)[1] + 4, "_Bv_")
    f.text(34 - 20, 118 - 28 + 4, "_Av_")
with Fig("basis", 206) as f:
    m, r = 2, -1
    p = lambda a, b: (110 + 38 * a, 152 - 38 * b)
    for b in range(0, 4):
        f.line(*p(-2.6, b), *p(3.6, b), "l" if b == m else "h")
        for a in range(-2, 4):
            f.dot(*p(a, b), "h", 2)
    f.arrow(*p(0, 0), *p(1, 0), 0, cut=(0, 0))
    f.arrow(*p(0, 0), *p(0, 1), 0, cut=(0, 0))
    f.arrow(*p(0, 0), *p(r, m), 0, cut=(0, 0))
    f.text(p(0.6, 0)[0], 152 + 21, "_v_")
    f.text(p(0, 1)[0] + 14, p(0, 0.6)[1], "_w_")
    f.text(p(r, m)[0] - 24, p(r, m)[1] + 22, "_Mv_")
    f.text(p(3.6, 0)[0] + 0, 152 + 21, "0", "end")
    f.text(p(3.6, m)[0] + 0, p(0, m)[1] - 7, "_m_", "end")
with Fig("three", 184) as f:
    q = lambda x, y: 2 * x * x + x * y + 3 * y * y
    q2 = lambda x, y: 3 * x * x - x * y + 2 * y * y
    for form, x0 in ((q, 30), (q2, 164)):
        p = lambda a, b: (x0 + 52 * a, 142 - 52 * b)
        f.line(*p(0, 0), *p(1.35, 0), "h")
        f.line(*p(0, 0), *p(0, 1.35), "h")
        for v in ((1, 0), (0, 1), (1, 1)):
            f.arrow(*p(0, 0), *p(*v), 0, "h" if v == (1, 1) else "l", cut=(0, 5))
            f.dot(*p(*v), "b" if form(*v) == 2 else "a" if form(*v) == 3 else "c", 5)
            dx, dy = {(1, 0): (4, 24), (0, 1): (-16, 6), (1, 1): (16, -4)}[v]
            f.text(p(*v)[0] + dx, p(*v)[1] + dy, str(form(*v)))
    assert (q(1, 0), q(0, 1), q(1, 1), q2(1, 0), q2(0, 1), q2(1, 1)) == (2, 3, 6, 3, 2, 4)

# ---------------------------------------------------------------- never finishing
folder("dev.ring.circle.halves.nothing-is-last")
with Fig("twice", 232) as f:
    cx, cy, R0, d = 128, 112, 58, 15
    # The two turns cross only below, at three quarters of the circle, where no zero lies.
    at = lambda s: (cx + (R0 + d + 9 - d * math.cos(s - math.pi / 4)) * math.cos(2 * s), cy - (R0 + d + 9 - d * math.cos(s - math.pi / 4)) * math.sin(2 * s))
    ring(f, cx, cy, 44)
    pts = [at(2 * math.pi * k / 240) for k in range(240)]
    f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + "Z", "l")
    n = 0
    for t in (0, math.pi / 2, math.pi):
        f.dot(cx + 44 * math.cos(t), cy - 44 * math.sin(t), "b", 5)
        for s in (t / 2, t / 2 + math.pi):
            f.dot(*at(s), "a", 5)
            n += 1
    assert n == 6
    f.text(cx, cy + 6, "_t_")
    f.text(cx + 60, cy + 92, "½_t_")
with Fig("stairs", 184) as f:
    for i, s in enumerate(("_t_", "_t_/2", "_t_/4", "_t_/8")):
        x, y = 10 + 52 * i, 128 - 32 * i
        f.path(f"M{x} 164V{y}H{x + 52}", "l")
        f.text(x + 26, y - 10, s, size=16)
    f.path("M218 164V0", "h")
    f.line(10, 164, 246, 164, "h")
    f.dot(230, 12, "h", 1.8)
    f.dot(238, 7, "h", 1.8)
    f.dot(246, 2, "h", 1.8)
