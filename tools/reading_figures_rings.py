"""Draw the figures of the readings on rings. Positions are computed from the maps themselves.

    python3 tools/reading_figures_rings.py
"""
import drill_figures as df

DEV = df.HERE.parents[2] / "library/developments"
Fig = df.Fig
turn = lambda p: (-p[1], p[0])
add = lambda p, q: (p[0] + q[0], p[1] + q[1])


def folder(name):
    df.HERE = DEV / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def poly(f, pts, k="l"):
    f.path("M" + "L".join(f"{df.n1(x)} {df.n1(y)}" for x, y in pts) + "Z", k)


# ---------------------------------------------------------------- What does it mean that a ring acts?
folder("dev.mod.first.action.what-a-ring-does")

with Fig("spiral", 146) as f:
    u, ox, oy = 11, 60, 36
    at = lambda p: (ox + u * p[0], oy - u * p[1])
    pts = [(1, 0)]
    for _ in range(8):
        pts.append(add(pts[-1], turn(pts[-1])))
    assert pts[-1] == (16, 0) and pts[4] == (-4, 0)
    f.path(f"M8 {oy}H250M{ox} 134V6", "h")
    for a, b in zip(pts, pts[1:]):
        f.arrow(*at(a), *at(b), cut=(3, 4), head=3.4)
    for i, p in enumerate(pts):
        f.dot(*at(p), "a" if i in (0, 8) else "b", 3.6 if i in (0, 8) else 3)
    f.text(at((1, 0))[0] + 6, oy - 7, "(1, 0)", "start", 12)
    f.text(at((16, 0))[0] - 2, oy - 9, "(16, 0)", "end", 12)
    f.text(at((8, -8))[0] + 8, at((8, -8))[1] + 12, "(8, −8)", "start", 12)
    f.text(at((0, -8))[0] - 8, at((0, -8))[1] + 4, "(0, −8)", "end", 12)

with Fig("parallel", 156) as f:
    u, v = (3, 1), (1, 2)
    s, ox, oy = 24, 122, 124
    at = lambda p: (ox + s * p[0], oy - s * p[1])
    P = [(0, 0), u, add(u, v), v]
    Q = [turn(p) for p in P]
    assert Q[2] == add(Q[1], Q[3])
    f.path(f"M12 {oy}H246M{ox} 150V6", "h")
    poly(f, [at(p) for p in P], "wash"); poly(f, [at(p) for p in Q], "wash")
    poly(f, [at(p) for p in P]); poly(f, [at(p) for p in Q])
    for p, k in zip(P[1:], "abb"):
        f.dot(*at(p), "a")
    for p in Q[1:]:
        f.dot(*at(p), "b")
    f.dot(*at((0, 0)), "a", 3.6)
    for p, t, dx, dy, a in ((u, "_u_", 9, 8, "start"), (v, "_v_", -8, -4, "end"), (P[2], "_u_ + _v_", 0, -10, "middle"),
                            (Q[1], "_Tu_", 3, -10, "middle"), (Q[3], "_Tv_", -4, 18, "middle"), (Q[2], "_T_(_u_ + _v_)", 6, -11, "middle")):
        x, y = at(p); f.text(x + dx, y + dy, t, a)

with Fig("columns", 140) as f:
    s, ox, oy = 58, 128, 100
    at = lambda p: (ox + s * p[0], oy - s * p[1])
    f.path(f"M28 {oy}H228M{ox} 128V14", "h")
    for p, k in (((1, 0), "a"), ((0, 1), "b")):
        q = turn(p)
        f.arrow(*at(p), *at(q), bend=-22, cut=(9, 10))
        f.dot(*at(p), k, 5.4)
    f.dot(*at((-1, 0)), "b", 5.4)
    f.text(at((1, 0))[0], oy + 21, "(1, 0)", size=13); f.text(at((-1, 0))[0], oy + 21, "(−1, 0)", size=13)
    f.text(ox + 12, at((0, 1))[1] - 8, "(0, 1)", "start", 13)

# Which way (1, 0) goes under pw and under wp.
with Fig("order", 130) as f:
    p, w = (lambda a: (a[0], 0)), (lambda a: (a[1], a[0]))
    for i, (g, h, names) in enumerate(((w, p, "wp"), (p, w, "pw"))):
        a = (1, 0); b = g(a); c = h(b)
        assert c == ((0, 0) if i == 0 else (0, 1))
        y, xs = 38 + 64 * i, (34, 128, 222)
        for x, q in zip(xs, (a, b, c)):
            f.text(x, y + 5, f"({q[0]}, {q[1]})")
        for x, z, n in zip(xs, xs[1:], names):
            f.arrow(x, y, z, y, cut=(26, 26)); f.text((x + z) / 2, y - 9, f"_{n}_")

# Multiplication by 2 on the residues modulo 5: 1, 2, 4, 3 stand in the order in which it moves them.
with Fig("clock", 150) as f:
    ring, n = [], 1
    for _ in range(4):
        ring.append(n); n = 2 * n % 5
    assert n == 1 and all((ring[i] + ring[(i + 2) % 4]) % 5 == 0 for i in range(4))
    C = [(178, 75), (128, 25), (78, 75), (128, 125)]
    for i in range(4):
        f.arrow(*C[i], *C[(i + 1) % 4], bend=-12, cut=(15, 15))
    for (x, y), n in zip(C, ring):
        f.box(x - 12, y - 12, 24, 24, "wash", 12); f.text(x, y + 5, str(n))
    f.text(128, 80, "0")

# The four subsets of Z^2.
with Fig("four", 246) as f:
    inside = {"L": lambda x, y: y == 0, "D": lambda x, y: x == y, "C": lambda x, y: (x + y) % 2 == 0, "E": lambda x, y: x % 2 == y % 2 == 0}
    for i, (n, t) in enumerate(inside.items()):
        ox, oy = 62 + 132 * (i % 2), 52 + 122 * (i // 2)
        for x in range(-2, 3):
            for y in range(-2, 3):
                f.dot(ox + 20 * x, oy - 20 * y, "a" if t(x, y) else "c", 4.6 if t(x, y) else 2.6)
        f.text(ox, oy + 64, f"_{n}_"); f.path(f"M{ox - 9} {oy}a9 9 0 1 0 18 0a9 9 0 1 0 -18 0", "h")

square = [(0, 0), (1, 0), (1, 1), (0, 1)]
times = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
with Fig("one", 164) as f:
    s, ox, oy = 42, 92, 142
    at = lambda p: (ox + s * p[0], oy - s * p[1])
    big = [times((2, 1), p) for p in square]
    f.path(f"M20 {oy}H240M{ox} 158V6", "h")
    poly(f, [at(p) for p in big], "wash"); poly(f, [at(p) for p in big]); poly(f, [at(p) for p in square])
    f.arrow(*at((1, 0)), *at(big[1]), bend=10, cut=(8, 9))
    f.dot(*at((1, 0)), "a", 5); f.dot(*at(big[1]), "a", 5); f.dot(*at((0, 1)), "b", 5); f.dot(*at(big[3]), "b", 5)
    f.text(at((1, 0))[0], oy + 18, "1"); f.text(at(big[1])[0] + 10, at(big[1])[1] + 5, "2 + _i_", "start")
    f.text(at((0, 1))[0] + 10, at((0, 1))[1] - 6, "_i_", "start"); f.text(at(big[3])[0] - 6, at(big[3])[1] - 9, "−1 + 2_i_", "middle")

with Fig("mirror", 150) as f:
    s, ox, oy = 50, 66, 75
    at = lambda p: (ox + s * p[0], oy - s * p[1])
    flag = [(0, 0), (1, 0), (1, 1), (0, 1)]
    f.path(f"M10 {oy}H246", "h")
    for sign in (1, -1):
        q = [(x, sign * y) for x, y in flag]
        if sign == 1:
            poly(f, [at(p) for p in q], "wash")
        poly(f, [at(p) for p in q])
        t = [(.25, .25 * sign), (.75, .25 * sign), (.75, .75 * sign), (.25, .75 * sign)]
        for a, b in zip(t, t[1:]):
            f.arrow(*at(a), *at(b), cut=(1, 3), head=3)
    f.dot(*at((1, 0)), "a", 5); f.dot(*at((0, 1)), "b", 5); f.dot(*at((0, -1)), "b", 5); f.dot(*at((0, 0)), "a", 3.6)
    f.text(at((1, 0))[0] + 10, oy - 7, "1", "start"); f.text(at((0, 1))[0] - 11, at((0, 1))[1] + 5, "_i_", "end")
    f.text(at((0, -1))[0] - 11, at((0, -1))[1] + 5, "−_i_", "end"); f.text(at((0, 0))[0] - 10, oy + 16, "0", "end")
    f.arrow(180, at((1, 1))[1] + 6, 180, at((1, -1))[1] - 6, cut=(2, 2)); f.text(190, oy + 24, "mirror", "start", 13)


# ---------------------------------------------------------------- What can one element generate?
import math

folder("dev.mod.first.cyclic.one-element")


def on(cx, cy, r, k, n):
    a = 2 * math.pi * k / n
    return cx + r * math.sin(a), cy - r * math.cos(a)


with Fig("clocks", 140) as f:
    for cx, n, step, every in ((60, 12, 8, 1), (194, 60, 40, 5)):
        walk = [k * step % n for k in range(3)]
        assert 3 * step % n == 0
        for k in range(n):
            if k not in walk:
                f.dot(*on(cx, 70, 46, k, n), "b" if k % every == 0 else "c", 2.6 if k % every == 0 else 1)
        for a, b in zip(walk, walk[1:] + walk[:1]):
            f.arrow(*on(cx, 70, 46, a, n), *on(cx, 70, 46, b, n))
        for k in walk:
            f.dot(*on(cx, 70, 46, k, n), "a", 5)
            x, y = on(cx, 70, 58, k, n)
            f.text(x + (3 if x > cx + 5 else -3 if x < cx - 5 else 0), y + 5 + (5 if k else 0), str(k), size=12.5)

with Fig("pair", 128) as f:
    for x0, m, n in ((22, 2, 3), (176, 2, 2)):
        at = lambda k: (x0 + 14 + 42 * (k % n), 32 + 52 * (k % m))
        for c in range(n):
            f.text(x0 + 14 + 42 * c, 14, str(c), size=12)
        for r in range(m):
            f.text(x0 - 8, 37 + 52 * r, str(r), size=12)
            for c in range(n):
                f.dot(x0 + 14 + 42 * c, 32 + 52 * r, "c")
        size = math.lcm(m, n)
        for k in range(size):
            back = at(k)[0] > at(k + 1)[0] and size > 2
            f.arrow(*at(k), *at(k + 1), bend=0 if size > 2 else 9, cut=(8, 8), k="h" if back else "l")
            f.dot(*at(k), "a", 5.2)

with Fig("fold", 216) as f:
    xs = (52, 128, 204)
    for i, x in enumerate(xs):
        f.box(x - 24, 4, 48, 158, "wash", 20)
        for y in (13, 18, 23, 143, 148, 153):
            f.dot(x, y, "a", .9)
        ns = [i - 3, i, i + 3, i + 6]
        assert len({8 * n % 12 for n in ns}) == 1
        for j, n in enumerate(ns):
            f.text(x, 41 + 29 * j, str(n).replace("-", "−"))
        f.arrow(x, 162, x, 194, cut=(4, 4))
        f.text(x, 210, str(8 * i % 12))

with Fig("gauss", 208) as f:
    s, ox, oy = 33, 128, 104
    for x in range(-3, 4):
        for y in range(-2, 3):
            v = (x + 2 * y) % 5
            assert ((-y) + 2 * x - 2 * (x + 2 * y)) % 5 == 0
            if v == 0:
                f.dot(ox + s * x, oy - s * y, "a", 5.5)
            else:
                f.text(ox + s * x, oy - s * y + 5, str(v), size=13)
    c = [(0, 0), (1, 2), (-1, 3), (-2, 1)]
    q = [(0, 0), (1, 2)]
    sq = [(0, 0), (2, -1), (3, 1), (1, 2)]
    assert all((x + 2 * y) % 5 == 0 for x, y in sq)
    poly(f, [(ox + s * x, oy - s * y) for x, y in sq], "h")
    f.text(ox - 10, oy + 16, "0", "end", 12); f.text(ox + s * 2 + 6, oy + s + 17, "2 − _i_", "middle", 12)

with Fig("factor", 178) as f:
    ys = (30, 80, 130)
    for i, y in enumerate(ys):
        f.box(12, y - 19, 84, 38, "wash", 18)
        for j in range(3):
            f.dot(28 + 19 * j, y, "a" if i == 0 else "b", 4.4)
        f.arrow(102, y, 206, y, cut=(6, 10))
        f.dot(206, y, "a" if i == 0 else "b", 5)
    f.box(186, 8, 58, 144, "h", 20)
    f.dot(230, 55, "c"); f.dot(230, 105, "c")
    f.box(6, 4, 96, 152, "h", 24)
    f.text(54, 174, "_M_"); f.text(216, 174, "_P_"); f.text(150, 22, "_f_"); f.text(84, 35, "_K_", "middle", 14)

with Fig("two", 96) as f:
    for x0, zero in ((26, 0), (156, 1)):
        for c in range(2):
            f.box(x0 + 40 * c, 12, 34, 64, "wash" if c != zero else "h", 8)
            for r in range(2):
                f.text(x0 + 40 * c + 17, 36 + 30 * r, "0" if c == zero else "∗")
        f.path(f"M{x0 - 4} 6H{x0 - 11}V82H{x0 - 4}M{x0 + 78} 6H{x0 + 85}V82H{x0 + 78}")

with Fig("bits", 136) as f:
    O, P = (128, 104), {"(1, 0)": (206, 104), "(1, 1)": (206, 28), "(0, 1)": (128, 28)}
    for n, (x, y) in P.items():
        f.line(*O, x, y); f.dot(x, y, "b", 5.2)
        f.text(x, y - 11, n, "middle", 12.5) if y < 100 else f.text(x, y + 18, n, "middle", 12.5)
    f.dot(*O, "a", 5.2); f.text(118, 122, "(0, 0)", "end", 12.5)


# ---------------------------------------------------------------- When does a module have a basis?
folder("dev.mod.free.basis.exactly-one-way")

with Fig("coins", 96) as f:
    for y, coin in ((28, 2), (72, 3)):
        assert 6 % coin == 0
        for k in range(6 // coin):
            f.box(23 + 35 * coin * k, y - 14, 35 * coin - 4, 28, "wash", 8)
            f.text(21 + 35 * coin * (k + .5), y + 5, str(coin))


def mesh(f, ox, oy, s, u, v, half, x0, x1):
    """The lattice points in a box, and the mesh of the combinations of u and v, cut off at the box."""
    det = u[0] * v[1] - u[1] * v[0]
    inside = lambda x, y: abs(x) <= half and abs(y) <= half
    hit = lambda x, y: (x * v[1] - y * v[0]) % det == 0 and (u[0] * y - u[1] * x) % det == 0
    for d, e in ((u, v), (v, u)):
        for k in range(-12, 13):
            ts = [t / 40 for t in range(-400, 401)]
            on_line = [(k * e[0] + t * d[0], k * e[1] + t * d[1]) for t in ts]
            on_line = [p for p in on_line if abs(p[0]) <= half + .4 and abs(p[1]) <= half + .4]
            if len(on_line) > 3:
                a, b = on_line[0], on_line[-1]
                f.line(ox + s * a[0], oy - s * a[1], ox + s * b[0], oy - s * b[1], "h")
    for x in range(-half, half + 1):
        for y in range(-half, half + 1):
            f.dot(ox + s * x, oy - s * y, "a" if hit(x, y) else "c", 3.6 if hit(x, y) else 3)
    for w in (u, v):
        f.arrow(ox, oy, ox + s * w[0], oy - s * w[1], cut=(2, 5), head=4)


with Fig("mesh", 126) as f:
    mesh(f, 62, 62, 25, (1, 1), (0, 1), 2, 0, 0)
    mesh(f, 194, 62, 25, (1, 1), (-1, 1), 2, 0, 0)

with Fig("names", 196) as f:
    s, ox, oy = 34, 128, 96
    value = lambda a, b: 2 * a + 3 * b
    for a in range(-3, 4):
        for b in range(-2, 3):
            if value(a, b) == 0:
                f.dot(ox + s * a, oy - s * b, "a", 5.4)
    for c in (0, 6):
        ends = [(c - 3 * b) / 2 for b in (-2.3, 2.3)]
        pts = [(min(max(a, -3.4), 3.4), (c - 2 * min(max(a, -3.4), 3.4)) / 3) for a in ends]
        f.line(ox + s * pts[0][0], oy - s * pts[0][1], ox + s * pts[1][0], oy - s * pts[1][1], "h")
    for a in range(-3, 4):
        for b in range(-2, 3):
            if value(a, b):
                f.text(ox + s * a, oy - s * b + 5, str(value(a, b)).replace("-", "−"), size=13)

with Fig("anywhere", 126) as f:
    s = 22
    base = [(x, y) for x in range(4) for y in range(4)]
    T = lambda x, y: (1.0 * x + .55 * y, .25 * x + .95 * y)
    for (ox, oy), g in (((14, 100), lambda x, y: (x, y)), ((140, 108), T)):
        at = lambda x, y: (ox + s * g(x, y)[0], oy - s * g(x, y)[1])
        for k in range(4):
            f.line(*at(k, 0), *at(k, 3), "h"); f.line(*at(0, k), *at(3, k), "h")
        for p in base:
            f.dot(*at(*p), "b", 2.8)
        x = at(2, 1); f.dot(*x, "a", 4.6)
        f.arrow(*at(0, 0), *at(1, 0), cut=(0, 3)); f.arrow(*at(0, 0), *at(0, 1), cut=(0, 3))
    f.text(26, 118, "_b_₁"); f.text(5, 92, "_b_₂"); f.text(156, 122, "_w_₁"); f.text(133, 80, "_w_₂")
    f.arrow(92, 62, 132, 62, cut=(4, 4)); f.text(112, 54, "_T_")


# ---------------------------------------------------------------- What can be put in place of X?
folder("dev.ring.free.universal.what-goes-for-x")

with Fig("clock", 190) as f:
    cx, cy, r = 128, 94, 68
    walk = [pow(4, k, 11) for k in range(6)]
    assert walk == [1, 4, 5, 9, 3, 1] and all((a + b - c) % 11 == 0 for a, b, c in zip(walk, walk[1:], walk[2:]))
    at = lambda k, q=r: on(cx, cy, q, k, 11)
    for a, b in zip(walk, walk[1:]):
        f.arrow(*at(a), *at(b), cut=(6, 7))
    for k in range(11):
        f.dot(*at(k), "a" if k in walk else "b", 4.6 if k in walk else 3)
        x, y = at(k, r + 15); f.text(x, y + 5, str(k), size=13)

with Fig("bars", 140) as f:
    al, s = (1 + 5 ** .5) / 2, 34
    L = [al ** k for k in range(5)]
    for k, w in enumerate(L):
        y = 8 + 26 * k
        if k < 2:
            f.box(10, y, s * w - 2, 18, "wash", 5)
        else:
            assert abs(L[k - 1] + L[k - 2] - w) < 1e-9
            f.box(10, y, s * L[k - 1] - 2, 18, "wash", 5)
            f.box(10 + s * L[k - 1], y, s * L[k - 2] - 2, 18, "wash", 5)


def row(f, x, y, vals, n, w=30, more=True):
    """A row of n boxes, with the entries of vals from the left."""
    for i in range(n):
        f.box(x + w * i, y, w - 4, 24, "wash", 5)
        if i < len(vals) and vals[i]:
            f.text(x + w * i + w / 2 - 2, y + 17, vals[i], size=14)
    if more:
        f.text(x + w * n + 6, y + 15, "…")


with Fig("shift", 140) as f:
    for k in range(3):
        row(f, 40, 8 + 48 * k, [""] * k + ["_a_₀", "_a_₁", "_a_₂"], 6)
        if k:
            f.text(20, 8 + 48 * k + 17, "_σ_" + ("²" if k > 1 else ""))
        if k < 2:
            for i in range(3):
                x = 53 + 30 * (i + k); f.arrow(x, 34 + 48 * k, x + 30, 54 + 48 * k, cut=(1, 1), head=3.4)

with Fig("product", 128) as f:
    a, b = (2, 1), (3, 1)
    rows = [[a[0] * x for x in b] + [0], [0] + [a[1] * x for x in b]]
    tot = [x + y for x, y in zip(*rows)]
    assert tot == [6, 5, 1]
    for k, (t, v) in enumerate((("2(3 + _X_)", rows[0]), ("_X_(3 + _X_)", rows[1]), ("", tot))):
        y = 6 + 34 * k + (12 if k == 2 else 0)
        f.text(94, y + 17, t, "end", 14)
        row(f, 108, y, [str(x) if x else "" for x in v], 4)
    f.line(106, 79, 226, 79, "l")

# Where (1, 0) and (0, 1) go under s, then c, and under c, then s.
with Fig("order", 130) as f:
    S, C = (lambda a: (a[1], 0)), (lambda a: (a[0], 0))
    xs = (34, 128, 222)
    for y, maps, names in ((40, (S, C), "sc"), (104, (C, S), "cs")):
        q = (0, 1); pts = [q]
        for m in maps:
            q = m(q); pts.append(q)
        for x, q in zip(xs, pts):
            f.text(x, y + 5, f"({q[0]}, {q[1]})")
        for x, z, n in zip(xs, xs[1:], names):
            f.arrow(x, y, z, y, cut=(24, 25)); f.text((x + z) / 2, y - 10, f"_{n}_")

with Fig("back", 120) as f:
    f.box(14, 22, 76, 76); f.box(166, 22, 76, 76)
    f.text(52, 116, "_R_[_X_]"); f.text(204, 116, "_P_")
    f.dot(58, 60, "a"); f.dot(198, 60, "b")
    f.text(46, 65, "_X_", "end"); f.text(210, 65, "_x_", "start")
    f.arrow(58, 60, 198, 60, bend=-20, cut=(9, 10)); f.arrow(198, 60, 58, 60, bend=-20, cut=(9, 10))


# ---------------------------------------------------------------- Do its values determine a polynomial?
folder("dev.ring.free.values.do-values-decide")

with Fig("digits", 76) as f:
    c = (3, 0, 2, 4)
    assert sum(c) == 9 and sum(v * 10 ** (3 - i) for i, v in enumerate(c)) == 3024
    for i, v in enumerate(c):
        f.box(38 + 48 * i, 6, 40, 32, "wash", 6); f.text(58 + 48 * i, 28, str(v), size=17)
        f.text(58 + 48 * i, 60, ("_X_³", "_X_²", "_X_", "1")[i])


def hours(f, n, dark, r=62, cx=128, cy=84):
    for k in range(n):
        x, y = on(cx, cy, r, k, n)
        f.dot(x, y, "a" if k in dark else "c", 5 if k in dark else 4)
        x, y = on(cx, cy, r + 17, k, n); f.text(x, y + 5, str(k))


with Fig("eight", 170) as f:
    hours(f, 8, [k for k in range(8) if (k * k - 1) % 8 == 0])

with Fig("three", 128) as f:
    v0, v1, v2 = ([p(x) % 3 for x in range(3)] for p in (lambda x: 2 * x * x + 1, lambda x: 2 * x * x + 2 * x, lambda x: x * x + 2 * x + 1))
    assert (v0, v1, v2) == ([1, 0, 0], [0, 1, 0], [1, 1, 0])
    for k, (t, v) in enumerate((("2_X_² + 1", v0), ("2_X_² + 2_X_", v1), ("_X_² + 2_X_ + 1", v2))):
        y = 6 + 34 * k + (12 if k == 2 else 0)
        f.text(116, y + 17, t, "end", 14)
        for i, x in enumerate(v):
            if x:
                f.box(130 + 34 * i, y, 30, 24, "wash", 5)
            f.text(145 + 34 * i, y + 17, str(x), size=14)
    f.line(128, 79, 230, 79, "l")

with Fig("five", 170) as f:
    for k in range(5):
        x, y = on(128, 88, 50, k, 5); f.dot(x, y, "a", 5)
        assert (k ** 5 - k) % 5 == 0
        x, y = on(128, 88, 74, k, 5); f.text(x, y + 5, f"_X_ − {k}" if k else "_X_")

with Fig("four", 150) as f:
    at = [on(128, 74, 48, k, 4) for k in range(4)]
    for a, b in ((0, 2), (1, 3)):
        f.line(*at[a], *at[b], "h")
    for k in range(4):
        f.dot(*at[k], "a" if k % 2 == 0 else "b", 5)
        x, y = on(128, 74, 66, k, 4); f.text(x, y + 5, str(k))


# ---------------------------------------------------------------- What can take the place of the exponents?
folder("dev.ring.free.monoid.instead-of-exponents")

with Fig("dice", 134) as f:
    for k in range(2, 13):
        x, ways = 18 + 22 * (k - 2), sum(1 for i in range(1, 7) for j in range(1, 7) if i + j == k)
        for w in range(ways):
            f.dot(x, 102 - 17 * w, "a" if k == 7 else "b", 4.6 if k == 7 else 4)
        f.text(x, 128, str(k), size=13)


def corner(f, ox, oy, s, m, n):
    """The quarter plane, with the points up to (m, n)."""
    f.path(f"M{ox} {oy - s * (n + .4)}V{oy}H{ox + s * (m + .4)}", "h")
    for i in range(m + 1):
        for j in range(n + 1):
            f.dot(ox + s * i, oy - s * j, "c", 2.4)


def times(u, v):
    w = {}
    for (i, j), a in u.items():
        for (k, l), b in v.items():
            w[i + k, j + l] = w.get((i + k, j + l), 0) + a * b
    return w


with Fig("plane", 158) as f:
    u = {(0, 0): 1, (1, 0): 1, (0, 1): 1}
    ox, oy, s = 70, 128, 46
    corner(f, ox, oy, s, 3, 2)
    for (i, j), c in times(u, u).items():
        x, y = ox + s * i, oy - s * j
        f.dot(x, y, "a", 5); f.text(x + 9, y - 7, str(c), "start", 13)
    f.text(ox + s, oy + 21, "_X_"); f.text(ox + 2 * s, oy + 21, "_X_²"); f.text(ox - 12, oy - s + 5, "_Y_", "end"); f.text(ox - 12, oy - 2 * s + 5, "_Y_²", "end")

with Fig("lex", 100) as f:
    u, v = {(0, 0): 1, (0, 1): 1, (1, 0): 1}, {(0, 1): 1, (1, 0): 1}
    w, s, oy = times(u, v), 25, 68
    assert max(w) == (2, 0) and w[2, 0] == 1 and w[1, 1] == 2
    for ox, p, m, n, t in ((16, u, 1, 1, "_u_"), (92, v, 1, 1, "_v_"), (172, w, 2, 2, "_uv_")):
        corner(f, ox, oy, s, m, n)
        for q in p:
            f.dot(ox + s * q[0], oy - s * q[1], "a" if q == max(p) else "b", 5)
            if p is w:
                f.text(ox + s * q[0] + 9, oy - s * q[1] - 5, str(p[q]), "start", 12)
        f.text(ox + s * m / 2, oy + 25, t)

with Fig("hide", 168) as f:
    mine = (2, 4, 1, 3, 5, 5)
    s, ox, oy = 24, 62, 8
    for i, a in enumerate(mine):
        assert sum((a + b) % 2 == 0 for b in range(1, 7)) == 3
        for b in range(1, 7):
            if (a + b) % 2 == 0:
                f.box(ox + s * i, oy + s * (b - 1), s - 3, s - 3, "wash", 4)
            else:
                f.dot(ox + s * i + (s - 3) / 2, oy + s * (b - 1) + (s - 3) / 2, "c", 1.6)
    for b in range(1, 7):
        f.text(ox - 12, oy + s * (b - 1) + 15, str(b), "end", 13)
    for i, a in enumerate(mine):
        f.text(ox + s * i + 10, oy + 6 * s + 13, str(a), size=13)


# ---------------------------------------------------------------- What is the value of a ring element at a point?
folder("dev.ring.points.first.what-is-a-value")

PRIMES = (2, 3, 5, 7, 11, 13)

with Fig("sixty", 184) as f:
    for i, p in enumerate(PRIMES):
        x = 20 + 34 * i
        for v in range(p):
            f.dot(x, 152 - 11 * v, "a" if v == 60 % p else "c", 4.6 if v == 60 % p else 2)
        f.text(x, 174, str(p), size=13)
    f.path("M234 152V12", "h")
    f.dot(234, 24, "a", 4.6)
    f.text(242, 29, "60", "start", 13)
    f.text(234, 174, "{0}", size=13)

with Fig("surface", 184) as f:
    for i, p in enumerate(PRIMES):
        x = 24 + 40 * i
        for v in range(p):
            zero = (v * v + 1) % p == 0
            f.dot(x, 152 - 11 * v, "a" if zero else "c", 4.6 if zero else 2)
            if zero:
                f.text(x + 9, 156 - 11 * v, str(v), "start", 12)
        f.text(x, 174, str(p), size=13)

with Fig("fold", 150) as f:
    f.path("M20 75H240", "l")
    f.path("M70 12V138", "h")
    for x, y, t in ((70, 38, "_i_"), (170, 50, "_z_")):
        f.path(f"M{x} {y + 7}V{150 - y - 7}", "h")
        f.dot(x, y, "a", 4.6)
        f.dot(x, 150 - y, "b", 4.6)
        f.text(x + 10, y + 2, t, "start")
    f.text(80, 118, "−_i_", "start")
    f.text(180, 106, "_z̄_", "start")


# ---------------------------------------------------------------- What may stand in a denominator?
folder("dev.ring.points.fractions.in-a-denominator")

with Fig("six", 150) as f:
    for h in range(6):
        x, y = 50 + 40 * (h % 2), 112 - 38 * (h % 3)
        f.dot(x, y, "b", 4.6)
        f.text(x + 9, y + 5, str(h), "start", 13)
    f.text(50, 142, "0", size=12); f.text(90, 142, "1", size=12)
    for v in range(3):
        f.text(24, 116 - 38 * v, str(v), size=12)
        f.dot(210, 112 - 38 * v, "a", 4.6)
        f.text(219, 117 - 38 * v, str(v), "start", 13)
    f.path("M130 74H176M170 69L176 74L170 79", "l")

with Fig("half", 184) as f:
    for i, p in enumerate(PRIMES):
        x = 24 + 40 * i
        for v in range(p):
            here = 2 * v % p == 1
            f.dot(x, 152 - 11 * v, "a" if here else "c", 4.6 if here else 2)
            if here:
                f.text(x + 9, 157 - 11 * v, str(v), "start", 12)
        f.text(x, 174, str(p), size=13)


# ---------------------------------------------------------------- What is left if one looks only near a prime ideal?
folder("dev.ring.points.near.around-a-prime")

with Fig("lens", 130) as f:
    f.path("M14 60H250", "h")
    for i, p in enumerate((2, 3, 5, 7, 11, 13)):
        x = 28 + 40 * i
        f.dot(x, 60, "a" if p == 5 else "c", 5 if p == 5 else 3)
        f.text(x, 82 if p != 5 else 80, str(p), size=13)
    f.path("M80 60H136", "l")
    f.path("M80 60A28 28 0 1 0 136 60A28 28 0 1 0 80 60", "l")
    f.path("M128 80L148 104", "l")
    f.text(250, 50, "{0}", "end", 13)

with Fig("plane", 150) as f:
    f.path("M20 80H240", "l")
    f.path("M176 14V140", "h")
    f.dot(110, 80, "a", 5)
    f.path("M82 80A28 28 0 1 0 138 80A28 28 0 1 0 82 80", "h")
    f.text(30, 72, "_Y_ = 0", "start", 13)
    f.text(184, 28, "_X_ = 1", "start", 13)


# ---------------------------------------------------------------- How many elements does a basis have?
folder("dev.mod.free.rank.how-many")

with Fig("hotel", 150) as f:
    room = lambda n: 18 + 31 * n
    for n in range(4):
        f.path(f"M{room(n)} 28L{room(2 * n)} 70", "l")
        f.path(f"M{room(n)} 122L{room(2 * n + 1)} 80", "h")
    for n in range(4):
        f.dot(room(n), 22, "a", 5); f.dot(room(n), 128, "b", 5)
        f.text(room(n), 13, str(n), size=11); f.text(room(n), 147, str(n), size=11)
    for n in range(8):
        f.dot(room(n), 75, "a" if n % 2 == 0 else "b", 5)
        f.text(room(n), 66 if n % 2 else 91, str(n), size=11)
    for y, n in ((22, 4), (128, 4)):
        f.text(room(n), y + 3, "…")

with Fig("back", 120) as f:
    for n in range(4):
        f.path(f"M{room(2 * n)} 30L{room(n)} 92", "l")
    for n in range(8):
        f.dot(room(n), 25, "a" if n % 2 == 0 else "c", 5 if n % 2 == 0 else 4)
        f.text(room(n), 14, str(n), size=11)
    for n in range(4):
        f.dot(room(n), 97, "a", 5); f.text(room(n), 116, str(n), size=11)
    f.text(room(4), 100, "…"); f.text(172, 80, "_p_", "start")


# ---------------------------------------------------------------- Can a space be found again in its ring of functions?
folder("dev.ring.points.functions.a-space-from-its-ring")

# The subsets of {1, 2, 3}; the smaller the set of zeros, the higher the ideal.
with Fig("cube", 176) as f:
    subsets = [frozenset(n for n in (1, 2, 3) if m >> (n - 1) & 1) for m in range(8)]
    rank = {k: sorted((s for s in subsets if len(s) == k), key=sorted) for k in range(4)}
    at = {s: (128 + 76 * (i - (len(r) - 1) / 2), 18 + 46 * k) for k, r in rank.items() for i, s in enumerate(r)}
    for s in subsets:
        for t in subsets:
            if s < t and len(t) == len(s) + 1:
                (x, y), (z, w) = at[s], at[t]
                f.path(f"M{x:g} {y + 9:g}L{z:g} {w - 12:g}", "h")
    for s, (x, y) in at.items():
        f.text(x, y + 5, "∅" if not s else "{" + ", ".join(map(str, sorted(s))) + "}", size=13)

f1, f2, f3 = (lambda t: max(0, 1 - 2 * t)), (lambda t: max(0, 1 - abs(4 * t - 2))), (lambda t: max(0, 2 * t - 1))
px = lambda t: 18 + 220 * t
py = lambda v: 106 - 84 * v


def unit(f):
    f.path(f"M{px(0)} {py(0)}H{px(1)}", "h")
    for t, s in ((0, "0"), (.5, "½"), (1, "1")):
        f.text(px(t), 124, s, size=12)


with Fig("tents", 132) as f:
    unit(f)
    for g, t, n in ((f1, 0, 1), (f2, .5, 2), (f3, 1, 3)):
        f.path("M" + "L".join(f"{px(u):g} {py(g(u)):g}" for u in (0, .25, .5, .75, 1) if g(u) or abs(u - t) <= .5), "l")
        f.text(px(t), 14, f"_f_{'₁₂₃'[n - 1]}", size=13)

with Fig("squares", 132) as f:
    unit(f)
    ts = [i / 120 for i in range(121)]
    h = [f1(t) ** 2 + f2(t) ** 2 + f3(t) ** 2 for t in ts]
    assert min(h) > .19
    f.path("M" + "L".join(f"{df.n1(px(t))} {df.n1(py(v))}" for t, v in zip(ts, h)), "l")
    f.text(px(.5), 14, "_h_", size=13)

with Fig("end", 116) as f:
    for row, vals in enumerate(((1, 2, 0, 1), (0, 1, 1, 2, 0, 1), (2, 0, 1, 1, 2, 1, 0, 1))):
        y = 30 + 34 * row
        f.path(f"M12 {y}H236", "h")
        for n in range(10):
            v = vals[n] if n < len(vals) else 0
            f.dot(18 + 22 * n, y - 9 * v, "a" if v else "c", 3.4 if v else 2.6)
        f.text(238, y + 4, "…", "start")


# ---------------------------------------------------------------- How many numbers have the square one?
folder("dev.ring.cancel.square-roots.more-than-two")


def on_clock(k, n, cx, cy, r):
    """Hour k of n, clockwise, 0 at the top."""
    return cx + r * math.sin(2 * math.pi * k / n), cy - r * math.cos(2 * math.pi * k / n)


with Fig("eight", 210) as f:
    P = [on_clock(k, 8, 128, 105, 70) for k in range(8)]
    ones = [k for k in range(8) if k * k % 8 == 1]
    assert ones == [1, 3, 5, 7]
    for k in range(8):
        if k * k % 8 != k:
            f.arrow(*P[k], *P[k * k % 8], bend={3: -16, 5: 0, 7: 22, 2: 14, 6: -14, 4: 0}[k], k="l" if k in ones else "h", cut=(9, 9))
    for k in range(8):
        f.dot(*P[k], "a" if k in ones else "c", 5.4)
        x, y = on_clock(k, 8, 128, 105, 91)
        f.text(x, y + 5, str(k))

with Fig("three", 226) as f:
    def rows(y, n, a, x0, dx, wrap, name):
        X = lambda k: x0 + dx * k
        hit = {a * k % n if wrap else a * k for k in range(n)}
        for k in range(n):
            t = a * k % n if wrap else a * k
            if t < n:
                f.line(X(k), y + 5, X(t), y + 41)
        for k in range(n):
            f.dot(X(k), y, "a", 4); f.dot(X(k), y + 46, "b" if k in hit else "c", 4)
        if not wrap:
            f.text(X(n) - 6, y + 4, "…"); f.text(X(n) - 6, y + 50, "…")
        f.text(22, y + 28, name)
    rows(14, 8, 3, 58, 26, True, "3·")
    rows(88, 7, 2, 58, 26, False, "2·")
    rows(162, 8, 2, 58, 26, True, "2·")

with Fig("bumps", 214) as f:
    x0, W = 24, 208
    def graph(y, fun, scale, k="l"):
        f.path("M" + "L".join(f"{df.n1(x0 + W * i / 80)} {df.n1(y - scale * fun(i / 80))}" for i in range(81)), k)
    f.path(f"M{x0} 86H{x0 + W}", "h")
    bump = lambda c, d: (lambda x: max(0, (x - c) * (d - x)))
    graph(86, bump(.08, .45), 1700); graph(86, bump(.55, .9), 1900)
    f.text(x0 + W * .265, 20, "_f_"); f.text(x0 + W * .725, 20, "_g_")
    f.path(f"M{x0} 162H{x0 + W}", "h")
    graph(162, lambda x: x - .5, 80); f.dot(x0 + W / 2, 162, "x", 3.6)
    f.text(x0 + W / 2 + 6, 182, "_½_".replace("_", ""), "start")
    f.text(x0 + W - 6, 112, "_x_ − ½", "end")

with Fig("cut", 128) as f:
    s = [1, 1, -1, 1, -1, -1, -1, 1, -1]
    e = [(1 + v) // 2 for v in s]
    assert all(v * v == v for v in e)
    X = lambda i: 52 + 23 * i
    f.path("M44 36H244M44 108H244", "h")
    for i in range(9):
        f.dot(X(i), 36 - 18 * s[i], "a" if s[i] == 1 else "c"); f.dot(X(i), 108 - 18 * e[i], "a" if e[i] else "c")
    f.text(20, 41, "_f_"); f.text(20, 104, "_e_")
    f.text(36, 23, "1", "end", 11); f.text(36, 59, "−1", "end", 11); f.text(36, 94, "1", "end", 11); f.text(36, 113, "0", "end", 11)

with Fig("signs", 134) as f:
    X, Y = lambda b: 74 + 38 * b, lambda a: 40 + 34 * a
    for n in range(15):
        a, b = n % 3, n % 5
        if n * n % 15 == 1:
            assert a in (1, 2) and b in (1, 4)
            f.box(X(b) - 14, Y(a) - 13, 28, 26, "wash", 13)
        f.text(X(b), Y(a) + 5, str(n))
    for b in range(5):
        f.text(X(b), 14, str(b), size=11)
    for a in range(3):
        f.text(38, Y(a) + 4, str(a), size=11)
    f.path("M54 24V124M54 24H244", "h")

with Fig("mirror", 190) as f:
    t, u, ox, oy = .5, 44, 128, 100
    m = lambda p: (t * p[0] + (1 - t * t) * p[1], p[0] - t * p[1])
    keep, turnd = (1 + t, 1), (t - 1, 1)
    assert m(keep) == keep and m(turnd) == (1 - t, -1)
    at = lambda p: (ox + u * p[0], oy - u * p[1])
    f.path(f"M10 {oy}H246M{ox} 184V14", "h")
    c = 1.62
    f.raw(f'<path class="l" style="stroke-width:3" d="M{df.n1(at((-c * keep[0], -c * keep[1]))[0])} {df.n1(at((-c * keep[0], -c * keep[1]))[1])}L{df.n1(at((c * keep[0], c * keep[1]))[0])} {df.n1(at((c * keep[0], c * keep[1]))[1])}"/>')
    for s, r in ((-1.1, .85), (.15, 1.05), (.95, .7)):
        p = (s * keep[0] + r * turnd[0], s * keep[1] + r * turnd[1]); q = m(p)
        f.line(*at(p), *at(q), "h"); f.arrow(*at(p), *at(q), cut=(8, 9)); f.dot(*at(p), "a"); f.dot(*at(q), "b")


# ---------------------------------------------------------------- When does 1 + a + a^2 + ... have a meaning?
folder("dev.ring.cancel.paths.a-sum-that-stops")

ARROWS = [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]
with Fig("net", 150) as f:
    P = {1: (28, 75), 2: (104, 26), 3: (152, 124), 4: (228, 75)}
    for i, j in ARROWS:
        f.arrow(*P[i], *P[j], cut=(9, 10))
    for k, (x, y) in P.items():
        f.dot(x, y, "a", 5.4)
        f.text(x + {1: -15, 2: 0, 3: 0, 4: 15}[k], y + {1: 5, 2: -12, 3: 23, 4: 5}[k], str(k))

with Fig("tele", 92) as f:
    X = lambda k: 28 + 40 * k
    f.box(X(1) - 17, 8, 114, 76, "wash", 14)
    for k, s in enumerate(("1", "_a_", "_a_²", "_a_³")):
        f.text(X(k), 34, s)
    for k, s in enumerate(("−_a_", "−_a_²", "−_a_³", "−_a_⁴"), 1):
        f.text(X(k), 70, s)
    f.path("M10 46H222", "h")

with Fig("powers", 92) as f:
    A = [[int((i, j) in ARROWS) for j in range(1, 5)] for i in range(1, 5)]
    prod = lambda S, T: [[sum(S[i][v] * T[v][j] for v in range(4)) for j in range(4)] for i in range(4)]
    B = A
    corner = []
    for m in range(3):
        x0 = 20 + 84 * m
        corner.append(B[0][3])
        for i in range(4):
            for j in range(4):
                f.text(x0 + 17 * j, 20 + 19 * i, str(B[i][j]) if B[i][j] else "·", size=14)
        for x, s in ((x0 - 10, 1), (x0 + 61, -1)):
            f.path(f"M{x + 4 * s} 4H{x}V84H{x + 4 * s}", "h")
        B = prod(B, A)
    assert corner == [0, 2, 1] and not any(map(any, B))

with Fig("places", 150) as f:
    for k in range(5):
        for n in range(7):
            f.dot(60 + 28 * n, 34 + 24 * k, "a" if (n >= k if k else n == 0) else "c", 4.6 if (n >= k if k else n == 0) else 2.6)
        f.text(26, 39 + 24 * k, ("1", "_g_", "_g_²", "_g_³", "_g_⁴")[k])
    for n in range(7):
        f.text(60 + 28 * n, 16, ("1", "_x_", "_x_²", "_x_³", "_x_⁴", "_x_⁵", "_x_⁶")[n], size=13)
    f.text(60, 146, "⋮"); f.text(144, 146, "⋮"); f.text(228, 146, "⋮")


# ---------------------------------------------------------------- What does a finite ring know by counting?
folder("dev.ring.cancel.few-divisors.nine-at-most")

with Fig("spread", 92) as f:
    for k in range(-4, 5):
        x = 128 + 26 * k
        for r, y in ((1, 24), (0, 60)):
            # (k, r) kills (0, 1) if r = 0, and (0, 1) kills every (k, 0)
            divisor = (k, r) != (0, 0) and (r == 0 or k == 0)
            if (k, r) == (0, 0):
                f.dot(x, y, "x", 3.4)
            else:
                f.dot(x, y, "a" if divisor else "c", 5)
        f.text(x, 86, str(k).replace("-", "−"), size=11)

with Fig("nine", 176) as f:
    a, n = 3, 9
    cols = {}
    for y in range(n):
        cols.setdefault(y * a % n, []).append(y)
    assert sorted(cols) == [0, 3, 6] and all(len(c) == 3 for c in cols.values())
    for j, v in enumerate(sorted(cols, key=lambda v: cols[v][0])):
        x = 52 + 76 * j
        f.box(x - 20, 6, 40, 112, "wash", 18)
        for i, y in enumerate(cols[v]):
            f.text(x, 32 + 34 * i, str(y))
        f.arrow(x, 118, x, 158, cut=(4, 6))
        f.text(x, 172, str(v))
    f.text(76 + 14, 144, "·3", "middle", 13)


# ---------------------------------------------------------------- What if ab = 1, but ba is not 1?
folder("dev.ring.cancel.one-shift.the-lost-constant")

with Fig("ladder", 234) as f:
    names = ("0", "1", "_x_", "_x_²/2", "_x_³/6")
    Y = lambda k: 214 - 44 * k
    f.path(f"M100 {Y(1)}V12M156 {Y(1)}V12", "h")
    for k, s in enumerate(names):
        if k:
            f.path(f"M100 {Y(k)}H156", "l")
        f.text(128, Y(k) - 7 if k else Y(0) + 4, s)
    for k in range(1, 4):
        f.arrow(92, Y(k), 92, Y(k + 1), bend=-16, cut=(3, 4))
    for k in range(1, 5):
        f.arrow(164, Y(k), 164 if k > 1 else 138, Y(k - 1), bend=-16 if k > 1 else -12, cut=(3, 4) if k > 1 else (3, 6))
    f.text(62, Y(2.5) + 5, "_J_"); f.text(194, Y(2.5) + 5, "_D_")

with Fig("cut", 96) as f:
    n = 4
    D = [[int(j == i + 1) for j in range(n)] for i in range(n)]
    J = [[int(i == j + 1) for j in range(n)] for i in range(n)]
    mm = lambda S, T: [[sum(S[i][v] * T[v][j] for v in range(n)) for j in range(n)] for i in range(n)]
    for x0, M, gone in ((38, mm(D, J), 3), (164, mm(J, D), 0)):
        assert all(M[i][j] == int(i == j != gone) for i in range(n) for j in range(n))
        for i in range(n):
            for j in range(n):
                f.text(x0 + 18 * j, 22 + 20 * i, "1" if M[i][j] else ("0" if i == j else "·"), size=14)
        for x, s in ((x0 - 11, 1), (x0 + 65, -1)):
            f.path(f"M{x + 4 * s} 5H{x}V88H{x + 4 * s}", "h")


# ---------------------------------------------------------------- What does the number one know about addition?
folder("dev.ring.cancel.divisible.the-half-turn")

with Fig("sum", 176) as f:
    cx, cy, r = 128, 90, 62
    at = lambda s, q: (cx + q * math.cos(2 * math.pi * s), cy - q * math.sin(2 * math.pi * s))
    def arc(q, s, e):
        n = 60
        return "M" + "L".join("%.1f %.1f" % at(s + (e - s) * i / n, q + (6 * i / n if q == 40 else 0)) for i in range(n + 1))
    f.path(arc(r, 0, 1) + "Z", "h")
    f.path(arc(30, 0, 1 / 3), "l"); f.path(arc(40, 1 / 3, 1 / 3 + 3 / 4), "l")
    for s, name in ((0, "0"), (1 / 3, "1/3"), (1 / 12, "1/12")):
        f.line(cx, cy, *at(s, r), "h"); f.dot(*at(s, r), "a", 4)
        x, y = at(s, r + (26 if s == 1 / 12 else 19)); f.text(x, y + 5, name)

with Fig("three", 262) as f:
    # elements 0, 1, a, a + 1 as pairs (p, q) for p + q a, with 1 + 1 = 0
    name = {(0, 0): "0", (1, 0): "1", (0, 1): "_a_", (1, 1): "_a_ + 1"}
    for row, aa in enumerate(((0, 0), (0, 1), (1, 1))):
        def mul(s, t):
            q, u = s[0] * t[1] + s[1] * t[0], s[1] * t[1]
            return ((s[0] * t[0] + u * aa[0]) % 2, (q + u * aa[1]) % 2)
        y0 = 44 + 86 * row
        order = ((0, 1), (0, 0), (1, 0), (1, 1)) if aa == (0, 0) else ((0, 0), (1, 0), (0, 1), (1, 1))
        X = {s: 36 + 60 * i for i, s in enumerate(order)}
        for s, x in X.items():
            f.text(x, y0 + 6, name[s])
            z, w = mul(s, s), lambda v: 24 if v == (1, 1) else 10
            if z == s:
                f.loop(x, y0 - 10)
            else:
                d = 1 if X[z] > x else -1
                f.arrow(x + d * w(s), y0 - 3 * d, X[z] - d * w(z), y0 - 3 * d, cut=(0, 0))


# ---------------------------------------------------------------- Can a part of a ring have a one of its own?
folder("dev.ring.cancel.corner.six-is-one")

with Fig("corner", 150) as f:
    n, m, w = 4, 2, 32
    for i in range(n):
        for j in range(n):
            x, y = 64 + w * j, 8 + w * i
            f.box(x, y, w - 3, w - 3, "wash" if i < m and j < m else "c", 3)
            f.text(x + (w - 3) / 2, y + 20, "1" if i == j < m else ("" if i < m and j < m else "0"), size=14)

with Fig("stairs", 132) as f:
    for i in range(1, 5):
        for j in range(9):
            f.dot(38 + 22 * j, 20 + 28 * (i - 1), "a" if j < i else "c", 6)
        f.text(38 + 22 * 9, 24 + 28 * (i - 1), "…")


# ---------------------------------------------------------------- What does 1 - ab know about 1 - ba?
folder("dev.ring.cancel.rectangular.a-hundred-rows")

with Fig("rects", 230) as f:
    L, s = 92, 11
    f.box(14, 10, s, L, "wash", 2); f.text(34, 61, "·", size=20)
    f.box(44, 10 + L / 2 - s / 2, L, s, "wash", 2); f.text(149, 62, "=", size=18)
    f.text(19, 116, "_u_"); f.text(90, 42, "_v_"); f.text(206, 61, "_uv_")
    f.box(160, 10, L, L, "wash", 2)
    y = 128
    f.box(14, y + L / 2 - s / 2, L, s, "wash", 2); f.text(117, y + 51, "·", size=20); f.text(60, y + 34, "_v_"); f.text(148, y + 20, "_u_"); f.text(198, y + 51, "_vu_")
    f.box(128, y, s, L, "wash", 2); f.text(153, y + 52, "=", size=18)
    f.box(168, y + L / 2 - s / 2, s, s, "wash", 2)


# ---------------------------------------------------------------- When is the power of a sum the sum of the powers?
folder("dev.ring.cancel.power-additive.a-lost-mark")

with Fig("pascal", 212) as f:
    for n in range(10):
        for k in range(n + 1):
            f.dot(128 + 24 * (k - n / 2), 14 + 20 * n, "a" if math.comb(n, k) % 3 else "c", 6)

with Fig("table", 236) as f:
    prime = lambda m: all(m % d for d in range(2, m))
    law = lambda m, n: prime(m) and n in (m, m ** 2, m ** 3)
    for m in range(2, 10):
        x = 46 + 25 * (m - 2)
        f.text(x, 226, str(m), size=13)
        for n in range(2, 10):
            y = 194 - 25 * (n - 2)
            if m == 2:
                f.text(18, y + 5, str(n), size=13)
            holds = all((a + b) ** n % m == (a ** n + b ** n) % m for a in range(m) for b in range(m))
            assert holds or not law(m, n)
            if holds:
                f.dot(x, y, "a" if law(m, n) else "c", 6)
    f.path("M32 6V210H236", "h")


# ---------------------------------------------------------------- When are two factorisations the same?
folder("dev.ring.factors.associates.forgetting-units")

with Fig("hyper", 236) as f:
    s, X, Y = 21, (lambda x: 24 + 21 * x), (lambda y: 222 - 21 * y)
    f.path(f"M{X(0)} 4V{Y(0)}H250", "l")
    for c, k in ((7, "l"), (1, "l")):
        lo, hi = c / 10.2, 10.2
        pts = [lo * (hi / lo) ** (i / 60) for i in range(61)]
        f.path("M" + "L".join(f"{X(x):.1f} {Y(c / x):.1f}" for x in pts), k)
    r2 = 2 ** .5
    for a in range(0, 12):
        for b in range(-9, 10):
            x, y = a + b * r2, a - b * r2
            if 0 < x < 10.4 and 0 < y < 10.2:
                N = a * a - 2 * b * b
                f.dot(X(x), Y(y), "a" if N in (1, 7) else "h", 4.4 if N in (1, 7) else 1.6)
    f.text(X(4.41) + 26, Y(1.59) - 6, "3 + √2", size=12); f.text(X(1.59) + 29, Y(4.41) - 2, "3 − √2", size=12)
    f.text(X(1) + 9, Y(1) - 5, "1", size=12); f.text(X(5.83), Y(.17) + 15, "_e_", size=13)

with Fig("thirds", 164) as f:
    X = lambda t: 24 + 70 * t
    for row, (name, v) in enumerate((("_f_", (1, 0, 0, 1)), ("_g_", (1, 0, 0, -1)))):
        y0 = 40 + 82 * row
        f.path(f"M{X(0)} {y0}H{X(3)}", "h")
        for i in range(4):
            f.path(f"M{X(i)} {y0 - 4}V{y0 + 4}", "h")
        f.path("M" + "L".join(f"{X(i)} {y0 - 30 * w}" for i, w in enumerate(v)), "l")
        f.text(10, y0 + 5, name)


# ---------------------------------------------------------------- What is a prime, and what is only irreducible?
folder("dev.ring.circle.degree.three-ways")

with Fig("square", 256) as f:
    P = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for n, (pairs, cx, cy) in enumerate(((((0, 2), (1, 3)), 128, 60), (((0, 1), (2, 3)), 66, 188), (((1, 2), (3, 0)), 190, 188))):
        r = 44
        f.path("M" + "L".join(f"{cx + r * math.cos(2 * math.pi * i / 72):.1f} {cy + r * math.sin(2 * math.pi * i / 72):.1f}" for i in range(72)) + "Z", "h")
        for i, j in pairs:
            f.line(cx + r * P[i][0], cy - r * P[i][1], cx + r * P[j][0], cy - r * P[j][1])
        for x, y in P:
            f.dot(cx + r * x, cy - r * y, "a", 4)


# ---------------------------------------------------------------- Why does one generator for every ideal make factorisation unique?
folder("dev.ring.factors.pid-unique.two-halves")

with Fig("stairs", 126) as f:
    chain = (60, 12, 4, 2)
    assert all(a % b == 0 and a != b for a, b in zip(chain, chain[1:]))
    x = lambda i: 12 + 58 * i
    y = lambda i: 112 - 26 * i
    f.path(f"M{x(0)} {y(0)}" + "".join(f"H{x(i + 1)}V{y(min(i + 1, 3))}" for i in range(4)), "l")
    for i, a in enumerate(chain):
        f.text(x(i) + 29, y(i) - 10, f"({a})", size=15)
        f.dot(x(i) + 29, y(i), "a", 3.6)


# ---------------------------------------------------------------- Which roots belong together?
folder("dev.ring.factoring.quartic.which-pairs")

with Fig("square", 104) as f:
    R = (1 + 1j, -1 + 1j, -1 - 1j, 1 - 1j)
    assert all(r ** 4 == -4 for r in R)
    for n, pairs in enumerate((((0, 3), (1, 2)), ((0, 1), (2, 3)), ((0, 2), (1, 3)))):
        cx, cy, s = 43 + 85 * n, 52, 24
        f.path(f"M{cx - 38} {cy}H{cx + 38}M{cx} {cy + 40}V{cy - 40}", "h")
        for i, j in pairs:
            f.line(cx + s * R[i].real, cy - s * R[i].imag, cx + s * R[j].real, cy - s * R[j].imag)
        for r in R:
            f.dot(cx + s * r.real, cy - s * r.imag, "a", 4)


# ---------------------------------------------------------------- When does a greatest common divisor exist?
folder("dev.ring.circle.gcd.odd-number")

with Fig("beads", 112) as f:
    P = {0: (1, 0), 1: (0, 1), 2: (-1, 0), 3: (0, -1)}  # quarter turns
    zf, zg = [0, 1, 2, 3], [0, 0, 1, 2]
    common = [k for k in P for _ in range(min(zf.count(k), zg.count(k)))]
    assert common == [0, 1, 2]
    for n, (name, z) in enumerate((("_f_", zf), ("_g_", zg), ("both", common))):
        cx, cy, r = 43 + 85 * n, 44, 26
        f.path("M" + "L".join(f"{cx + r * math.cos(2 * math.pi * i / 72):.1f} {cy + r * math.sin(2 * math.pi * i / 72):.1f}" for i in range(72)) + "Z", "h")
        for k, (x, y) in P.items():
            for j in range(z.count(k)):
                f.dot(cx + (r + 9 * j) * x, cy - (r + 9 * j) * y, "a", 4)
        f.text(cx, 100, name)


# ---------------------------------------------------------------- Why does unique factorisation survive one more variable?
folder("dev.ring.content.inheritance.two-kinds")

with Fig("lines", 206) as f:
    primes = (2, 3, 5, 7)
    X = lambda i: 62 + 48 * i
    Y = lambda p, r: 160 - 130 * r / p
    for i, p in enumerate(primes):
        f.path(f"M{X(i)} 14V176", "l")
        for r in range(p):
            f.dot(X(i), Y(p, r), "h", 2.2)
        f.text(X(i), 196, str(p), size=13)
    for name, c in (("_X_", 0), ("_X_ + 2", 2), ("_X_ + 3", 3)):
        pts = [(X(i), Y(p, -c % p)) for i, p in enumerate(primes)]
        for (x, y), p in zip(pts, primes):
            assert (round((160 - y) * p / 130) + c) % p == 0
            f.dot(x, y, "a", 4)
        d = f"M{pts[0][0]} {pts[0][1]:.1f}"
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            d += f"C{x0 + 20} {y0:.1f} {x1 - 20} {y1:.1f} {x1} {y1:.1f}"
        f.path(d, "l")
        f.text(X(3) + 8, pts[-1][1] + 5, name, "start", 12)


# ---------------------------------------------------------------- Can the values at a few whole numbers decide?
folder("dev.ring.factoring.prime-digits.read-the-digits")

with Fig("plane", 176) as f:
    s, ox, oy = 15, 74, 88
    f.path(f"M4 {oy - 80}H{ox}V{oy - 4 * s}A{4 * s} {4 * s} 0 0 1 {ox} {oy + 4 * s}V{oy + 80}H4Z", "wash")
    f.path(f"M4 {oy}H252M{ox} {oy - 80}V{oy + 80}", "h")
    z = [complex(-1, .1), complex(1, 1.5), complex(1, -1.5)]
    F = lambda x: 2 * x ** 3 + 2 * x + 7
    for i in range(3):
        for _ in range(60):
            z[i] -= F(z[i]) / (6 * z[i] ** 2 + 2)
        assert abs(F(z[i])) < 1e-9 and (z[i].real <= 0 or abs(z[i]) < 4)
        f.dot(ox + s * z[i].real, oy - s * z[i].imag, "a", 4)
    assert len({(round(w.real, 3), round(w.imag, 3)) for w in z}) == 3
    c = ox + 10 * s
    f.path("M" + "L".join(f"{c + s * math.cos(2 * math.pi * i / 48):.1f} {oy + s * math.sin(2 * math.pi * i / 48):.1f}" for i in range(48)) + "Z", "l")
    f.dot(c, oy, "b", 3)
    f.text(c, oy + 34, "10", size=13); f.text(ox + 4 * s + 6, oy + 17, "4", size=13)


# ---------------------------------------------------------------- What do the remainders of a polynomial say about its factors?
folder("dev.ring.factoring.degree-patterns.two-witnesses")

with Fig("rows", 118) as f:
    def sums(ds):
        s = {0}
        for d in ds:
            s |= {a + d for a in s}
        return s
    X = lambda d: 92 + 34 * d
    for d in range(5):
        f.text(X(d), 20, str(d), size=13)
    f.text(10, 20, "degree", "start", 12)
    for k, (p, ds) in enumerate(((2, (1, 3)), (3, (2, 2)))):
        y = 52 + 36 * k
        f.text(10, y + 5, f"modulo {p}", "start", 12)
        for d in range(5):
            f.dot(X(d), y, "a" if d in sums(ds) else "c", 7)


# ---------------------------------------------------------------- What if a prime divides almost all coefficients?
folder("dev.ring.factoring.one-edge.a-tilted-line")

with Fig("heights", 104) as f:
    height = lambda a: next(k for k in range(20) if a % 2 ** (k + 1))
    s = 18
    for x0, name, cs in ((14, "_X_³ + 4", (4, 0, 0, 1)), (92, "_X_⁴ + 4", (4, 0, 0, 0, 1)), (194, "_X_² − 2_X_ + 2", (2, -2, 1))):
        n, y0 = len(cs) - 1, 66
        for i in range(n + 1):
            for h in range(3):
                f.dot(x0 + s * i, y0 - s * h, "h", 1.6)
        a, b = height(cs[0]), height(cs[-1])
        f.line(x0, y0 - s * a, x0 + s * n, y0 - s * b, "l")
        for i, c in enumerate(cs):
            if c:
                f.dot(x0 + s * i, y0 - s * height(c), "a", 4)
        for i in range(1, n):
            if (a * (n - i) + b * i) % n == 0:
                f.dot(x0 + s * i, y0 - s * (a * (n - i) + b * i) // n, "c", 4.5)
        f.text(x0 + s * n / 2, 96, name, size=12)

with Fig("table", 150) as f:
    s, x0, y0, i0, j0 = 22, 70, 20, 2, 1
    for i in range(5):
        for j in range(4):
            if i < i0 or j < j0:
                f.path(f"M{x0 + s * i} {y0 + s * j}h{s}v{s}h{-s}Z", "wash")
    for i in range(5):
        for j in range(4):
            f.path(f"M{x0 + s * i} {y0 + s * j}h{s}v{s}h{-s}Z", "h")
            if i + j == i0 + j0:
                f.dot(x0 + s * i + s / 2, y0 + s * j + s / 2, "a" if (i, j) == (i0, j0) else "c", 5)
    f.text(x0 + s * i0 + s / 2, 13, "_i_₀", size=13)
    f.text(x0 - 14, y0 + s * j0 + 16, "_j_₀", size=13)
    f.text(x0 + s * 2.5, 134, "_i_", size=13)
    f.text(x0 + s * 5 + 14, y0 + s * 2 + 4, "_j_", size=13)


# ---------------------------------------------------------------- What stands in the place of a missing divisor?
folder("dev.ring.circle.ideals.three-points")

with Fig("pairs", 72) as f:
    P = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for n, pairs in enumerate((((0, 2), (1, 3)), ((0, 1), (2, 3)), ((0, 3), (1, 2)))):
        cx, cy, r = 43 + 85 * n, 36, 27
        f.path("M" + "L".join(f"{cx + r * math.cos(2 * math.pi * i / 72):.1f} {cy + r * math.sin(2 * math.pi * i / 72):.1f}" for i in range(72)) + "Z", "h")
        for a, b in pairs:
            f.line(cx + r * P[a][0], cy - r * P[a][1], cx + r * P[b][0], cy - r * P[b][1], "l")
        for x, y in P:
            f.dot(cx + r * x, cy - r * y, "a", 4)


# ---------------------------------------------------------------- Must one be able to divide in order to have one generator?
folder("dev.ring.euclid.nineteen-principal.double-the-quotient")

with Fig("discs", 214) as f:
    s, ox, oy, h = 40, 108, 150, math.sqrt(19) / 2
    grid = [(a + b / 2, b * h) for b in (0, 1) for a in range(-3, 4)]
    grid = [(x, y) for x, y in grid if -1.7 <= x <= 2.7]
    for x, y in grid:
        f.path("M" + "L".join(f"{ox + s * (x + math.cos(2 * math.pi * i / 72)):.1f} {oy - s * (y + math.sin(2 * math.pi * i / 72)):.1f}" for i in range(72)) + "Z", "h")
    for x, y in grid:
        f.dot(ox + s * x, oy - s * y, "b", 3)
    assert min(math.hypot(x - .25, y - h / 2) for x, y in grid) > 1
    f.line(ox, oy, ox + s / 2, oy - s * h, "l")
    f.dot(ox + s / 4, oy - s * h / 2, "a", 4.5)
    f.text(ox - 4, oy + 18, "0", size=13)
    f.text(ox + s + 2, oy + 18, "1", size=13)
    f.text(ox + s / 2 + 8, oy - s * h - 6, "_θ_", "start", 14)


# ---------------------------------------------------------------- Can one see that a factor occurs twice without finding it?
folder("dev.ring.multiple.remove.nobody-looked")

with Fig("graph", 150) as f:
    F = lambda x: x ** 5 - x ** 4 - 3 * x ** 3 + x * x + 3 * x + 1
    X, Y = lambda x: 90 + 62 * x, lambda y: 96 - 24 * y
    g = (1 + math.sqrt(5)) / 2
    assert max(abs(F(g)), abs(F(1 - g)), abs(F(-1))) < 1e-9
    f.path(f"M8 {Y(0)}H248", "h")
    xs = [-1.22 + 3.24 * i / 200 for i in range(201)]
    f.path("M" + "L".join(f"{X(x):.1f} {Y(F(x)):.1f}" for x in xs if -2.1 < F(x) < 3.8), "l")
    for x in (-1, 1 - g, g):
        f.dot(X(x), Y(0), "a", 4)
    f.text(X(-1) - 6, Y(0) - 10, "−1", size=13)


# ---------------------------------------------------------------- Can X itself be a product?
folder("dev.ring.factoring.x-itself.two-sheets")

with Fig("sheets", 122) as f:
    for k, (name, a, b) in enumerate((("modulo 2", "_X_", "1"), ("modulo 3", "1", "_X_"))):
        y = 34 + 46 * k
        f.path(f"M70 {y}H232L248 {y + 32}H86Z", "wash")
        f.text(4, y + 21, name, "start", 12)
        f.text(124, y + 22, a, size=16)
        f.text(196, y + 22, b, size=16)
    f.text(116, 20, "3_X_ + 4", size=13)
    f.text(190, 20, "4_X_ + 3", size=13)


# ---------------------------------------------------------------- Is it enough to look at the prime ideals?
folder("dev.ring.gcd.prime-criterion.worst-exception")

with Fig("hit", 140) as f:
    def oval(cx, cy, rx, ry, tilt, cls):
        c, s = math.cos(tilt), math.sin(tilt)
        P = [(rx * math.cos(2 * math.pi * i / 72), ry * math.sin(2 * math.pi * i / 72)) for i in range(72)]
        f.path("M" + "L".join(f"{cx + c * x - s * y:.1f} {cy + s * x + c * y:.1f}" for x, y in P) + "Z", cls)
    oval(128, 102, 30, 21, 0, "wash")
    oval(96, 74, 84, 44, .35, "l")
    oval(160, 74, 84, 44, -.35, "l")
    f.text(128, 107, "_M_")
    for x, y, n in ((44, 52, "_s_"), (212, 52, "_s_′"), (122, 60, "_ss_′")):
        f.dot(x, y, "a", 4)
        f.text(x + 12, y + 5, n, "start", 13)


# ---------------------------------------------------------------- How does one check a factorisation in many variables?
folder("dev.ring.poly.grid.put-in-numbers")

with Fig("grid", 156) as f:
    n = 0
    for x in range(6):
        for y in range(6):
            zero = (x - y) * (x + y - 5) == 0
            n += zero
            f.dot(63 + 26 * x, 143 - 26 * y, "a" if zero else "h", 5 if zero else 3)
    assert n == 12


# ---------------------------------------------------------------- Can unique factorisation be repaired by admitting denominators?
folder("dev.ring.circle.cut.one-point-removed")

with Fig("proj", 138) as f:
    cx, cy, r = 92, 72, 54
    f.path("M" + "L".join(f"{cx + r * math.cos(2 * math.pi * i / 90):.1f} {cy + r * math.sin(2 * math.pi * i / 90):.1f}" for i in range(90)) + "Z", "h")
    f.path(f"M4 {cy}H252", "l")
    for x, y in ((4 / 5, 3 / 5), (12 / 13, -5 / 13), (-5 / 13, -12 / 13)):
        s = x / (1 - y)
        ex, ey = (s, 0) if s > x > 0 and y > 0 else (x, y)
        f.line(cx, cy - r, cx + r * ex, cy - r * ey, "l")
        f.dot(cx + r * x, cy - r * y, "a", 4)
        f.dot(cx + r * s, cy, "b", 3.5)
    f.dot(cx, cy - r, "c", 5)
    f.text(cx - 14, cy - r - 2, "_q_", size=14)
    f.text(cx + 2 * r, cy + 20, "_s_", size=14)


# ---------------------------------------------------------------- Is at least the number of factors the same?
folder("dev.ring.factors.carlitz.black-beads")

with Fig("strings", 128) as f:
    for k in range(4):
        x = 20 + 66 * k
        f.path(f"M{x - 12} 34a12 12 0 0 1 12 -12H{x + 18}a12 12 0 0 1 0 24H{x}a12 12 0 0 1 -12 -12Z", "l")
        f.dot(x, 34, "a", 6)
        f.dot(x + 18, 34, "c", 6)
    for k in range(2):
        x = 26 + 132 * k
        f.path(f"M{x - 14} 96a14 14 0 0 1 14 -14H{x + 72}a14 14 0 0 1 0 28H{x}a14 14 0 0 1 -14 -14Z", "l")
        for i in range(4):
            f.dot(x + 24 * i, 96, "a" if k == 0 else "c", 6)


# ---------------------------------------------------------------- Why is factorisation unique on the sphere and not on the circle?
folder("dev.ring.circle.sphere.one-minus-height")

with Fig("table", 124) as f:
    f.text(134, 18, "circle", size=13)
    f.text(208, 18, "sphere", size=13)
    for k, name in enumerate(("real", "complex")):
        f.text(84, 55 + 48 * k, name, "end", 13)
        for j in range(2):
            x, y = 97 + 74 * j, 28 + 48 * k
            f.path(f"M{x} {y}h74v48h-74Z", "h")
            f.text(x + 37, y + 29, "no" if (k, j) == (0, 0) else "?", size=15)


# ---------------------------------------------------------------- When does a power minus a number factor?
folder("dev.ring.factoring.capelli.minus-four")

with Fig("tower", 160) as f:
    for y, basis in ((144, "1"), (84, "1, _β_, _β_²"), (24, "1, _α_, …, _α_⁸")):
        f.dot(70, y, "a", 4)
        f.text(88, y + 5, basis, "start", 14)
    f.line(70, 138, 70, 90, "l")
    f.line(70, 78, 70, 30, "l")
    f.text(58, 119, "_β_³ = 2", "end", 12)
    f.text(58, 59, "_α_³ = _β_", "end", 12)


# ---------------------------------------------------------------- Can one count the factors modulo a prime before finding any?
folder("dev.ring.factoring.count.five-equations")

with Fig("boxes", 96) as f:
    x = 18
    for cols, rows in ((2, 1), (2, 2), (4, 2)):
        w, h = 14 + 20 * cols, 14 + 20 * rows
        f.path(f"M{x} {90 - h}h{w}v{h}h-{w}Z", "l")
        for i in range(cols):
            for j in range(rows):
                f.dot(x + 17 + 20 * i, 73 - 20 * j, "a" if j == 0 and i < 2 else "h", 5 if j == 0 and i < 2 else 3.5)
        x += w + 9

with Fig("cycles", 116) as f:
    f.text(36, 64, "0", size=16)
    f.path("M44 52a13 13 0 1 0 -16 0", "l")
    for cx, names in ((104, "124"), (200, "365")):
        P = [(cx + 34 * math.sin(2 * math.pi * k / 3), 62 - 34 * math.cos(2 * math.pi * k / 3)) for k in range(3)]
        for k in range(3):
            (x0, y0), (x1, y1) = P[k], P[(k + 1) % 3]
            f.text(x0, y0 + 5, names[k], size=16)
            dx, dy = (x1 - x0) / math.hypot(x1 - x0, y1 - y0), (y1 - y0) / math.hypot(x1 - x0, y1 - y0)
            ax, ay, bx, by = x0 + 13 * dx, y0 + 13 * dy, x1 - 13 * dx, y1 - 13 * dy
            f.line(ax, ay, bx, by, "l")
            f.path(f"M{bx - 7 * dx - 3.5 * dy:.1f} {by - 7 * dy + 3.5 * dx:.1f}L{bx:.1f} {by:.1f}L{bx - 7 * dx + 3.5 * dy:.1f} {by - 7 * dy - 3.5 * dx:.1f}", "l")
