"""Draw the figures of the reading on the net of a solid. Positions are computed from the objects themselves.

    python3 tools/reading_figures_quotient_surfaces.py
"""
import math

import drill_figures as df

Fig, n1 = df.Fig, df.n1
df.HERE = df.HERE.parents[2] / "library/developments/dev.geo.quotient-surfaces.net.three-arms/figures"
df.HERE.mkdir(parents=True, exist_ok=True)


def poly(f, pts, k="l", close=False, more=""):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + ("Z" if close else ""), k, more)


def seen(p, yaw=25, tilt=24):
    """Right, up, towards the eye, as in the tool `net`."""
    a, b = math.radians(yaw), math.radians(tilt)
    x, y, z = p
    u, v = x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)
    return u, z * math.cos(b) + v * math.sin(b), z * math.sin(b) - v * math.cos(b)


S = (1, -1)
CORNERS = [(x, y, z) for x in S for y in S for z in S]
EDGES = [(p, q) for i, p in enumerate(CORNERS) for q in CORNERS[i + 1:] if sum(a != b for a, b in zip(p, q)) == 1]
FACES = [tuple(s * (i == j) for i in range(3)) for j in range(3) for s in S]
front = [n for n in FACES if seen(n)[2] > 0]
shown = lambda p: any(sum(a * b for a, b in zip(n, p)) > 1 - 1e-9 for n in front)
mid = lambda p, q: tuple((a + b) / 2 for a, b in zip(p, q))


def cube(f, cx, cy, r):
    at = lambda p: (cx + r * seen(p)[0], cy - r * seen(p)[1])
    for p, q in EDGES:
        poly(f, [at(p), at(q)], "l" if shown(mid(p, q)) else "h", more="" if shown(mid(p, q)) else ' stroke-dasharray="3 4"')
    return at


# The three kinds of axes.
with Fig("three-axes", 214) as f:
    at = cube(f, 124, 108, 48)
    for p, k, n, d in (((0, 0, 1), "a", "4", (0, -9)), ((1, -1, 1), "b", "3", (12, -4)), ((-1, -1, 0), "c", "2", (-13, 5))):
        far = 1.62 if k == "a" else 1.5 if k == "b" else 2.1
        a, b = at(tuple(far * c for c in p)), at(p)
        f.line(*a, *b)
        o, u = at(tuple(-c for c in p)), at(tuple(-far * c for c in p))
        f.line(*o, *u)
        f.dot(*b, k)
        f.text(a[0] + d[0], a[1] + d[1], n)

# The net for the cube.
with Fig("net", 104) as f:
    x = lambda i: 34 + 37 * i
    f.line(x(0), 78, x(5), 78); f.line(x(2), 78, x(2), 34)
    for i in range(6):
        f.dot(x(i), 78, "a" if i != 2 else "c", 6)
    f.dot(x(2), 34, "a", 6)
    f.text(x(2) + 14, 40, "2", "start"); f.text(x(0), 101, "3"); f.text(x(5), 101, "4")

# A half plane rolled up to a cone: the edge meets itself, v on -v.
with Fig("cone", 218) as f:
    f.raw('<rect class="wash" x="30" y="12" width="196" height="72" rx="0"/>')
    f.line(30, 84, 226, 84)
    f.dot(128, 84, "c"); f.dot(196, 84); f.dot(60, 84)
    f.text(196, 103, "_v_"); f.text(60, 103, "−_v_"); f.text(128, 103, "0")
    f.arrow(196, 80, 60, 80, bend=62, cut=(8, 10))
    f.path("M92 134L128 206L164 134", "l"); f.raw('<ellipse class="l" fill="none" cx="128" cy="134" rx="36" ry="9"/>')
    f.dot(128, 206, "c"); f.dot(142, 178); f.text(154, 184, "±_v_", "start")

# The tip opens into the circle of all directions.
with Fig("tube", 150) as f:
    for x in (58, 196):
        f.raw(f'<ellipse class="l" fill="none" cx="{x}" cy="22" rx="40" ry="9"/>')
        f.raw(f'<ellipse class="l" fill="none" cx="{x}" cy="122" rx="40" ry="9"/>')
    f.line(18, 22, 98, 122); f.line(98, 22, 18, 122); f.dot(58, 72, "c")
    f.path("M156 22C172 56 172 88 156 122", "l"); f.path("M236 22C220 56 220 88 236 122", "l")
    f.raw('<ellipse class="wash" cx="196" cy="72" rx="28" ry="7"/>'); f.raw('<ellipse class="l" fill="none" cx="196" cy="72" rx="28" ry="7"/>')
    f.arrow(110, 72, 158, 72, cut=(2, 2))
    f.text(76, 77, "0", "start"); f.text(196, 148, "directions", size=13)

# For n = 3: along the first curves s/t^2 keeps its value, along the second s^2/t.
with Fig("ways", 150) as f:
    for x0, square, s in ((62, True, "_s_ = _ct_²"), (194, False, "_s_² = _ct_")):
        f.line(x0 - 54, 66, x0 + 54, 66, "h"); f.line(x0, 12, x0, 120, "h")
        for c in (-2, -.7, .7, 2):
            pts = []
            for i in range(-40, 41):
                v = i / 40
                p = (c * v * v, v) if square else (v, v * v / c)
                if max(map(abs, p)) <= 1:
                    pts.append((x0 + 52 * p[0], 66 - 52 * p[1]))
            poly(f, pts)
        f.dot(x0, 66, "c")
        f.text(x0, 144, s)
    f.text(122, 62, "_s_", size=13); f.text(70, 20, "_t_", "start", 13)

# Three lines for n = 4, each crossing the next, and the two curves at the ends.
with Fig("chain", 128) as f:
    arcs = [(6, 40, 74, 78), (46, 88, 114, 50), (86, 40, 154, 78), (126, 88, 194, 50), (170, 40, 240, 78)]
    arcs = [(12, 92, 70, 28), (44, 28, 108, 92), (82, 92, 156, 28), (130, 28, 196, 92), (170, 92, 240, 28)]
    names = ["_s_ = 0", "_E_₁", "_E_₂", "_E_₃", "_t_ = 0"]
    for i, (x, y, u, v) in enumerate(arcs):
        end = i in (0, 4)
        up = -1 if y > v else 1
        f.path(f"M{x} {y}Q{(x + u) / 2} {(y + v) / 2 + 14 * (-up)} {u} {v}", "h" if end else "l", ' stroke-dasharray="4 4"' if end else "")
        f.text(max(x, 24), y + 20 if y > v else y - 10, names[i])

# The ball folded together by the rotations of the cube: two of the small triangles, sewn along their sides.
with Fig("three-corners", 170) as f:
    a, b, c = (128, 22), (44, 132), (214, 120)
    m = lambda p, q, bend: ((p[0] + q[0]) / 2 + bend[0], (p[1] + q[1]) / 2 + bend[1])
    q = lambda p, r, bend: f"Q{n1(m(p, r, bend)[0])} {n1(m(p, r, bend)[1])} {r[0]} {r[1]}"
    d = f"M{a[0]} {a[1]}{q(a, b, (-26, -16))}{q(b, c, (0, 34))}{q(c, a, (26, -16))}Z"
    f.path(d, "wash"); f.path(d, "l")
    f.path(f"M{a[0]} {a[1]}Q{118} {80} {b[0]} {b[1]}", "h", ' stroke-dasharray="3 4"')
    f.path(f"M{b[0]} {b[1]}Q{136} {104} {c[0]} {c[1]}", "h", ' stroke-dasharray="3 4"')
    f.path(f"M{c[0]} {c[1]}Q{140} {84} {a[0]} {a[1]}", "h", ' stroke-dasharray="3 4"')
    f.dot(*a, "c"); f.dot(*b, "b"); f.dot(*c, "a")
    f.text(a[0], a[1] - 9, "2"); f.text(b[0] - 13, b[1] + 5, "3"); f.text(c[0] + 13, c[1] + 5, "4")

# The orders of F2 for the cube: equal steps from the zero at the pole to half the degree.
with Fig("steps", 176) as f:
    x0, y0, h = 40, 138, 26
    X = lambda t: x0 + 190 * t
    Y = lambda v: y0 - h * v
    for v in range(5):
        f.line(x0, Y(v), X(1), Y(v), "h"); f.text(x0 - 10, Y(v) + 5, str(v), "end", 13)
    for n, e, k in ((2, 0, "c"), (3, 1, "b"), (4, 0, "a")):
        poly(f, [(X(0), Y(e)), (X(1), Y(4))])
    for n, e, k in ((4, 0, "a"), (2, 0, "c"), (3, 1, "b")):
        for i in range(1, n):
            f.dot(X(i / n), Y(e + i * (4 - e) / n), k)
    f.dot(X(1), Y(4), "a", 6)
    f.text(X(0), 160, "pole", size=13); f.text(X(1), 160, "middle", size=13)

# The large picture: seven lines over one point, with the powers and the orders of F2. Few and large, for a phone.
with Fig("three-chains", 390, 520) as f:
    mid0, mid1, top = (18, 292), (502, 292), 246
    f.path(f"M{mid0[0]} {mid0[1]}Q260 {top} {mid1[0]} {mid1[1]}", "l", ' style="stroke-width:3.6"')
    f.text(478, 268, "−_e_", size=19); f.text(478, 318, "4", size=24)

    def middle(x):                       # the height of the middle line; its parameter is even in x
        t = (x - mid0[0]) / (mid1[0] - mid0[0])
        return mid0[1] * (1 - t) ** 2 + 2 * top * t * (1 - t) + mid1[1] * t * t

    up = ("", "²", "³")
    for x, n, weights in ((82, 2, (2,)), (212, 3, (3, 2)), (366, 4, (3, 2, 1))):
        p = (x, middle(x))
        for i, w in enumerate(weights):
            # Each line starts a little before the crossing and ends a little after the next one.
            s = 1 if i % 2 == 0 else -1
            q = (p[0] + s * 40, p[1] - 68)
            d = (q[0] - p[0], q[1] - p[1])
            a, b = (p[0] - .3 * d[0], p[1] - .3 * d[1]), (q[0] + .3 * d[0], q[1] + .3 * d[1])
            f.path(f"M{n1(a[0])} {n1(a[1])}Q{n1((p[0] + q[0]) / 2 + s * 8)} {n1((p[1] + q[1]) / 2 + 6)} {n1(b[0])} {n1(b[1])}", "l", ' style="stroke-width:2.8"')
            f.dot(*p, "a", 5)
            m = ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
            f.text(m[0] + 25, m[1] + (14 if i % 2 == 0 else -6), f"_g_{up[n - 2 - i]}", "start", 19); f.text(m[0] - 20, m[1] + 6, str(w), "end", 24)
            p = q
        if n == 3:                       # the curve F2 = 0 crosses the last line of this arm
            f.path(f"M{n1(p[0] - 56)} {n1(p[1] + 2)}C{n1(p[0] - 16)} {n1(p[1] + 16)} {n1(p[0] + 16)} {n1(p[1] + 16)} {n1(p[0] + 56)} {n1(p[1] - 8)}", "l", ' stroke-dasharray="6 5"')
            f.text(p[0] + 60, p[1] - 14, "_F_₂ = 0", "middle", 19); f.text(p[0] - 64, p[1] + 8, "1", "end", 24)
        y = middle(x)
        f.line(x, y + 24, x, 334, "h")
        f.dot(x, 346, {2: "c", 3: "b", 4: "a"}[n], 7)
        f.text(x, 378, {2: "edges, 2", 3: "corners, 3", 4: "faces, 4"}[n], size=19)
