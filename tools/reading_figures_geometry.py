"""Draw the figures of the readings on affine geometry. Positions are computed from the points themselves.

    python3 tools/reading_figures_geometry.py
"""
import math

import drill_figures as df

DEVELOPMENTS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def page(reading):
    """The figures that follow belong to this reading."""
    df.HERE = DEVELOPMENTS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def mix(*pairs):
    """The combination of points with the given weights."""
    return tuple(sum(w * p[i] for w, p in pairs) for i in range(len(pairs[0][1])))


def poly(f, pts, k):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


def label(f, p, s, dx=0, dy=-11, anchor="middle", size=None):
    f.text(p[0] + dx, p[1] + dy, s, anchor, size)


def dashed(f, a, b):
    f.path(f"M{n1(a[0])} {n1(a[1])}L{n1(b[0])} {n1(b[1])}", "h", ' stroke-dasharray="3 4"')


# ---------------------------------------------------------------- when do two flats meet?
page("dev.geo.affine.meet.when-flats-meet")

# A floor and a wall, drawn as two parallelograms through one line.
with Fig("room", 168) as f:
    a, b = (62, 128), (196, 84)                    # the common line
    s = (-46, -18)                                 # half of the floor, to the left and behind
    up = (0, -70)
    add = lambda p, v, t=1: (p[0] + t * v[0], p[1] + t * v[1])
    poly(f, (add(a, s), add(b, s), add(b, s, -1), add(a, s, -1)), "wash")
    poly(f, (a, b, add(b, up), add(a, up)), "wash")
    for p, q in ((add(a, s), add(b, s)), (add(b, s), add(b, s, -1)), (add(b, s, -1), add(a, s, -1)), (add(a, s, -1), add(a, s)), (a, add(a, up)), (add(a, up), add(b, up)), (add(b, up), b)):
        f.line(*p, *q, "h")
    f.line(*a, *b)
    m = mix((.55, a), (.45, b))
    f.dot(*m); label(f, m, "_S_", 5, 19)

# Three sets of states: the two small seas are those of the first and of the second ship.
with Fig("states", 214) as f:
    f.text(84, 14, "first ship", size=13); f.text(190, 14, "second ship", size=13)
    harbour, light = (.28, .62), (.7, .35)
    rows = [("one", 1, 0), ("other", 0, 1), ("both", 1, 1)]
    for i, (s, one, two) in enumerate(rows):
        y = 24 + 64 * i
        f.text(4, y + 31, s, "start", 14)
        for x, fixed, at in ((44, one, harbour), (150, two, light)):
            if fixed:
                f.raw(f'<rect class="h" fill="none" x="{x}" y="{y}" width="80" height="50" rx="8"/>')
                f.dot(x + 80 * at[0], y + 50 * at[1], "a" if x == 44 else "b")
            else:
                f.box(x, y, 80, 50, "wash", 8)

# One line, named from two of its points.
with Fig("names", 118) as f:
    at = lambda t: (30 + 60 * t, 98 - 21 * t)
    f.line(*at(-.4), *at(3.7))
    P, Q, R = at(.5), at(1.7), at(3)
    f.arrow(*P, *Q, -26); f.text(at(1.1)[0] - 8, at(1.1)[1] - 24, "_w_₀")
    for p, s, k in ((P, "_P_", "a"), (Q, "_Q_", "b")):
        f.dot(*p, k); label(f, p, s, 4, 20)
    f.text(R[0] - 6, R[1] + 40, "_P_ + _W_ = _Q_ + _W_", size=14)

# The fourth corner is the midpoint of O + 2v and O + 2w.
with Fig("twice", 176) as f:
    O, v, w = (60, 126), (76, 9), (22, -52)
    at = lambda a, b: (O[0] + a * v[0] + b * w[0], O[1] + a * v[1] + b * w[1])
    f.line(*at(-.2, 0), *at(2.35, 0), "h"); f.line(*at(0, -.2), *at(0, 2.2), "h")
    dashed(f, at(1, 0), at(1, 1)); dashed(f, at(0, 1), at(1, 1))
    f.line(*mix((1.12, at(2, 0)), (-.12, at(0, 2))), *mix((1.12, at(0, 2)), (-.12, at(2, 0))))
    for (a, b), s, dx, dy, k in (((0, 0), "_O_", -8, 19, "a"), ((1, 0), "_O_ + _v_", 2, 20, "b"), ((0, 1), "_O_ + _w_", -9, 2, "b"), ((2, 0), "_O_ + 2_v_", -16, 20, "a"), ((0, 2), "_O_ + 2_w_", 12, 0, "a"), ((1, 1), "_O_ + _v_ + _w_", 10, -4, "c")):
        f.dot(*at(a, b), k)
        label(f, at(a, b), s, dx, dy, "start" if (a, b) in ((0, 2), (1, 1)) else "end" if (a, b) == (0, 1) else "middle", 13)

# Two ways to a common point.
with Fig("chain", 158) as f:
    P, Q, R = (46, 30), (92, 132), (196, 62)
    ext = lambda a, b, t: mix((1 - t, a), (t, b))
    f.line(*ext(P, R, -.2), *ext(P, R, 1.32), "h"); f.line(*ext(Q, R, -.2), *ext(Q, R, 1.4), "h")
    f.arrow(*P, *R); f.arrow(*Q, *R); f.arrow(*P, *Q)
    f.dot(*P); f.dot(*Q, "b"); f.dot(*R, "c")
    label(f, P, "_P_", -4, -11); label(f, Q, "_Q_", 0, 19)
    label(f, mix((.5, P), (.5, R)), "_u_", 4, -9); label(f, mix((.5, Q), (.5, R)), "_w_", 8, 17); label(f, mix((.5, P), (.5, Q)), "_Q_ − _P_", -8, 6, "end")

# Remainder 3 modulo 4, and the remainders 1 and 2 modulo 6.
with Fig("remainders", 132) as f:
    at = lambda n: 52 + 13 * n
    hit = [n for n in range(16) if n % 4 == 3 and n % 6 == 1]
    assert hit == [7] and not [n for n in range(200) if n % 4 == 3 and n % 6 == 2]
    f.box(at(7) - 8, 26, 16, 60, "wash", 8)
    for i, (m, r, k) in enumerate(((4, 3, "a"), (6, 1, "b"), (6, 2, "c"))):
        y = 38 + 36 * i
        f.line(at(0), y, at(15), y, "h")
        f.text(4, y + 4, f"{r} + {m}_Z_".replace("_Z_", "ℤ"), "start", 13)
        for n in range(16):
            if n % m == r:
                f.dot(at(n), y, k)
    f.text(at(7), 18, "7")

# Time as height above the chart.
with Fig("tracks", 216) as f:
    at = lambda x, y, t: (14 + 22 * x + 17 * y, 196 - 9 * y - 24 * t)
    corner = [at(0, 0, 0), at(6.4, 0, 0), at(6.4, 5.2, 0), at(0, 5.2, 0)]
    poly(f, corner, "wash")
    f.line(*at(0, 0, 0), *at(4.7, 4.7, 0), "h"); f.line(*at(6, 0, 0), *at(3.4, 5.2, 0), "h")
    f.line(*at(0, 0, 0), *at(4.7, 4.7, 4.7)); f.line(*at(6, 0, 0), *at(3.4, 5.2, 2.6))
    dashed(f, at(4, 4, 0), at(4, 4, 4))
    f.dot(*at(4, 4, 0), "c", 3.6)
    for t in range(5):
        f.dot(*at(t, t, t), "a", 3.6)
    for t in range(3):
        f.dot(*at(6 - t, 2 * t, t), "b", 3.6)
    label(f, at(4, 4, 4), "4 hours", -9, 0, "end", 13); label(f, at(4, 4, 2), "2 hours", 9, 5, "start", 13)
    label(f, at(4, 4, 0), "(4, 4)", 9, 15, "start", 13)

# Two parallel lines at the height 1, and what their planes through 0 share.
with Fig("lift", 178) as f:
    d = (50, -16)
    O, A, B = (122, 150), (64, 62), (182, 58)
    go = lambda p, t: (p[0] + t * d[0], p[1] + t * d[1])
    for p in (A, B):
        poly(f, (go(O, -1), go(O, 1), go(p, 1), go(p, -1)), "wash")
        f.line(*go(p, -1), *go(p, 1)); f.line(*go(O, -1), *go(p, -1), "h"); f.line(*go(O, 1), *go(p, 1), "h")
    f.path(f"M{n1(go(O, -1)[0])} {n1(go(O, -1)[1])}L{n1(go(O, 1)[0])} {n1(go(O, 1)[1])}", "x")
    f.dot(*O); label(f, O, "0", 6, 20)
    label(f, go(B, 1), "height 1", 8, -10, "end", 13); label(f, go(O, 1), "height 0", 8, 8, "start", 13)

# A new equation cuts, says nothing new, or contradicts.
with Fig("three", 116) as f:
    for i, s in enumerate(("one less", "the same", "none")):
        x = 6 + 86 * i
        sheet = [(x, 74), (x + 52, 74), (x + 72, 46), (x + 20, 46)]
        poly(f, sheet, "wash"); poly(f, sheet, "h")
        if i == 0:
            m = (x + 36, 60)
            f.line(m[0] - 14, m[1] - 48, *m); dashed(f, m, (m[0] + 4.1, 74)); f.line(m[0] + 4.1, 74, m[0] + 9, 91); f.dot(*m, "a", 4)
        else:
            y = 60 if i == 1 else 26
            f.line(x + 12, y + 4, x + 62, y - 6)
        f.text(x + 36, 110, s, size=13)
    f.text(18, 20, "_F_"); f.text(10, 92, "_H_")


# ---------------------------------------------------------------- how much of a map must one know?
page("dev.geo.affine.determined.three-points")
TAU = 2 * math.pi


def turned(p, c, angle, r=1):
    """p, turned about c on the page and moved to r times its distance."""
    x, y = p[0] - c[0], p[1] - c[1]
    return (c[0] + r * (x * math.cos(angle) - y * math.sin(angle)), c[1] + r * (x * math.sin(angle) + y * math.cos(angle)))


# The photograph and the plan. The coin is missing in the plan: this is the question.
photo = lambda x, y: (2 + x + y / 2, 1 + x / 2 + y)
with Fig("photo", 132) as f:
    left = lambda p: (2 + 11.5 * p[0], 116 - 11.5 * p[1])
    right = lambda p: (158 + 14 * p[0], 98 - 14 * p[1])
    corners = [(0, 0), (6, 0), (6, 4), (0, 4)]
    poly(f, [left(photo(*p)) for p in corners], "wash"); poly(f, [left(photo(*p)) for p in corners], "h")
    poly(f, [right(p) for p in corners], "wash"); poly(f, [right(p) for p in corners], "h")
    for p, s, l, r in (((0, 0), "_A_", (-4, 17), (-6, 17)), ((6, 0), "_B_", (10, 14), (6, 17)), ((0, 4), "_C_", (-9, -6), (-4, -9))):
        f.dot(*left(photo(*p))); label(f, left(photo(*p)), s + "′", *l)
        f.dot(*right(p)); label(f, right(p), s, *r)
    f.dot(*left(photo(2, 2)), "b"); label(f, right((3, 2)), "?", 0, 6, size=20)

# Parallel rays keep a middle, rays from one point do not.
with Fig("rays", 162) as f:
    y = 136
    for x0, near in ((0, False), (134, True)):
        a, b = (x0 + 46, 42), (x0 + 88, 80)
        m, eye = mix((.5, a), (.5, b)), (x0 + 60, 6)
        down = (lambda p: (eye[0] + (p[0] - eye[0]) * (y - eye[1]) / (p[1] - eye[1]), y)) if near else (lambda p: (p[0] - .3 * (y - p[1]), y))
        ims = [down(p) for p in (a, m, b)]
        for p, q in zip((a, m, b), ims):
            f.line(*(eye if near else mix((1.35, p), (-.35, q))), *q, "h")
        f.line(*a, *b); f.line(ims[0][0], y, ims[2][0], y)
        for q, k in zip((a, m, b, *ims), "acaaca"):
            f.dot(*q, k, 4)
        if near:
            f.dot(*eye, "b", 3.6)
        f.text(x0 + 54, 158, "from nearby" if near else "from far away", size=13)

# The fourth corner of a rectangle from far away and from nearby.
with Fig("fourth", 128) as f:
    A, B, C = (22, 92), (84, 64), (44, 40)
    D = mix((1, B), (1, C), (-1, A))
    poly(f, (A, B, D, C), "wash"); poly(f, (A, B, D, C), "h")
    for p, k in ((A, "a"), (B, "a"), (C, "a"), (D, "c")):
        f.dot(*p, k)
    A, B, C, E = (150, 92), (244, 92), (176, 40), (218, 40)
    G = mix((1, B), (1, C), (-1, A))
    poly(f, (A, B, E, C), "wash"); poly(f, (A, B, E, C), "h")
    for p, k in ((A, "a"), (B, "a"), (C, "a"), (E, "c")):
        f.dot(*p, k)
    f.text(60, 120, "from far away", size=13); f.text(197, 120, "from nearby", size=13)

# A triangle with equal sides, flipped about one of its lines, and another triangle.
with Fig("nicest", 132) as f:
    nice = [(66 + 58 * math.sin(TAU * i / 3), 70 - 58 * math.cos(TAU * i / 3)) for i in range(3)]
    other = [(170, 22), (246, 84), (152, 100)]
    for T in (nice, other):
        poly(f, T, "wash"); poly(f, T, "h")
        for i in range(3):
            f.line(*T[i], *mix((.5, T[i - 1]), (.5, T[i - 2])), "l" if i else "h")
        f.line(*T[0], *mix((.5, T[1]), (.5, T[2])))
        f.dot(*mix(*((1 / 3, p) for p in T)), "c")
    f.arrow(66 - 17, 118, 66 + 17, 118, 16, cut=(0, 0)); f.arrow(112, 48, 150, 48, -12, cut=(2, 2))

# Two torsors: points under shifts, ordered triangles under affine maps.
with Fig("torsor", 124) as f:
    P, Q = (24, 86), (88, 42)
    f.arrow(*P, *Q); f.dot(*P); f.dot(*Q)
    S = [(138, 92), (172, 88), (148, 58)]; T = [(206, 30), (246, 52), (196, 66)]
    for tri in (S, T):
        poly(f, tri, "wash"); poly(f, tri, "h")
        for p, k in zip(tri, "abc"):
            f.dot(*p, k, 4)
    f.arrow(162, 66, 200, 42, -8, cut=(4, 4))
    f.text(56, 116, "one shift", size=13); f.text(192, 116, "one affine map", size=13)

# A quarter turn of a small flag, about C; and the same turn about O followed by a shift.
with Fig("quarter", 170) as f:
    C, O = (74, 112), (150, 128)
    flag = [(O[0], O[1]), (O[0], O[1] - 34), (O[0] + 20, O[1] - 26), (O[0], O[1] - 18)]
    q = -TAU / 4
    mid = [turned(p, O, q) for p in flag]; end = [turned(p, C, q) for p in flag]
    shift = (end[0][0] - O[0], end[0][1] - O[1])
    assert all(abs(m[0] + shift[0] - e[0]) + abs(m[1] + shift[1] - e[1]) < 1e-6 for m, e in zip(mid, end))
    for fl, k in ((flag, "l"), (mid, "h"), (end, "l")):
        f.line(*fl[0], *fl[1], k); f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in fl[1:]), "wash"); f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in fl[1:]), k, ' fill="none"')
    R = math.hypot(O[0] - C[0], O[1] - C[1]); a0 = math.atan2(O[1] - C[1], O[0] - C[0])
    f.path("M" + "L".join(f"{n1(C[0] + R * math.cos(a0 + q * i / 20))} {n1(C[1] + R * math.sin(a0 + q * i / 20))}" for i in range(21)), "h", ' stroke-dasharray="3 4" fill="none"')
    f.arrow(*O, *end[0], 0)
    f.dot(*C, "b"); f.dot(*O); f.dot(*end[0], "c")
    label(f, C, "_C_", -10, 14); label(f, O, "_O_", 8, 17); label(f, end[0], "_f_(_O_)", 8, -8, "start")

# The plan on the floor. The point that stays solves P = f(P).
with Fig("plan", 172) as f:
    w, h = 6, 4
    hall = lambda p: (8 + 40 * p[0], 166 - 40 * p[1])
    ang, r = math.radians(200), .36
    lin = lambda v: (r * (v[0] * math.cos(ang) - v[1] * math.sin(ang)), r * (v[0] * math.sin(ang) + v[1] * math.cos(ang)))
    o = (4.4, 2.7)
    put = lambda p: tuple(o[i] + lin(p)[i] for i in (0, 1))
    corners = [(0, 0), (w, 0), (w, h), (0, h)]
    assert all(0 < put(p)[0] < w and 0 < put(p)[1] < h for p in corners)
    P = (0, 0)
    for _ in range(80):
        P = put(P)
    poly(f, [hall(p) for p in corners], "h"); poly(f, [hall(put(p)) for p in corners], "wash"); poly(f, [hall(put(p)) for p in corners], "l"); 
    room = [(0, 2.6), (2, 2.6), (2, 4)]
    for g in (lambda p: hall(p), lambda p: hall(put(p))):
        f.path("M" + "L".join(f"{n1(g(p)[0])} {n1(g(p)[1])}" for p in room), "h", ' fill="none"')
        f.dot(*g((0, 0)), "b", 3.6)
    f.dot(*hall(P)); label(f, hall(P), "_P_", 9, 15)


# ---------------------------------------------------------------- what can be measured without a ruler?
page("dev.geo.affine.thales.without-a-ruler")


def upright(f, x, ground, height, shadow, tree=False, k="l", wide=1):
    """A stick or a tree with its foot at x, its shadow, and the ray from its top to the tip of the shadow."""
    top = ground - height
    if tree:
        r = height * .27
        f.raw(f'<ellipse class="wash" cx="{n1(x)}" cy="{n1(top + r)}" rx="{n1(r * wide)}" ry="{n1(r)}"/>')
    f.line(x, top, x + shadow, ground, "h")
    f.line(x, ground, x, top, k)
    f.dot(x, top, "a", 3.4)
    f.dot(x + shadow, ground, "b", 3.4)


# The stick and the tree. One pace is 17 wide, the stick 25 high.
with Fig("shadows", 164) as f:
    y, pace, high = 132, 17, 25
    f.line(2, y, 254, y, "h")
    for x, n in ((12, 2), (90, 9)):
        upright(f, x, y, high * n / 2, pace * n, n == 9)
        f.line(x, y, x + pace * n, y)
        for i in range(n + 1):
            f.line(x + pace * i, y, x + pace * i, y + 5, "h")
        f.text(x + pace * n / 2, y + 24, str(n))

# The same scene, pulled upwards.
with Fig("stretch", 172) as f:
    y, pace = 150, 8
    for x0, high in ((6, 15), (134, 30)):
        f.line(x0 - 4, y, x0 + 118, y, "h")
        for x, n in ((x0 + 2, 2), (x0 + 38, 9)):
            upright(f, x, y, high * n / 2, pace * n, n == 9, wide=15 / high)
            f.line(x, y, x + pace * n, y)
            f.text(x + pace * n / 2, y + 18, str(n), size=13)

# Two ways from the foot to the tip.
with Fig("ways", 136) as f:
    foot, top, tip = (62, 108), (62, 22), (196, 108)
    f.arrow(*foot, *top); f.arrow(*foot, *tip); f.arrow(*top, *tip, k="h")
    f.dot(*foot); f.dot(*top); f.dot(*tip, "b")
    label(f, mix((.5, foot), (.5, top)), "_u_", -14, 5); label(f, mix((.5, foot), (.5, tip)), "_s_", 0, 22); label(f, mix((.5, top), (.5, tip)), "_s_ − _u_", 26, -6)

# Three parallels across two lines, and the line that is left if one looks along them.
with Fig("forget", 168) as f:
    ys = (132, 92, 28)
    one = lambda y: (30 + .22 * (150 - y), y)
    two = lambda y: (164 - .55 * (150 - y), y)
    f.line(*one(150), *one(8)); f.line(*two(150), *two(8)); f.line(228, 150, 228, 8)
    for y, s, k in zip(ys, "ABC", "abc"):
        f.line(14, y, 180, y, "h"); dashed(f, (180, y), (222, y))
        f.dot(*one(y), k); f.dot(*two(y), k); f.dot(228, y, k)
        label(f, one(y), f"_{s}_", -11, -7); label(f, two(y), f"_{s}_′", 15, -7)
    f.text(one(150)[0] - 2, 165, "_ℓ_", size=14); f.text(two(150)[0] + 2, 165, "_ℓ_′", size=14)

# The stick in the shadow of the tree.
with Fig("tips", 158) as f:
    y, O = 128, (236, 128)
    t = 3
    A, Ap = (174, y), (174, y - 32)
    h = lambda p: mix((1 - t, O), (t, p))
    B, Bp = h(A), h(Ap)
    f.raw(f'<circle class="wash" cx="{n1(Bp[0])}" cy="{n1(Bp[1] + 26)}" r="26"/>')
    f.line(*mix((1.08, Bp), (-.08, O)), *O, "h"); f.line(B[0] - 16, y, *O, "h")
    f.line(*A, *Ap); f.line(*B, *Bp)
    for p, s, dx, dy, k in ((A, "_A_", 0, 20, "a"), (Ap, "_A_′", 6, -9, "a"), (B, "_B_", 0, 20, "a"), (Bp, "_B_′", 14, -5, "a"), (O, "_O_", 2, 20, "b")):
        f.dot(*p, k); label(f, p, s, dx, dy)

# Two fences with equal ratios.
with Fig("fences", 128) as f:
    at = lambda p: (28 + 50 * p[0], 104 - 76 * p[1])
    f.line(*at((-.3, 0)), *at((2.4, 0)), "h"); f.line(*at((-.3, 1)), *at((4.4, 1)), "h")
    for i, k in enumerate("abc"):
        p, q = at((i, 0)), at((2 * i, 1))
        f.line(*p, *q); f.dot(*p, k); f.dot(*q, k)

# One rope in two units.
with Fig("units", 92) as f:
    x, w, y = 22, 212, 46
    f.path(f"M{x} {y}L{x + w} {y}", "l")
    for n, s in ((4, -1), (3, 1)):
        for i in range(n):
            f.arrow(x + w * i / n, y + 17 * s, x + w * (i + 1) / n, y + 17 * s, 0, "l" if i == 0 else "h", cut=(1, 1))
            f.text(x + w * (i + .5) / n, y + (17 * s) + (-8 if s < 0 else 19), str(i + 1), size=13)


# ---------------------------------------------------------------- when do three lines meet?
page("dev.geo.affine.ceva.masses-and-water")


def weights(T, *m):
    """The balance point of the masses m in the corners of T."""
    return mix(*((w / sum(m), p) for w, p in zip(m, T)))


def corners(f, T, at=((0, -10), (-12, 14), (12, 14)), names=("_A_", "_B_", "_C_")):
    for p, s, d in zip(T, names, at):
        f.dot(*p); label(f, p, s, *d)


BIG = [(152, 22), (18, 176), (238, 176)]
DEF = [weights(BIG, *m) for m in ((0, 2, 1), (1, 0, 2), (2, 1, 0))]
PQT = [weights(BIG, *m) for m in ((1, 4, 2), (2, 1, 4), (4, 2, 1))]
SIDE = ((0, 20), (16, 0), (-13, 0))

# The three lines that just miss each other.
with Fig("miss", 204) as f:
    poly(f, PQT, "wash"); poly(f, BIG, "h")
    for p, q in zip(BIG, DEF):
        f.line(*p, *q)
    corners(f, BIG)
    for p, s, d in zip(DEF, "DEF", SIDE):
        f.dot(*p, "b"); label(f, p, f"_{s}_", *d)

# Two masses are put together, then the third.
with Fig("together", 204) as f:
    D, S = DEF[0], weights(BIG, 2, 2, 1)
    poly(f, BIG, "h"); f.line(*BIG[0], *D)
    for p, m, d, s in zip(BIG, (2, 2, 1), ((0, -14), (-2, 26), (2, 24)), ("_a_", "2", "1")):
        f.dot(*p, "a", 4 + 1.6 * m); label(f, p, s, *d)
    f.dot(*D, "b", 8); label(f, D, "3", 0, 26); label(f, D, "_D_", 16, -7); f.dot(*S, "c")

# Three masses with the sum 0.
with Fig("parallel", 190) as f:
    T = [(122, 92), (66, 146), (196, 126)]
    D = weights(T, 0, 1, 1); E = mix((2, T[0]), (-1, T[2])); F = mix((2, T[0]), (-1, T[1]))
    poly(f, T, "wash"); poly(f, T, "h")
    dashed(f, T[0], E); dashed(f, T[0], F)
    for p, q in zip(T, (D, E, F)):
        a, b = (mix((1.25, p), (-.25, q)), mix((1.25, q), (-.25, p))) if p is not T[0] else (mix((1.9, p), (-.9, q)), mix((1.9, q), (-.9, p)))
        f.line(*a, *b)
    corners(f, T, ((-13, 0), (-12, 14), (13, 12)))
    for p, s, d in zip((D, E, F), "DEF", ((13, 14), (-12, -4), (13, 2))):
        f.dot(*p, "b"); label(f, p, f"_{s}_", *d)

# The three triangles of two sevenths and the one in the middle.
with Fig("sevenths", 204) as f:
    P, Q, T = PQT
    A, B, C = BIG
    for t in ((A, B, P), (B, C, Q), (C, A, T)):
        poly(f, t, "l")
    poly(f, PQT, "wash"); poly(f, PQT, "l")
    corners(f, BIG)
    for p, s, d in zip(PQT, "PQT", ((-2, 19), (13, 6), (-12, -4))):
        f.dot(*p, "b"); label(f, p, f"_{s}_", *d)
    for t in ((A, B, P), (B, C, Q), (C, A, T)):
        label(f, weights(t, 1, 1, 1), "2", 0, 5, size=14)
    label(f, weights(PQT, 1, 1, 1), "1", 0, 5, size=14)

# A triangle dipped into water. The heights of the corners decide where the sides cut the surface.
with Fig("water", 172) as f:
    y = 78
    T = [(92, 22), (24, 156), (136, 112)]
    h = [y - p[1] for p in T]
    cut = lambda i, j: mix((h[j] / (h[j] - h[i]), T[i]), (-h[i] / (h[j] - h[i]), T[j]))
    D, E, F = cut(1, 2), cut(2, 0), cut(0, 1)
    f.path(f"M0 {y}H256V172H0Z", "wash"); f.line(0, y, 256, y)
    poly(f, T, "l"); dashed(f, T[2], D)
    for p in T:
        dashed(f, p, (p[0], y))
    corners(f, T, ((0, -9), (-13, 6), (12, 14)))
    for p, s, d in zip((D, E, F), "DEF", ((6, -10), (12, -9), (-13, -8))):
        f.dot(*p, "b"); label(f, p, f"_{s}_", *d)

# Two planes across three edges from O.
with Fig("lift", 190) as f:
    O = (128, 12)
    ends = [(38, 168), (120, 184), (214, 150)]
    first = [mix((1 - t, O), (t, e)) for t, e in zip((.62, .42, .66), ends)]
    second = [mix((1 - t, O), (t, e)) for t, e in zip((.8, .92, .84), ends)]
    for e in ends:
        f.line(*O, *e, "h")
    poly(f, second, "wash"); poly(f, first, "wash"); poly(f, second, "l"); poly(f, first, "l")
    f.dot(*O, "b"); label(f, O, "_O_", 14, 6)
    for t, s in ((first, ""), (second, "′")):
        for p, n, d in zip(t, ("_A_", "_B_", "_C_"), ((-14, 0), (14, 16 if s else -9), (18, 0))):
            f.dot(*p, "a", 3.6); label(f, p, n + s + ("₁" if n == "_C_" else ""), d[0], d[1] + 4)


# ---------------------------------------------------------------- where do the numbers of a plane come from?
page("dev.geo.affine.coordinates.nine-players")


def through(f, p, q, before=.18, after=.18, k="h"):
    f.line(*mix((1 + before, p), (-before, q)), *mix((1 + after, q), (-after, p)), k)


# The fourth corner of a parallelogram.
with Fig("corner", 134) as f:
    A, B, D = (56, 104), (160, 104), (86, 36)
    E = mix((1, B), (1, D), (-1, A))
    through(f, A, B, .3, .3); through(f, D, E, .3, .3); through(f, A, D, .3, .3); through(f, B, E, .3, .3)
    f.arrow(*A, *B); f.arrow(*D, *E)
    for p, s, d, k in ((A, "_A_", (-6, 20), "a"), (B, "_B_", (10, 20), "a"), (D, "_D_", (-13, -7), "a"), (E, "_E_", (14, -7), "c")):
        f.dot(*p, k); label(f, p, s, *d)

# The two figures of Desargues: three parallels, and three lines through a point.
with Fig("prism", 178) as f:
    ys, T = (34, 76, 118), [(14, 34), (36, 76), (10, 118)]
    U = [(p[0] + 66, p[1]) for p in T]
    for y in ys:
        f.line(2, y, 112, y, "h")
    O = (134, 146)
    V = [(158, 82), (188, 100), (180, 134)]
    W = [mix((1 - 1.8, O), (1.8, p)) for p in V]
    for p in W:
        f.line(*O, *mix((-.12, O), (1.12, p)), "h")
    f.dot(*O, "b"); label(f, O, "_O_", -4, 19)
    for S, S2 in ((T, U), (V, W)):
        for R, m in ((S, ""), (S2, "′")):
            f.line(*R[0], *R[1]); f.line(*R[0], *R[2])
            dashed(f, R[1], R[2])
            for p in R:
                f.dot(*p, "a", 3.6)
    f.text(56, 170, "parallel lines", size=13); f.text(192, 170, "lines through _O_", size=13)

# The nine players on the four evenings. Players with the same mark share a table.
with Fig("grid", 236) as f:
    names = "ABCDEFGHI"
    rules = (("Monday", lambda x, y: y), ("Tuesday", lambda x, y: x), ("Wednesday", lambda x, y: (y - x) % 3), ("Thursday", lambda x, y: (y - 2 * x) % 3))
    tables = {"Monday": "ABC DEF GHI", "Tuesday": "ADG BEH CFI", "Wednesday": "AEI BFG CDH", "Thursday": "AFH BDI CEG"}
    for i, (day, rule) in enumerate(rules):
        x0, y0 = 30 + 128 * (i % 2), 78 + 118 * (i // 2)
        got = {}
        for n, s in enumerate(names):
            x, y = n % 3, n // 3
            got.setdefault(rule(x, y), []).append(s)
            f.dot(x0 + 32 * x, y0 - 30 * y, "abc"[rule(x, y)], 5)
            f.text(x0 + 32 * x + 13, y0 - 30 * y + 5, f"_{s}_", size=13)
        assert sorted("".join(t) for t in got.values()) == sorted(tables[day].split())
        f.text(x0 + 32, y0 + 26, day, size=13)

# The figure of Pappus.
with Fig("pappus", 178) as f:
    O, u, v = (18, 128), (1, -.02), (.8, -.6)
    at = lambda w, t: (O[0] + t * w[0], O[1] + t * w[1])
    a, h, k, c1 = 74, 1.55, 1.75, 62
    A, B, C = at(u, a), at(u, a * h), at(u, a * h * k)
    C1, B1, A1 = at(v, c1), at(v, c1 * k), at(v, c1 * k * h)
    f.line(*O, 250, O[1] - .02 * 232, "h"); f.line(*O, *at(v, c1 * k * h * 1.1), "h")
    f.line(*A, *B1); f.line(*B, *A1); f.line(*B, *C1); f.line(*C, *B1)
    dashed(f, A, C1); dashed(f, C, A1)
    f.dot(*O, "b"); label(f, O, "_O_", -4, 20)
    for p, s in ((A, "_A_"), (B, "_B_"), (C, "_C_")):
        f.dot(*p); label(f, p, s, 0, 20)
    for p, s in ((A1, "_A_′"), (B1, "_B_′"), (C1, "_C_′")):
        f.dot(*p); label(f, p, s, -12, -7)


# ---------------------------------------------------------------- must a map that keeps straight lines be linear?
page("dev.geo.affine.lines.where-did-it-go")
R2 = math.sqrt(2)

# Three points before and after, and the point that is looked for.
with Fig("found", 150) as f:
    A, B, C = (26, 112), (70, 112), (26, 68)
    A1, B1, C1 = (148, 82), (192, 108), (170, 36)
    f.line(8, 112, 112, 112, "h"); f.line(26, 126, 26, 34, "h")
    through(f, A1, B1, .35, .75); through(f, A1, C1, .5, .5)
    f.dot(*mix((1 - R2, A), (R2, B)), "c")
    for p, s, d in ((A, "_A_", (-9, 17)), (B, "_B_", (-3, 18)), (C, "_C_", (-12, 0)), (A1, "_A_′", (-2, 21)), (B1, "_B_′", (-6, 20)), (C1, "_C_′", (-13, -2))):
        f.dot(*p); label(f, p, s, *d)

# Twice and half, with parallels only.
with Fig("going", 152) as f:
    at = lambda x, y: (38 + 88 * x, 118 - 88 * y)
    f.line(*at(-.25, 0), *at(2.3, 0), "h"); f.line(*at(0, -.15), *at(0, 1.2), "h")
    f.line(*at(-.1, 1), *at(1.3, 1), "h"); f.line(*at(1, -.15), *at(1, 1.2), "h")
    f.line(*at(0, 0), *at(1, 1)); f.line(*at(0, 1), *at(1, 0)); f.line(*at(1, 1), *at(2, 0))
    dashed(f, at(.5, .5), at(.5, 0))
    for (x, y), s, d, k in (((0, 0), "_A_", (-11, 18), "a"), ((1, 0), "_B_", (11, 18), "a"), ((0, 1), "_C_", (-12, -6), "a"), ((1, 1), "_D_", (11, -7), "a"), ((.5, .5), "_M_", (0, -11), "a"), ((2, 0), "2", (0, 20), "c"), ((.5, 0), "½", (0, 20), "c")):
        f.dot(*at(x, y), k); label(f, at(x, y), s, *d)

# One rule for all directions.
with Fig("same", 150) as f:
    A, v, w, x = (34, 108), (76, 6), (40, -52), 1.72
    p = lambda d, t: (A[0] + t * d[0], A[1] + t * d[1])
    f.line(*A, *p(v, 2.2), "h"); f.line(*A, *p(w, 1.95), "h")
    f.line(*p(v, 1), *p(w, 1)); f.line(*p(v, x), *p(w, x))
    for q, s, d in ((A, "_A_", (-13, 4)), (p(v, 1), "_A_ + _v_", (0, 20)), (p(v, x), "_A_ + _xv_", (8, 20)), (p(w, 1), "_A_ + _w_", (-30, -4)), (p(w, x), "_A_ + _xw_", (-34, -4))):
        f.dot(*q); label(f, q, s, *d)

# Numbers a + b√2 between 0 and 1, and their images a - b√2.
with Fig("torn", 150) as f:
    pairs = [(a, b) for b in range(-3, 4) for a in range(-6, 7) if 0 <= a + b * R2 <= 1]
    X = lambda t: 125 + 12.6 * t
    f.line(4, 36, 246, 36, "h"); f.line(4, 112, 246, 112, "h")
    Z = lambda t: 25 + 200 * t
    for a, b in pairs:
        s, t = a + b * R2, a - b * R2
        f.line(Z(s), 36, X(t), 112, "h"); f.dot(Z(s), 36, "a", 3.6); f.dot(X(t), 112, "b", 3.6)
    f.text(Z(0), 22, "0", size=13); f.text(Z(1), 22, "1", size=13)
    for t in (-9, 0, 9):
        f.text(X(t), 134, str(t).replace("-", "−"), size=13); f.line(X(t), 116, X(t), 120, "h")

# The point R is caught by a line that meets the two others in different points.
with Fig("caught", 180) as f:
    P, Q, R, S, T = (150, 96), (170, 36), (60, 36), (100, 96), (400 / 3, 146)
    f.line(4, 96, 246, 96); f.line(4, 36, 246, 36, "h")
    f.line(*mix((1.3, Q), (-.3, P)), *mix((-1.2, Q), (2.2, P)))
    f.line(*mix((1.3, R), (-.3, S)), *mix((1.2, T), (-.2, S)))
    parallel = (R[0] - 26, R[1] + 78)
    dashed(f, mix((1.25, R), (-.25, parallel)), parallel); dashed(f, mix((1.2, R), (-.2, P)), mix((1.45, P), (-.45, R)))
    f.dot(*S, "b"); f.dot(*T, "b")
    for p, s, d in ((P, "_P_", (15, -8)), (Q, "_Q_", (15, -7)), (R, "_R_", (-17, -8))):
        f.dot(*p); label(f, p, s, *d)
    label(f, (238, 96), "_ℓ_", 0, -8); label(f, (238, 36), "_m_", 0, -8)


# ---------------------------------------------------------------- what is a point at infinity?
page("dev.geo.infinity.height.two-rails")

# Two rails on the glass: the ground point (x, y) is drawn at (x / y, 1 / y) below the horizon.
with Fig("glass", 158) as f:
    H = (125, 30)
    at = lambda x, y: (H[0] + 88 * x / y, H[1] + 112 / y)
    f.line(4, H[1], 246, H[1], "h")
    for y in (1, 2, 3, 4, 5, 6, 7, 8):
        f.line(*at(-1.25, y), *at(1.25, y))
    for x in (-1, 1):
        f.line(*at(x, .94), *H)
    f.dot(*H, "b")

# From the side: the eye, the ground and lines through the eye.
with Fig("side", 132) as f:
    O, g = (40, 34), 96
    f.line(4, g, 246, g)
    for y in (24, 72, 160):
        f.line(*O, O[0] + y, g, "h"); f.dot(O[0] + y, g)
    dashed(f, (4, O[1]), (246, O[1]))
    f.dot(*O, "b"); label(f, O, "eye"); f.text(214, 24, "height 0", size=13); f.text(206, 117, "height 1", size=13)

# Monday's tables with their host, and the table of the hosts.
with Fig("host", 168) as f:
    M = (206, 92)
    for i, row in enumerate(("ABC", "DEF", "GHI")):
        y = 40 + 52 * i
        pts = [(26 + 44 * k, y) for k in range(3)]
        f.path(f"M{pts[0][0]} {y}L{pts[2][0]} {y}Q170 {y} {M[0]} {M[1]}", "l")
        for p, s in zip(pts, row):
            f.dot(*p); label(f, p, f"_{s}_")
    f.line(M[0], 14, M[0], 160)
    for y in (24, 58, 126):
        f.dot(M[0], y, "b")
    f.dot(*M, "b"); label(f, M, "_M_", 15, 5)


# ---------------------------------------------------------------- what does a photograph of a plane keep?
page("dev.geo.infinity.cross-ratio.the-car")
post = lambda s: 60 * s / (3 + s)      # millimetres in the picture for the post number s

# The photograph: a straight road, three posts and the car, all from one projective map of the plane.
with Fig("photo", 150) as f:
    foot, end = (18, 128), (244, 34)
    along = lambda x: mix((1 - x / 60, foot), (x / 60, end))
    f.line(4, end[1], 246, end[1], "h")
    f.line(*foot, *end); f.line(120, 146, *end)
    for s, name in ((0, "0"), (1, "15"), (2, "24")):
        p = along(post(s)); tall = 40 * 3 / (3 + s)
        f.line(*p, p[0], p[1] - tall); f.dot(*p, "a", 3.6); label(f, p, name, 2, 18, size=13)
    c = along(40)
    f.dot(*c, "b"); label(f, c, "40", 2, 18, size=13)

# From the side: the lens, the picture and the road, with x = 60 s / (3 + s).
with Fig("two", 168) as f:
    L, g = (16, 24), 146
    # Ground point number s at 30 + 34 s; the picture line is chosen so that rays give the same rule.
    G = lambda s: (46 + 30 * s, g)
    f.line(4, g, 246, g)
    ratio = lambda s: 3 / (3 + s) * .62     # the place on the ray, a projective function of s
    Q = lambda s: mix((1 - ratio(s), L), (ratio(s), G(s)))
    a, b = Q(0), Q(6)
    f.line(*mix((1.12, a), (-.12, b)), *mix((1.35, b), (-.35, a)))
    for s in (0, 1, 2, 6):
        f.line(*L, *G(s), "h")
        f.dot(*G(s), "b" if s == 6 else "a", 3.6); f.dot(*Q(s), "b" if s == 6 else "a", 3.6)
    x = lambda s: math.dist(Q(s), Q(0)) / math.dist(Q(6), Q(0)) * 40
    assert all(abs(x(s) - post(s)) < 1e-9 for s in range(9))
    f.dot(*L, "c"); f.text(30, 16, "lens", "start", 13)
    f.text(226, 164, "road", size=13); f.text(84, 40, "picture", "start", 13)

# The quadrilateral and the four harmonic points.
with Fig("harmonic", 200) as f:
    P, Q, R, A = (10, 172), (138, 172), (100, 172), (112, 22)

    def cross(p, q, r, s):
        """The common point of the lines pq and rs."""
        d = (p[0] - q[0]) * (r[1] - s[1]) - (p[1] - q[1]) * (r[0] - s[0])
        u, v = p[0] * q[1] - p[1] * q[0], r[0] * s[1] - r[1] * s[0]
        return tuple((u * (r[i] - s[i]) - (p[i] - q[i]) * v) / d for i in (0, 1))

    C = mix((.42, A), (.58, R))
    B, D = cross(P, A, Q, C), cross(Q, A, P, C)
    S = cross(P, Q, B, D)
    assert abs((S[0] - Q[0]) / (R[0] - Q[0]) * (R[0] - P[0]) / (S[0] - P[0]) + 1) < 1e-9
    f.line(2, 172, 248, 172)
    for u, v in ((P, A), (P, D), (Q, A), (Q, B)):
        f.line(*u, *v, "h")
    for u, v in ((A, B), (B, C), (C, D), (D, A)):
        f.line(*u, *v)
    dashed(f, A, R); dashed(f, B, S)
    for p, s, d in ((A, "_A_", (12, -4)), (B, "_B_", (-12, -4)), (C, "_C_", (12, 14)), (D, "_D_", (13, -3))):
        f.dot(*p); label(f, p, s, *d)
    for p, s in ((P, "_P_"), (Q, "_Q_"), (R, "_R_"), (S, "_S_")):
        f.dot(*p, "b"); label(f, p, s, 0, 20)


# ---------------------------------------------------------------- how much of a projective map must one know?
page("dev.geo.infinity.frames.boat-in-the-painting")
shot = lambda u, v: (80 * u / (1 + u), (20 * u + 60 * v) / (1 + u))     # the photograph, from the fractions of width and height
assert [shot(*p) for p in ((0, 0), (1, 0), (1, 1), (0, 1), (1 / 3, 1 / 3))][:4] == [(0, 0), (40, 10), (40, 40), (0, 60)] and math.dist(shot(1 / 3, 1 / 3), (20, 20)) < 1e-9


def boat(f, p, k=1):
    x, y = p
    f.path("M" + "L".join(f"{x + k * a:.1f} {y + k * b:.1f}" for a, b in ((-9, 0), (9, 0), (5, 6), (-5, 6))) + "Z", "l")
    f.line(x, y, x, y - 13 * k); f.path(f"M{x:.1f} {y - 13 * k:.1f}L{x + 8 * k:.1f} {y - 3 * k:.1f}H{x:.1f}", "l")


def frame(f, T, names):
    P = [T(*p) for p in ((0, 0), (1, 0), (1, 1), (0, 1))]
    for i in range(4):
        f.line(*P[i], *P[(i + 1) % 4])
    dashed(f, P[0], P[2]); dashed(f, P[1], P[3])
    for p, s, d in zip(P, names, ((-13, 12), (14, 12), (14, -4), (-13, -4))):
        f.dot(*p); label(f, p, s, *d)
    boat(f, T(1 / 3, 1 / 3))


with Fig("photo", 206) as f:
    frame(f, lambda u, v: (62 + 2.9 * shot(u, v)[0], 190 - 2.9 * shot(u, v)[1]), ("_A_′", "_B_′", "_C_′", "_D_′"))
with Fig("front", 160) as f:
    frame(f, lambda u, v: (36 + 178 * u, 140 - 118 * v), ("_A_", "_B_", "_C_", "_D_"))

# The lens and the two planes, seen along their common direction; m and m' are free.
with Fig("lens", 170) as f:
    O, m, n = (28, 146), (math.cos(1.2), -math.sin(1.2)), (math.cos(.12), -math.sin(.12))
    p, q_p = 56, 104
    at = lambda x, y: (O[0] + x * m[0] + y * n[0], O[1] + x * m[1] + y * n[1])
    f.line(*at(-14, q_p), *at(128, q_p)); f.line(*at(p, -18), *at(p, 178))
    f.line(*O, *at(0, q_p), "h"); f.line(*O, *at(p, 0), "h")
    t = 108                                  # the point t of E and its image q / t on E'
    P, Q = at(t, q_p), at(p, p * q_p / t)
    assert abs((P[0] - O[0]) * (Q[1] - O[1]) - (P[1] - O[1]) * (Q[0] - O[0])) < 1e-6
    f.line(*O, *P, "h")
    f.dot(*O, "c"); f.dot(*P); f.dot(*Q, "b")
    label(f, O, "lens", 0, 20, size=13); label(f, at(128, q_p), "_E_", 14, 6); label(f, at(p, 178), "_E_′", 0, 20)


# ---------------------------------------------------------------- what lies between two points, and between many?
page("dev.geo.between.hull.the-dog-is-home")


def river(f, a, b, w=3.2):
    """A straight river: two thin parallel lines."""
    d = math.dist(a, b); n = (-(b[1] - a[1]) / d * w, (b[0] - a[0]) / d * w)
    for s in (1, -1):
        f.line(a[0] + s * n[0], a[1] + s * n[1], b[0] + s * n[0], b[1] + s * n[1], "h")


with Fig("night", 190) as f:
    a, b = (4, 116), (246, 74)
    side = lambda p: (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
    walk = [(30, 158), (58, 60), (24, 44), (92, 24), (78, 140), (44, 128), (104, 182), (116, 64), (140, 30), (132, 132),
            (168, 168), (178, 60), (156, 116), (204, 50), (228, 22), (176, 20), (210, 118), (232, 160), (190, 146), (70, 176)]
    assert len(walk) == 20 and min(abs(side(p)) / math.dist(a, b) for p in walk) > 8
    swims = sum(side(p) * side(q) < 0 for p, q in zip(walk, walk[1:] + walk[:1]))
    assert swims == 8
    river(f, a, b); poly(f, walk, "l")
    for p in walk[1:]:
        f.dot(*p, "a", 2.6)
    f.dot(*walk[0], "b", 4.6); label(f, walk[0], "home", -6, 21, size=13)

with Fig("run", 176) as f:
    at = lambda x, y: (28 + 29 * x, 160 - 22 * y)
    river(f, at(-.8, 3.4), at(7.4, -.7))
    P, Q = at(0, 1), at(6, 6)
    f.line(*P, *Q); f.dot(*P); f.dot(*Q); f.dot(*at(1.5, 2.25), "b")
    label(f, P, "_P_", -12, 4); label(f, Q, "_Q_", 13, 2); label(f, P, "−4", 4, 20, size=13); label(f, Q, "12", 2, -10, size=13); label(f, at(1.5, 2.25), "0", -4, -10, size=13)

with Fig("hull", 170) as f:
    pts = [(34, 120), (70, 40), (150, 22), (222, 70), (206, 140), (110, 154), (100, 88), (140, 74), (160, 118), (82, 118), (184, 92)]
    poly(f, pts[:6], "wash"); poly(f, pts[:6], "l")
    for p in pts:
        f.dot(*p)

with Fig("seven", 206) as f:
    A, B, C = (98, 66), (76, 146), (172, 138)
    through(f, B, C, .95, .95); through(f, C, A, .8, 1.05); through(f, A, B, .85, .8)
    for p, s, d in ((A, "_A_", (-13, 4)), (B, "_B_", (-10, -8)), (C, "_C_", (6, -11))):
        f.dot(*p); label(f, p, s, *d)
    for w, s in (((1 / 3, 1 / 3, 1 / 3), "+++"), ((-.75, .87, .88), "−++"), ((.75, -.6, .85), "+−+"), ((.85, .75, -.6), "++−"), ((1.62, -.3, -.32), "+−−"), ((-.3, 1.65, -.35), "−+−"), ((-.3, -.3, 1.6), "−−+")):
        assert abs(sum(w) - 1) < 1e-9 and "".join("+" if x > 0 else "−" for x in w) == s
        f.text(*mix(*zip(w, (A, B, C))), " ".join(s), size=19)


# ---------------------------------------------------------------- when does a wall fit between two sets?
page("dev.geo.between.wall.sea-and-garden")
def coast(f, c=None):
    O, k = (20, 126), 26
    at = lambda x, y: (O[0] + k * x, O[1] - k * y)
    X = [.24 + i * .05 for i in range(200) if .24 + i * .05 < 8.7]
    curve = [at(x, 1 / x) for x in X]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in curve + [at(X[-1], 4.2), at(X[0], 4.2)]) + "Z", "wash")
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in curve), "l")
    f.raw(f'<path class="wash" d="M4 {O[1]}H246V162H4Z"/>'); f.line(4, O[1], 246, O[1])
    if c:
        f.line(4, O[1] - k * c, 246, O[1] - k * c, "h"); f.dot(*at(1 / c, c), "b", 3.6)
    f.text(160, 60, "garden", size=13); f.text(110, 148, "sea", size=13)


with Fig("coast", 168) as f:
    coast(f)
with Fig("east", 168) as f:
    coast(f, .32)

with Fig("triangle", 176) as f:
    P, Q, D, E, r, s, t = (22, 146), (228, 132), (170, 24), (84, 30), .47, .5, .46
    R, F, G = mix((1 - r, P), (r, Q)), mix((1 - s, P), (s, D)), mix((1 - t, Q), (t, E))
    a, b = (1 - r) * (1 - t), r * (1 - s); N = a + b
    Z = mix((a / N, F), (b / N, G))
    assert math.dist(Z, mix(((1 - s) * (1 - t) / N, R), (a * s / N, D), (b * t / N, E))) < 1e-9
    poly(f, (R, D, E), "wash"); f.line(*P, *Q); f.line(*P, *D, "h"); f.line(*Q, *E, "h"); f.line(*F, *G)
    for p, n, d, k in ((P, "_P_", (-4, 20), "a"), (Q, "_Q_", (4, 20), "a"), (R, "_R_", (0, 21), "c"), (D, "_D_", (13, 0), "c"), (E, "_E_", (-13, 0), "c"), (F, "_F_", (-10, -8), "b"), (G, "_G_", (11, -7), "b"), (Z, "_Z_", (0, 19), "b")):
        f.dot(*p, k); label(f, p, n, *d)

with Fig("nearest", 170) as f:
    O, K = (34, 142), [(118, 126), (92, 66), (128, 22), (204, 30), (222, 84), (188, 132)]
    u, v = K[0], K[1]; d = (v[0] - u[0], v[1] - u[1]); w = ((O[0] - u[0]) * d[0] + (O[1] - u[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2)
    p = mix((1 - w, u), (w, v)); assert 0 < w < 1
    poly(f, K, "wash"); poly(f, K, "l"); through(f, u, v, .5, 1.05); f.line(*O, *p)
    e = ((O[0] - p[0]) / math.dist(O, p) * 8, (O[1] - p[1]) / math.dist(O, p) * 8); g = (d[0] / math.hypot(*d) * 8, d[1] / math.hypot(*d) * 8)
    f.path(f"M{n1(p[0] + e[0])} {n1(p[1] + e[1])}L{n1(p[0] + e[0] + g[0])} {n1(p[1] + e[1] + g[1])}L{n1(p[0] + g[0])} {n1(p[1] + g[1])}", "l")
    f.dot(*O, "c"); f.dot(*p, "b"); label(f, O, "0", -10, 8); label(f, p, "_p_", 13, 4); f.text(162, 84, "_M_")


# ---------------------------------------------------------------- which maps keep distances?
page("dev.geo.motions.isometry.seven-trees")


def reflect(p, a, b):
    """The image of p in the mirror between a and b."""
    n = (b[0] - a[0], b[1] - a[1]); m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
    k = 2 * (n[0] * (p[0] - m[0]) + n[1] * (p[1] - m[1])) / (n[0] ** 2 + n[1] ** 2)
    return (p[0] - k * n[0], p[1] - k * n[1])


with Fig("plan", 176) as f:
    trees = [(70, 60), (176, 38), (214, 104), (150, 150), (52, 138), (118, 98), (24, 88)]
    for i in range(7):
        for j in range(i):
            f.line(*trees[i], *trees[j], "h")
    for i, p in enumerate(trees):
        f.dot(*p, "a", 3.6)
        d = ((-4, -11), (4, -11), (13, 2), (6, 18), (-4, 18), (12, 16), (-12, 2))[i]
        f.text(p[0] + d[0], p[1] + d[1] + 4, str(i + 1), size=13)

with Fig("king", 150) as f:
    O, k = (125, 122), 46
    for x in range(-2, 3):
        f.line(O[0] + k * x, 16, O[0] + k * x, 136, "h")
    for y in range(0, 3):
        f.line(18, O[1] - k * y, 232, O[1] - k * y, "h")
    f.path(f"M{O[0] - 100} {O[1] - 100}L{O[0]} {O[1]}L{O[0] + 100} {O[1] - 100}", "l")
    for x, y in ((-1, 1), (0, 0), (1, 1)):
        f.dot(O[0] + k * x, O[1] - k * y, "a")
    for x, y in ((0, 1), (0, 2)):
        f.dot(O[0] + k * x, O[1] - k * y, "c")

with Fig("mirrors", 206) as f:
    P, c, w = [(24, 128), (74, 146), (30, 70)], (178, 118), math.radians(70)
    turn = lambda x, y: (c[0] + math.cos(w) * x - math.sin(w) * y, c[1] + math.sin(w) * x + math.cos(w) * y)
    Q = [turn(-(p[0] - P[0][0]), p[1] - P[0][1]) for p in P]
    now = P; poly(f, now, "l")
    for i in range(3):
        m = mix((.5, now[i]), (.5, Q[i])); n = (Q[i][0] - now[i][0], Q[i][1] - now[i][1]); l = math.hypot(*n)
        assert l > 10 and all(abs(math.dist(q, now[i]) - math.dist(q, Q[i])) < 1e-6 for q in Q[:i])
        o = Q[0] if i else m; e = (-n[1] / l, n[0] / l)
        u, v = [(o[0] + k * e[0], o[1] + k * e[1]) for k in (-74, 74)]
        f.line(*u, *v, "h"); t = min(u, v, key=lambda p: p[1]); f.text(t[0] + 6, t[1] + 2, str(i + 1), size=12)
        now = [reflect(p, now[i], Q[i]) for p in now]
        if i < 2:
            dashed(f, now[0], now[1]); dashed(f, now[1], now[2]); dashed(f, now[2], now[0])
    assert all(math.dist(a, b) < 1e-6 for a, b in zip(now, Q))
    poly(f, Q, "wash"); poly(f, Q, "l")
    for i, d, g in ((0, (-10, 14), (-14, 10)), (1, (4, 18), (-15, -4)), (2, (0, -9), (10, -8))):
        f.dot(*P[i], "a"); f.dot(*Q[i], "b")
        f.text(P[i][0] + d[0], P[i][1] + d[1], "P" + "₁₂₃"[i], size=13); f.text(Q[i][0] + g[0], Q[i][1] + g[1], "Q" + "₁₂₃"[i], size=13)

with Fig("pushed", 132) as f:
    k = 13
    for x0, pts in ((14, ((0, 0), (5, 0), (5, 5), (0, 5))), (112, ((0, 0), (5, 0), (8, 4), (3, 4)))):
        q = [(x0 + k * x, 104 - k * y) for x, y in pts]
        poly(f, q, "wash"); poly(f, q, "l")
        for p, n, d in zip(q, "ABCD", ((-3, 16), (3, 16), (5, -8), (-5, -8))):
            f.dot(*p, "a"); label(f, p, f"_{n}_", *d)


# ---------------------------------------------------------------- what if points and equations change places?
page("dev.geo.infinity.duality.off-the-paper")


def cross(a, b, c, d):
    """The common point of the lines ab and cd."""
    p, q = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1])
    t = ((c[0] - a[0]) * q[1] - (c[1] - a[1]) * q[0]) / (p[0] * q[1] - p[1] * q[0])
    return (a[0] + t * p[0], a[1] + t * p[1])


def sheet(f, p, q, kind="l", box=(6, 6, 244, 164)):
    """The part of the line pq on the sheet."""
    ends = []
    d = (q[0] - p[0], q[1] - p[1])
    for i, v in ((0, box[0]), (0, box[2]), (1, box[1]), (1, box[3])):
        if abs(d[i]) > 1e-9:
            t = (v - p[i]) / d[i]; r = (p[0] + t * d[0], p[1] + t * d[1]); j = 1 - i
            if box[j] - 1e-6 <= r[j] <= box[j + 2] + 1e-6:
                ends.append(r)
    f.line(*min(ends), *max(ends), kind)


def border(f):
    f.path("M6 6H244V164H6Z", "h")


far, l0, m0, X = (330, 84), (20, 28), (20, 150), (38, 82)
with Fig("off", 170) as f:
    border(f); sheet(f, l0, far); sheet(f, m0, far); f.dot(*X, "b")
    label(f, X, "_X_", -12, 0); f.text(120, 38, "_l_"); f.text(120, 142, "_m_")

with Fig("paper", 170) as f:
    border(f); sheet(f, l0, far); sheet(f, m0, far)
    on = lambda a, b, x: mix((1 - (x - a[0]) / (b[0] - a[0]), a), ((x - a[0]) / (b[0] - a[0]), b))
    b1, b2, c1, c2 = on(l0, far, 25.1), on(l0, far, 206.5), on(m0, far, 136.5), on(m0, far, 180.3)
    H = cross(b1, c1, b2, c2); ob = on(X, b1, 50.4); oc = cross(H, ob, X, c1); G = cross(ob, b2, oc, c2)
    assert abs((G[0] - X[0]) * (far[1] - X[1]) - (G[1] - X[1]) * (far[0] - X[0])) < 1e-6
    for p, q in ((X, b1), (X, c1), (b1, c1), (b2, c2), (ob, oc), (ob, b2), (oc, c2)):
        sheet(f, p, q, "h")
    sheet(f, X, G)
    for p in (b1, c1, b2, c2, H, ob, oc):
        f.dot(*p, "a", 2.8)
    f.dot(*G, "c"); f.dot(*X, "b"); label(f, X, "_X_", -14, 0)
    f.text(120, 38, "_l_"); f.text(84, 130, "_m_")
    for n, x, y in (("b", 52, 110), ("c", 80, 93), ("a", 78, 64), ("a′", 203, 92), ("o", 104, 154), ("b′", 122, 95), ("c′", 149, 46)):
        f.text(x, y, f"_{n[0]}_" + n[1:], size=13)

L, M, x1, x2, TALL = (26, 62), (224, 108), (72, 190), (156, 10), (6, 6, 244, 194)
with Fig("short", 200) as f:
    f.path("M6 6H244V194H6Z", "h"); sheet(f, x1, x2, box=TALL); f.dot(*L, "b"); f.dot(*M, "b")
    label(f, L, "_L_", 0, -9); label(f, M, "_M_", 0, -9); f.text(162, 34, "_x_")

with Fig("solution", 200) as f:
    B, C = [cross(x1, x2, (0, y), (9, y)) for y in (151, 125.3)]
    A, A2 = cross(B, L, C, M), (92.5, 95.9)
    O = cross(A, A2, (60.1, 0), (60.1, 9)); B2, C2 = cross(O, B, L, A2), cross(O, C, M, A2); P = cross(B2, C2, x1, x2)
    assert abs((M[0] - L[0]) * (P[1] - L[1]) - (M[1] - L[1]) * (P[0] - L[0])) < 1e-6
    f.path("M6 6H244V194H6Z", "h"); sheet(f, x1, x2, box=TALL)
    for ps in ((B, L, A), (C, M, A), (L, A2, B2), (M, A2, C2), (O, A, A2), (O, B, B2), (O, C, C2), (B2, C2, P)):
        ps = sorted(ps, key=lambda t: (round(t[0], 6), round(t[1], 6))); f.line(*ps[0], *ps[-1], "h")
    assert all(math.dist(p, q) < 5 / 6 * math.dist(L, M) for t in ((B, L, A), (C, M, A), (L, A2, B2), (M, A2, C2), (O, A, A2), (O, B, B2), (O, C, C2), (B2, C2, P)) for p in t for q in t)
    f.path(f"M{L[0]} {L[1]}L{M[0]} {M[1]}", "h", ' stroke-dasharray="1 5"')
    for q, n, d in ((B, "B", (6, 18)), (C, "C", (13, 9)), (A, "A", (-12, 3)), (A2, "A′", (3, -9)), (O, "O", (-11, 9)), (B2, "B′", (11, 12)), (C2, "C′", (6, -8)), (L, "L", (0, -9)), (M, "M", (11, -5)), (P, "", (0, 0))):
        f.dot(*q, "b" if n in ("L", "M") else "a" if n else "c", 3.2)
        if n:
            label(f, q, f"_{n[0]}_" + n[1:], *d)

with Fig("desargues", 200) as f:
    O, A, B, C = (60.4, 34.8), (98.8, 162.8), (40.2, 148.2), (149.9, 105.9)
    k = lambda p, q: math.dist(O, q) / math.dist(O, p)
    A2, B2, C2 = [mix((1 - k(p, q), O), (k(p, q), p)) for p, q in ((A, (80.8, 102.6)), (B, (53.3, 74.7)), (C, (119.8, 82)))]
    P, Q, R = cross(B, C, B2, C2), cross(C, A, C2, A2), cross(A, B, A2, B2)
    assert abs((Q[0] - P[0]) * (R[1] - P[1]) - (Q[1] - P[1]) * (R[0] - P[0])) < 1e-6
    poly(f, (A, B, C), "wash"); poly(f, (A2, B2, C2), "wash")
    for ps in ((O, A2, A), (O, B2, B), (O, C2, C), (P, Q, R)):
        ps = sorted(ps, key=lambda t: (round(t[0], 6), round(t[1], 6))); f.line(*ps[0], *ps[-1], "h")
    for ps in ((A, B, R), (A2, B2, R), (B, C, P), (B2, C2, P), (C, A, Q), (C2, A2, Q)):
        ps = sorted(ps); f.line(*ps[0], *ps[-1])
    for q, n, d, c in ((O, "O", (0, -9), "c"), (A, "A", (-3, 19), "a"), (B, "B", (-11, 6), "a"), (C, "C", (7, 18), "a"), (A2, "A′", (-10, 16), "a"), (B2, "B′", (-14, 2), "a"), (C2, "C′", (2, -9), "a"), (P, "P", (12, 2), "b"), (Q, "Q", (12, 2), "b"), (R, "R", (12, 6), "b")):
        f.dot(*q, c, 3.2); label(f, q, f"_{n[0]}_" + n[1:], *d)


# ---------------------------------------------------------------- what does the right angle prove?
page("dev.geo.motions.right-angle.squared-paper")


def corner(f, p, q, r, s=8):
    """The mark of a right angle at p, between the directions of q and r."""
    u, v = [((x[0] - p[0]) * s / math.dist(p, x), (x[1] - p[1]) * s / math.dist(p, x)) for x in (q, r)]
    f.path(f"M{p[0] + u[0]:.1f} {p[1] + u[1]:.1f}L{p[0] + u[0] + v[0]:.1f} {p[1] + u[1] + v[1]:.1f}L{p[0] + v[0]:.1f} {p[1] + v[1]:.1f}", "l")


with Fig("almost", 226) as f:
    at = lambda x, y: (23 + 7 * x, 204 - 7 * y)
    for i in range(0, 31, 5):
        f.line(*at(i, 0), *at(i, 28), "h")
    for i in range(0, 30, 5):
        f.line(*at(0, i), *at(30, i), "h")
    q = [at(0, 0), at(30, 0), at(15, 26)]
    poly(f, q, "wash"); poly(f, q, "l")
    for p in q:
        f.dot(*p, "a", 3.5)
    f.text(128, 221, "30", size=14)

with Fig("four", 196) as f:
    a, b, s = 64, 112, 176
    P = lambda x, y: (40 + x, 10 + y)
    q = [P(a, 0), P(s, a), P(b, s), P(0, b)]
    big = [P(0, 0), P(s, 0), P(s, s), P(0, s)]
    poly(f, big, "l"); poly(f, q, "wash"); poly(f, q, "l")
    for (x, y, n) in ((a / 2, 15, "a"), (a + b / 2, 15, "b"), (s - 9, a / 2 + 6, "a"), (s - 9, a + b / 2, "b"), (s - a / 2, s - 5, "a"), (b / 2, s - 5, "b"), (9, s - a / 2 + 4, "a"), (9, b / 2 + 4, "b")):
        f.text(*P(x, y), f"_{n}_", size=14)
    for i in range(4):
        m = mix((.5, q[i]), (.5, q[(i + 1) % 4])); c = P(s / 2, s / 2)
        f.text(m[0] + .16 * (c[0] - m[0]), m[1] + .16 * (c[1] - m[1]) + 5, "_c_", size=14)

with Fig("height", 142) as f:
    A, B = (18, 116), (238, 116); H = (18 + 220 * .64, 116); C = (H[0], 116 - 220 * .48)
    poly(f, (H, B, C), "wash"); poly(f, (A, B, C), "l"); f.line(*C, *H, "h")
    corner(f, C, A, B); corner(f, H, C, A)
    for p, n, d in ((A, "A", (-3, 18)), (B, "B", (3, 18)), (C, "C", (11, 0)), (H, "H", (0, 18))):
        f.dot(*p, "a", 3.2); label(f, p, f"_{n}_", *d)
    f.text(205, 62, "_a_"); f.text(84, 56, "_b_"); f.text(100, 134, "_c_")

with Fig("nails", 142) as f:
    A, B, M, r = (38, 122), (218, 122), (128, 122), 90
    for t in (38, 80, 128):
        P = (M[0] - r * math.cos(math.radians(t)), M[1] - r * math.sin(math.radians(t)))
        f.line(*A, *P, "l"); f.line(*P, *B, "l"); corner(f, P, A, B); f.dot(*P, "a", 3)
    for p, n, d in ((A, "A", (-13, 6)), (B, "B", (13, 6))):
        f.dot(*p, "b"); label(f, p, f"_{n}_", *d)

with Fig("root", 142) as f:
    A, B, M, r = (28, 118), (228, 118), (128, 118), 100
    F = (78, 118); P = (78, 118 - 50 * 3 ** .5)
    f.path(f"M{A[0]} {A[1]}A{r} {r} 0 0 1 {B[0]} {B[1]}", "h")
    f.line(*A, *B); f.line(*A, *P, "h"); f.line(*P, *B, "h"); f.line(*P, *F, "l"); corner(f, P, A, B); corner(f, F, P, B)
    for p, n, d in ((A, "A", (-3, 18)), (B, "B", (3, 18)), (F, "F", (0, 18)), (P, "P", (-7, -8))):
        f.dot(*p, "a", 3.2); label(f, p, f"_{n}_", *d)
    f.text(53, 134, "1", size=14); f.text(153, 134, "3", size=14); f.text(95, 84, "√3", size=14)


# ---------------------------------------------------------------- what do Pappus and Desargues know about numbers?
page("dev.geo.projective.moulton.half-of-glass")


def glass(f, at, x0, x1, y0, y1):
    """The glass to the right of the axis, and the axis itself."""
    poly(f, [at(0, y0), at(x1, y0), at(x1, y1), at(0, y1)], "wash")
    f.line(*at(0, y0), *at(0, y1), "h")


def bent(f, at, m, b, x0, x1, kind="l"):
    """The line of the glass plane with the slope m and the height b at the axis, from x0 to x1."""
    q = [(x0, b + m * x0), (0, b), (x1, b + (2 * m if m < 0 else m) * x1)]
    f.path("M" + "L".join(f"{u:.1f} {v:.1f}" for u, v in (at(*p) for p in q)), kind)


with Fig("glass", 176) as f:
    at = lambda x, y: (128 + 28 * x, 92 - 22 * y)
    glass(f, at, -4, 4, -3.6, 3.8)
    for m, b, x0, x1 in ((-1, 0, -3.6, 1.7), (-.5, 1.4, -4, 4), (-.3, 2.6, -4, 4), (.6, -1, -4, 4), (0, -2.6, -4, 4)):
        bent(f, at, m, b, x0, x1)

with Fig("bend", 226) as f:
    at = lambda x, y: (202 + 20 * x, 144 - 20 * y)
    glass(f, at, -9, 2.2, -3.6, 6.6)
    O, A, B, C, A2, B2, C2, P, Q, R = [at(*p) for p in ((-9, 0), (-1, 0), (-3, 3), (-3, -3), (-5, 0), (-5, 2), (-7, -1), (-5, 6), (-3, 5), (1, 3))]
    for q in ((O, A), (O, B), (O, C), (B, P), (A, B), (A2, P), (C, Q), (C2, Q), (C, R), (C2, R)):
        f.line(*q[0], *q[1], "h")
    poly(f, (A, B, C), "l"); poly(f, (A2, B2, C2), "l")
    bent(f, at, -.5, 3.5, -5, 2.2)
    f.path("M%.1f %.1fL%.1f %.1f" % (*at(0, 3.5), *R), "l", ' stroke-dasharray="3 3"')
    for q, n, d, c in ((O, "O", (0, 18), "c"), (A, "A", (8, 16), "a"), (B, "B", (11, 0), "a"), (C, "C", (0, 18), "a"), (A2, "A′", (5, 18), "a"), (B2, "B′", (-14, 0), "a"), (C2, "C′", (-3, 18), "a"), (P, "P", (-11, 2), "b"), (Q, "Q", (9, -6), "b"), (R, "R", (0, -9), "b")):
        f.dot(*q, c, 3.2); label(f, q, f"_{n[0]}_" + n[1:], *d)

with Fig("pappus", 178) as f:
    O, u, v = (18, 148), (1, 0), (.62, -.78)
    on = lambda w, t: (O[0] + t * w[0], O[1] + t * w[1])
    A, B, C = on(u, 60), on(u, 105), on(u, 210)
    c2 = 40; b2 = c2 * 2; a2 = b2 * 1.75
    A2, B2, C2 = on(v, a2), on(v, b2), on(v, c2)
    f.line(*O, *on(u, 226), "l"); f.line(*O, *on(v, a2 + 12), "l")
    for p, q in ((A, B2), (B, A2)):
        f.line(*p, *q, "l")
    for p, q in ((B, C2), (C, B2)):
        f.line(*p, *q, "l")
    dashed(f, A, C2); dashed(f, C, A2)
    for q, n, d, c in ((O, "0", (-6, 16), "c"), (A, "A", (0, 18), "a"), (B, "B", (0, 18), "a"), (C, "C", (0, 18), "a"), (A2, "A′", (-13, 2), "a"), (B2, "B′", (-13, 2), "a"), (C2, "C′", (-13, 2), "a")):
        f.dot(*q, c, 3.2); label(f, q, f"_{n[0]}_" + n[1:] if n != "0" else n, *d)

with Fig("quad", 190) as f:
    P, Q, R = (18, 176), (238, 158), (128, 92)
    a, b, c, d = [mix((x, P), (y, Q), (z, R)) for x, y, z in ((.15, .15, .7), (-3 / 14, 3 / 14, 1), (3 / 14, -3 / 14, 1), (-.375, -.375, 1.75))]
    p, q, r = cross(a, b, c, d), cross(a, c, b, d), cross(a, d, b, c)
    for ps in ((a, b, p), (c, d, p), (a, c, q), (b, d, q), (a, d, r), (b, c, r)):
        ps = sorted(ps, key=lambda t: (round(t[0], 6), round(t[1], 6))); f.line(*ps[0], *ps[-1], "h")
    for z, n, e in ((a, "a", (0, 18)), (b, "b", (10, -5)), (c, "c", (-10, -5)), (d, "d", (11, 0))):
        f.dot(*z, "a", 3.2); label(f, z, f"_{n}_", *e)
    for z in (p, q, r):
        f.dot(*z, "b", 4)

with Fig("seven", 184) as f:
    M, r = (128, 112), 47
    T = [(M[0] + 2 * r * math.sin(t), M[1] - 2 * r * math.cos(t)) for t in (0, 2 * math.pi / 3, 4 * math.pi / 3)]
    m = [mix((.5, T[i]), (.5, T[(i + 1) % 3])) for i in range(3)]
    poly(f, T, "l")
    for i in range(3):
        f.line(*T[i], *m[(i + 1) % 3])
    f.path(f"M{M[0] - r} {M[1]}A{r} {r} 0 1 1 {M[0] + r} {M[1]}A{r} {r} 0 1 1 {M[0] - r} {M[1]}", "l")
    for z in T + m + [M]:
        f.dot(*z, "a")


# ---------------------------------------------------------------- when does a plane made only of points have coordinates?
page("dev.geo.projective.order.one-picture-in-common")


def glyph(f, k, x, y, r=8):
    """One of seven small pictures with the centre (x, y)."""
    ring = lambda n, a, s=1: [(x + s * r * math.sin(a + 2 * math.pi * i / n), y - s * r * math.cos(a + 2 * math.pi * i / n)) for i in range(n)]
    if k == 0:
        f.dot(x, y, "a", .8 * r)
    elif k == 1:
        f.dot(x, y, "c", .8 * r)
    elif k == 2:
        poly(f, ring(3, 0), "l")
    elif k == 3:
        poly(f, ring(4, math.pi / 4), "wash"); poly(f, ring(4, math.pi / 4), "l")
    elif k == 4:
        f.line(x - .8 * r, y, x + .8 * r, y); f.line(x, y - .8 * r, x, y + .8 * r)
    elif k == 5:
        a, b = ring(5, 0, 1.1), ring(5, math.pi / 5, .45)
        poly(f, [p for q in zip(a, b) for p in q], "l")
    else:
        f.path(f"M{x + .3 * r:.1f} {y - r:.1f}A{r} {r} 0 1 0 {x + .3 * r:.1f} {y + r:.1f}A{1.35 * r:.1f} {1.35 * r:.1f} 0 0 1 {x + .3 * r:.1f} {y - r:.1f}Z", "a")


with Fig("deck", 176) as f:
    cards = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
    assert all(len(set(c) & set(d)) == 1 for c in cards for d in cards if c != d)
    for i, c in enumerate(cards):
        x, y = (6 + 63 * i, 8) if i < 4 else (38 + 63 * (i - 4), 94)
        f.path(f"M{x + 6} {y}H{x + 49}q6 0 6 6V{y + 68}q0 6 -6 6H{x + 6}q-6 0 -6 -6V{y + 6}q0 -6 6 -6Z", "h")
        for k, (u, v) in zip(c, ((17, 19), (38, 39), (17, 60))):
            glyph(f, k, x + u, y + v)

with Fig("squares", 118) as f:
    for m, x0 in ((1, 14), (2, 146)):
        for x in range(3):
            for y in range(3):
                u, v, e = x0 + 32 * y, 10 + 32 * x, (m * x + y) % 3
                if e == 0:
                    poly(f, ((u, v), (u + 32, v), (u + 32, v + 32), (u, v + 32)), "wash")
                f.text(u + 16, v + 22, str(e))
        for i in range(4):
            f.line(x0 + 32 * i, 10, x0 + 32 * i, 106, "h"); f.line(x0, 10 + 32 * i, x0 + 96, 10 + 32 * i, "h")


# ---------------------------------------------------------------- which groups can a figure have?
page("dev.geo.motions.centre.impossible-brooch")


def turn(c, degrees):
    """The turn about c, against the clock in coordinates that point upwards."""
    a = math.radians(degrees)
    return lambda p: (c[0] + math.cos(a) * (p[0] - c[0]) - math.sin(a) * (p[1] - c[1]),
                      c[1] + math.sin(a) * (p[0] - c[0]) + math.cos(a) * (p[1] - c[1]))


def arrow(f, a, b, gap=0, k="l"):
    d = math.dist(a, b); e = ((b[0] - a[0]) / d, (b[1] - a[1]) / d)
    a, b = (a[0] + gap * e[0], a[1] + gap * e[1]), (b[0] - gap * e[0], b[1] - gap * e[1])
    f.line(*a, *b, k)
    for s in (1, -1):
        f.line(*b, b[0] - 8 * e[0] - s * 4 * e[1], b[1] - 8 * e[1] + s * 4 * e[0], k)


# The way of P under the four moves.
with Fig("walk", 176) as f:
    P, Q = (0, 0), (1, 0)
    third, half = turn(P, -120), turn(Q, 180)
    way = [P, half(P), third(half(P)), half(third(half(P)))]
    at = lambda p: (62 + 40 * p[0], 90 - 40 * p[1])
    for a, b in zip(way, way[1:]):
        dashed(f, at(a), at(b))
    arrow(f, at(way[0]), at(way[3]), 7)
    f.dot(*at(P)); f.dot(*at(Q), "c")
    for p in way[1:]:
        f.dot(*at(p), "b", 4)
    label(f, at(P), "_P_", -12, -6); label(f, at(Q), "_Q_", -4, -10)
    for i, (dx, dy) in ((1, (14, 5)), (2, (-12, 14)), (3, (14, 5))):
        label(f, at(way[i]), str(i), dx, dy, size=13)

# What the customer ordered: all images of one small shape.
with Fig("wish", 216) as f:
    P, Q = (0, 0), (1, 0)
    third, half = turn(P, 120), turn(Q, 180)
    shape = [(.2, .1), (.97, 1.5), (.82, .1)]
    seen, new = {}, [shape]
    while new:
        s = new.pop()
        c = tuple(sum(p[i] for p in s) / 3 for i in (0, 1))
        key = (round(c[0], 3), round(c[1], 3))
        if key in seen or math.hypot(*c) > 9:
            continue
        seen[key] = s
        new += [[third(p) for p in s], [half(p) for p in s]]
    at = lambda p: (113 + 30 * p[0], 108 - 30 * p[1])
    for s in seen.values():
        q = [at(p) for p in s]
        if all(4 < x < 252 and 4 < y < 212 for x, y in q):
            poly(f, q, "wash"); poly(f, q, "l")
    f.dot(*at(P)); f.dot(*at(Q), "c")

# Footprints: each is the image of the one before under a glide.
with Fig("feet", 96) as f:
    dashed(f, (6, 48), (250, 48))
    for i in range(6):
        s = 1 if i % 2 else -1
        x = 14 + 38 * i
        t = lambda u, v: f"{x + u:.1f} {48 + s * v:.1f}"
        f.path(f"M{t(0, 19)}C{t(-2, 10)} {t(8, 9)} {t(14, 12)}C{t(22, 14)} {t(30, 8)} {t(36, 12)}C{t(42, 18)} {t(36, 30)} {t(26, 28)}C{t(18, 27)} {t(2, 30)} {t(0, 19)}Z", "wash")
        f.path(f"M{t(0, 19)}C{t(-2, 10)} {t(8, 9)} {t(14, 12)}C{t(22, 14)} {t(30, 8)} {t(36, 12)}C{t(42, 18)} {t(36, 30)} {t(26, 28)}C{t(18, 27)} {t(2, 30)} {t(0, 19)}Z", "l")

# Five turns, without and with mirrors.
with Fig("two", 136) as f:
    c = (64, 68)
    for i in range(5):
        g = turn(c, 72 * i)
        a, b, d = g(c), g((c[0], c[1] - 56)), g((c[0] + 27, c[1] - 34))
        poly(f, (a, b, d), "wash"); poly(f, (a, b, d), "l")
    c = (192, 72)
    corner5 = [turn(c, 72 * i)((c[0], c[1] - 56)) for i in range(5)]
    poly(f, corner5, "wash"); poly(f, corner5, "l")
    for p in corner5:
        q = mix((1.88, c), (-.88, p))
        dashed(f, p, q)


# ---------------------------------------------------------------- which regular solids are there?
page("dev.geo.motions.solids.three-pentagons")
GOLD = (1 + math.sqrt(5)) / 2


def view(p, a=24, b=18):
    """A point of space, seen from the front after a turn by a about the vertical axis and a tilt by b. Depth last."""
    a, b = math.radians(a), math.radians(b)
    x, y, z = p
    x, y = math.cos(a) * x - math.sin(a) * y, math.sin(a) * x + math.cos(a) * y
    return x, math.cos(b) * z + math.sin(b) * y, math.cos(b) * y - math.sin(b) * z


def hull_faces(pts):
    """The faces of the convex hull of some points: each a list of numbers of points, in order around the face."""
    sub = lambda p, q: tuple(p[i] - q[i] for i in range(3))
    x = lambda p, q: (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])
    dot = lambda p, q: sum(s * t for s, t in zip(p, q))
    faces = {}
    n = len(pts)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if len({i, j, k}) < 3:
                    continue
                w = x(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
                h = [dot(w, sub(p, pts[i])) for p in pts]
                if max(h) > 1e-9:
                    continue
                on = tuple(m for m in range(n) if h[m] > -1e-9)
                c = tuple(sum(pts[m][t] for m in on) / len(on) for t in range(3))
                u = sub(pts[on[0]], c); v = x(w, u)
                size = math.sqrt(dot(u, u) / dot(v, v))
                faces[on] = (sorted(on, key=lambda m: math.atan2(dot(sub(pts[m], c), v) * size, dot(sub(pts[m], c), u))), w)
    return list(faces.values())


def solid(f, pts, cx, cy, r, a=24, b=18):
    """A convex solid with all its edges, the hidden ones dashed."""
    size = max(math.sqrt(sum(t * t for t in p)) for p in pts)
    see = [view(p, a, b) for p in pts]
    at = [(cx + r / size * p[0], cy - r / size * p[1]) for p in see]
    front, back = set(), set()
    for around, _ in hull_faces(pts):
        q = [at[m] for m in around]
        area = sum(s[0] * t[1] - s[1] * t[0] for s, t in zip(q, q[1:] + q[:1]))
        depth = sum(see[m][2] for m in around)
        edges = {frozenset(e) for e in zip(around, around[1:] + around[:1])}
        # the solid contains its middle, so a face is seen exactly if it faces the eye
        c = [sum(pts[m][t] for m in around) / len(around) for t in range(3)]
        if normal_depth(pts, around, c, a, b) < 0:
            front |= edges
            poly(f, q, "wash")
        else:
            back |= edges
    for e in back - front:
        dashed(f, *[at[m] for m in e])
    for e in front:
        i, j = e
        f.line(*at[i], *at[j])
    return at


def normal_depth(pts, around, c, a, b):
    """The depth of the outer normal of a face; negative if the face looks at the eye."""
    p, q, r = (pts[m] for m in around[:3])
    u, v = [q[t] - p[t] for t in range(3)], [r[t] - p[t] for t in range(3)]
    w = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    if sum(s * t for s, t in zip(w, c)) < 0:
        w = tuple(-t for t in w)
    return view(w, a, b)[2]


CUBE = [(x, y, z) for x in (-1, 1) for y in (-1, 1) for z in (-1, 1)]
TETRA = [p for p in CUBE if p[0] * p[1] * p[2] == 1]
OCTA = [(s, 0, 0) for s in (-1, 1)] + [(0, s, 0) for s in (-1, 1)] + [(0, 0, s) for s in (-1, 1)]
ICOSA = [q for s in (-1, 1) for t in (-1, 1) for q in ((0, s, t * GOLD), (s, t * GOLD, 0), (t * GOLD, 0, s))]
DODECA = [tuple(sum(ICOSA[m][t] for m in around) / 3 for t in range(3)) for around, _ in hull_faces(ICOSA)]
assert [len(hull_faces(s)) for s in (TETRA, CUBE, OCTA, ICOSA, DODECA)] == [4, 6, 8, 20, 12]

# Three regular pentagons around a point.
with Fig("gap", 190) as f:
    c, side = (128, 100), 58
    for i in range(3):
        start = 90 + 18 + 108 * i
        q, p, way = [c], c, math.radians(start)
        for _ in range(4):
            p = (p[0] + side * math.cos(way), p[1] - side * math.sin(way))
            q.append(p)
            way += math.radians(72)
        poly(f, q, "wash"); poly(f, q, "l")
    f.dot(*c)
    f.text(128, 36, "36°")

# A square ring.
with Fig("ring", 150) as f:
    at = lambda p, z: (128 + 40 * (p[0] - p[1]), 58 + 20 * (p[0] + p[1]) - 40 * z)
    out, inn = [(-1.3, -1.3), (1.3, -1.3), (1.3, 1.3), (-1.3, 1.3)], [(-.6, -.6), (.6, -.6), (.6, .6), (-.6, .6)]
    top, hole = [at(p, 0) for p in out], [at(p, 0) for p in inn]
    low, deep = [at(p, -.7) for p in out], [at(p, -.7) for p in inn]
    d = lambda q: "M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in q) + "Z"
    f.path(d(top) + d(hole), "wash", ' fill-rule="evenodd"')
    for q in ((top[1], top[2], low[2], low[1]), (top[2], top[3], low[3], low[2])):
        poly(f, q, "wash"); poly(f, q, "l")
    poly(f, top, "l"); poly(f, hole, "l")
    if deep[0][1] < hole[2][1]:
        for i, j in ((1, 2), (3, 2)):              # the two inner walls that one can see
            e = cross(deep[0], deep[i], hole[i], hole[j])
            poly(f, (hole[0], hole[i], e, deep[0]), "wash"); poly(f, (hole[0], hole[i], e, deep[0]), "l")

# Twelve corners on three golden rectangles.
with Fig("gold", 214) as f:
    see = lambda p: (128 + 52 * view(p, 28, 20)[0], 107 - 52 * view(p, 28, 20)[1])
    for i in range(12):
        for j in range(i):
            if abs(math.dist(ICOSA[i], ICOSA[j]) - 2) < 1e-9:
                f.line(*see(ICOSA[i]), *see(ICOSA[j]), "h")
    quarters = []                                  # each rectangle in four parts, so that they can cross
    for r in range(3):
        for s in (-1, 1):
            for t in (-1, 1):
                q = [(0, 0, 0), (0, s, 0), (0, s, t * GOLD), (0, 0, t * GOLD)]
                quarters.append([p[-r:] + p[:-r] if r else p for p in q])
    a, b = math.radians(28), math.radians(20)
    eye = (-math.cos(b) * math.sin(a), -math.cos(b) * math.cos(a), math.sin(b))
    side = lambda q: tuple(round(sum(p[i] for p in q) * eye[i], 6) for i in range(3))
    for q in sorted(quarters, key=lambda q: tuple((s > 0) - (s < 0) for s in side(q))):
        o, a, b, c = map(see, q)
        poly(f, (o, a, b, c), "wash")
        f.line(*o, *a, "h"); f.line(*o, *c, "h")
        f.line(*a, *b); f.line(*b, *c)
    rank = lambda q: tuple((s > 0) - (s < 0) for s in side(q))
    inside = lambda p, q: all((q[i][0] - q[i - 1][0]) * (p[1] - q[i - 1][1]) - (q[i][1] - q[i - 1][1]) * (p[0] - q[i - 1][0]) > 1e-6 for i in range(4))
    for q in quarters:                             # a corner is hidden if a quarter in front of its own covers it
        p = see(q[2])
        covers = [list(map(see, r)) for r in quarters if rank(r) > rank(q)]
        hidden = any(inside(p, r) or inside(p, r[::-1]) for r in covers)
        f.dot(*p, "c" if hidden else "a", 3.2)

# The five regular solids.
with Fig("five", 206) as f:
    solid(f, TETRA, 44, 56, 46, 20, 14)
    solid(f, CUBE, 128, 52, 48, 24, 20)
    solid(f, OCTA, 212, 52, 44, 24, 18)
    solid(f, ICOSA, 80, 154, 48, 28, 20)
    solid(f, DODECA, 182, 154, 48, 28, 20)
