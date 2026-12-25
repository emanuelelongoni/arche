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
