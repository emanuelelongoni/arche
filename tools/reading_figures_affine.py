"""Draw the figures of the reading on points without an origin. Positions are computed from the points themselves.

    python3 tools/reading_figures_affine.py
"""
import drill_figures as df

df.HERE = df.HERE.parents[2] / "library/developments/dev.grp.actions.torsor.points-without-origin/figures"
Fig, n1 = df.Fig, df.n1


def mix(*pairs):
    """The combination of points with the given weights."""
    return tuple(sum(w * p[i] for w, p in pairs) for i in (0, 1))


def poly(f, pts, k):
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", k)


def name(f, p, s, dx=0, dy=-11, anchor="middle"):
    f.text(p[0] + dx, p[1] + dy, s, anchor)


# One line of temperatures, named in Celsius above and in Fahrenheit below.
with Fig("scales", 92) as f:
    at = lambda c: 32 + c * 6.6
    f.line(12, 46, 244, 46, "h")
    f.text(2, 24, "°C", "start", 11.5); f.text(2, 78, "°F", "start", 11.5)
    for c in (0, 10, 15, 20, 30):
        f.dot(at(c), 46, "b" if c != 15 else "a", 4)
        f.text(at(c), 30, str(c)); f.text(at(c), 70, str(c * 9 // 5 + 32))

# A + B from two origins, and the one midpoint.
with Fig("origins", 200) as f:
    A, B, O, U = (96, 108), (186, 92), (70, 172), (122, 176)
    for o, k, s in ((O, "a", "_A_ + _B_, from _O_"), (U, "b", "from _O_'")):
        t = mix((1, A), (1, B), (-1, o))
        f.line(*o, *A, "h"); f.line(*o, *B, "h"); f.line(*A, *t, "h"); f.line(*B, *t, "h")
        f.dot(*o, k); f.dot(*t, k)
        name(f, t, s, -4 if o == O else -10, -10 if o == O else 4, "middle" if o == O else "end")
    m = mix((.5, A), (.5, B))
    f.line(*A, *B); f.dot(*m, "c", 4)
    for p, s, dx, dy in ((A, "_A_", -13, 2), (B, "_B_", 14, 8), (O, "_O_", -12, 8), (U, "_O_'", 14, 10)):
        f.dot(*p, "a" if s != "_O_'" else "b"); f.text(p[0] + dx, p[1] + dy, s)

with Fig("fourth", 128) as f:
    A, B, C = (52, 40), (190, 84), (72, 104)
    D = mix((1, A), (1, B), (-1, C))
    f.line(*C, *B, "h"); f.line(*A, *D, "h")
    f.arrow(*C, *A); f.arrow(*B, *D)
    for p, s, dx, dy in ((A, "_A_", -13, 0), (B, "_B_", 13, 12), (C, "_C_", -12, 12)):
        f.dot(*p); f.text(p[0] + dx, p[1] + dy, s)
    f.dot(*D, "c"); f.text(D[0], D[1] - 12, "_A_ + _B_ − _C_")

# Masses 1 and 3: the balance point is three times as far from the first.
with Fig("balance", 106) as f:
    a, b, y = 30, 226, 52
    s = (a + 3 * b) / 4
    f.line(a, y, b, y)
    f.raw(f'<path class="wash" d="M{n1(s)} {y + 3}L{n1(s - 13)} {y + 26}H{n1(s + 13)}Z"/>')
    f.box(a - 9, y - 18, 18, 17, "wash", r=3)
    for i in range(3):
        f.box(b - 9, y - 18 * (i + 1), 18, 17, "wash", r=3)
    f.dot(s, y, "a", 4)
    f.text(s, y + 44, "_S_"); f.text((a + s) / 2, y + 18, "3"); f.text((s + b) / 2 + 2, y + 18, "1")

with Fig("medians", 176) as f:
    A, B, C = (118, 18), (24, 150), (232, 138)
    poly(f, (A, B, C), "h")
    for P, Q, R in ((A, B, C), (B, C, A), (C, A, B)):
        m = mix((.5, Q), (.5, R)); f.line(*P, *m); f.dot(*m, "b", 3.6)
    f.dot(*mix((1 / 3, A), (1 / 3, B), (1 / 3, C)), "c")
    for p, s, dx, dy in ((A, "_A_", -14, 6), (B, "_B_", 0, 20), (C, "_C_", 2, 20)):
        f.dot(*p); f.text(p[0] + dx, p[1] + dy, s)

# The seven regions with the signs of the weights.
with Fig("signs", 196) as f:
    A, B, C = (124, 62), (78, 134), (184, 126)
    poly(f, (A, B, C), "wash")
    for P, Q in ((A, B), (B, C), (C, A)):
        # Cut each line at the frame here: a clipPath is lost where the page hides the first copy of the figure.
        d = (Q[0] - P[0], Q[1] - P[1])
        t = sorted((edge - P[i]) / d[i] for i, edge in ((0, 2), (0, 254), (1, 2), (1, 194)))[1:3]
        f.line(*(P[i] + t[0] * d[i] for i in (0, 1)), *(P[i] + t[1] * d[i] for i in (0, 1)))
    for p in (A, B, C):
        f.dot(*p)
    f.text(A[0] + 16, A[1] + 1, "_A_"); f.text(B[0] - 6, B[1] - 10, "_B_"); f.text(C[0] + 10, C[1] - 8, "_C_")
    for w in ((1 / 3, 1 / 3, 1 / 3), (-.62, .81, .81), (.8, -.7, .9), (.8, .9, -.7), (1.75, -.375, -.375), (-.35, 1.7, -.35), (-.35, -.35, 1.7)):
        x, y = mix(*zip(w, (A, B, C)))
        f.text(x, y + 5, "".join("+" if v > 0 else "−" for v in w), size=12.5)

# Heights 0, 1, 2 seen from the side.
with Fig("height", 184) as f:
    X = lambda p: 74 + 62 * p
    Y = lambda h: 158 - 62 * h
    for h in (0, 1, 2):
        f.line(20, Y(h), 246, Y(h), "h"); f.text(10, Y(h) + 4, str(h), size=12)
    a, b = .35, 1.45
    f.arrow(X(0), Y(0), X(a), Y(1), cut=(5, 6)); f.arrow(X(0), Y(0), X(b), Y(1), cut=(5, 6))
    f.line(X(0), Y(0), X(a + b), Y(2), "h")
    f.line(X(a), Y(1), X(a + b), Y(2), "h"); f.line(X(b), Y(1), X(a + b), Y(2), "h")
    f.arrow(X(0), Y(0), X(b - a), Y(0), cut=(5, 1))
    f.dot(X(0), Y(0)); f.dot(X(a), Y(1)); f.dot(X(b), Y(1)); f.dot(X(a + b), Y(2), "b"); f.dot(X((a + b) / 2), Y(1), "c")
    f.text(X(0), Y(0) + 19, "0"); f.text(X(a) - 6, Y(1) - 10, "_A_"); f.text(X(b) + 14, Y(1) - 8, "_B_"); f.text(X(a + b), Y(2) - 10, "_A_ + _B_")
    f.text(X(b - a), Y(0) + 19, "_B_ − _A_")
