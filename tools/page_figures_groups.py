"""Draw the figures of the pages on groups (library/pages) into library/drills/figures.

    python3 tools/page_figures_groups.py

Positions that state something are computed from the mathematics, as in tools/drill_figures.py.
"""
import math

from drill_figures import Fig


def square(f, x, y, r, k="l"):
    f.path(f"M{x - r} {y - r}H{x + r}V{y + r}H{x - r}Z", k)


DASH = ' stroke-dasharray="4 5"'

# ---- normal subgroup ----
with Fig("seats", 210) as f:
    X, Y = 112, 88
    square(f, X, Y, 72, "h")
    f.box(X - 32, Y - 32, 64, 64, r=3)
    f.line(X, Y - 54, X, Y + 54)
    f.path(f"M{X - 54} {Y}H{X + 54}", "l", DASH)
    f.dot(X, Y + 90, "a", 7)
    f.dot(X + 90, Y, "b", 7)
    f.text(X, Y + 116, "I")
    f.text(X + 112, Y + 5, "you")

with Fig("beads", 150) as f:
    xs, top, bottom = [28 + 40 * i for i in range(6)], 38, 104
    f.box(xs[3] - 18, bottom - 18, 2 * 40 + 36, 36, r=18)
    for i in range(3):                       # a_i goes to place i, n_i to place 3 + i
        f.line(xs[2 * i], top + 9, xs[i], bottom - 9, "h")
        f.line(xs[2 * i + 1], top + 9, xs[3 + i], bottom - 9, "h")
    for i in range(3):
        for y, a, n in ((top, 2 * i, 2 * i + 1), (bottom, i, 3 + i)):
            f.dot(xs[a], y, "c", 6)
            f.dot(xs[n], y, "a", 6)
        f.text(xs[2 * i], top - 14, "_" + "abc"[i] + "_")
        f.text(xs[i], bottom + 34, "_" + "abc"[i] + "_")
    f.text(xs[4], bottom + 34, "in _N_")

with Fig("onlyinside", 140) as f:
    f.box(8, 8, 240, 124, "l", 22)
    f.box(20, 20, 150, 76, "wash", 18)
    f.box(32, 32, 64, 52, "l", 16)
    for x, k in ((50, "a"), (78, "a"), (116, "b"), (146, "b"), (192, "c"), (222, "c")):
        f.dot(x, 50, k, 5)
    for x in (192, 222):
        f.dot(x, 82, "c", 5)
    f.text(64, 76, "_K_")
    f.text(131, 76, "_V_")
    f.text(207, 118, "all eight", size=12)

with Fig("eightmoves", 176) as f:
    R, xs = 17, [32, 96, 160, 224]
    for i, x in enumerate(xs):                       # a quarter turn moves the marked corner on
        y, a = 40, math.pi * (-.75 + i / 2)
        square(f, x, y, R)
        f.dot(x + 10 * math.sqrt(2) * math.cos(a), y + 10 * math.sqrt(2) * math.sin(a), "a", 3.6)
        f.text(x, y + 38, ("_e_", "quarter", "half", "quarter")[i], size=12)
    for i in (0, 1):
        f.box(4 + 128 * i, 104, 120, 62, r=18)
    for x, (dx, dy) in zip(xs, ((0, 1), (1, 0), (1, 1), (1, -1))):
        square(f, x, 135, R)
        f.path(f"M{x - 25 * dx} {135 - 25 * dy}L{x + 25 * dx} {135 + 25 * dy}", "l", DASH)

# ---- quotient group ----
with Fig("wheel", 118) as f:
    for x, turn in ((66, 0), (190, .25)):
        f.raw(f'<circle class="l" cx="{x}" cy="58" r="44" fill="none"/>')
        for i in range(8):                           # spokes, and the valve on one of them
            a = 2 * math.pi * (i / 8 + 1 / 16 + turn)
            f.line(x, 58, x + 44 * math.sin(a), 58 - 44 * math.cos(a), "h")
        a = 2 * math.pi * turn
        f.dot(x + 44 * math.sin(a), 58 - 44 * math.cos(a), "a", 6)

with Fig("helix", 236) as f:
    X, R, B, P = 128, 66, 206, 44                    # centre, radius, height of the circle, rise of one turn
    at = lambda t: (X + R * math.sin(2 * math.pi * t), B - 48 - P * (t - .25) + 15 * math.cos(2 * math.pi * t))
    f.path("M" + "L".join(f"{at(t / 60)[0]:.1f} {at(t / 60)[1]:.1f}" for t in range(-10, 190)))
    f.raw(f'<ellipse class="l" cx="{X}" cy="{B}" rx="{R}" ry="15" fill="none"/>')
    x = X + R * math.sin(2 * math.pi * .25)
    f.line(x, at(2.25)[1], x, B, "h")
    for n in range(3):
        f.dot(*at(.25 + n), "a", 5)
        f.text(x + 14, at(.25 + n)[1] + 5, ("¼", "1¼", "2¼")[n], "start", 13)
    f.dot(x, B, "b", 6)
    f.text(X - R - 16, 100, "ℝ")
    f.text(X, B + 5, "ℝ/ℤ", size=13)

with Fig("forced", 130) as f:
    f.text(50, 32, "_G_")
    f.text(50, 114, "_G_/_N_")
    f.text(206, 114, "_Q_")
    f.arrow(50, 36, 50, 100)
    f.text(56, 78, "_g_ ↦ _gN_", "start", 12)
    f.arrow(56, 30, 204, 102, cut=(10, 12))
    f.arrow(66, 109, 200, 109, cut=(10, 12))
    f.text(140, 58, "_π_")
    f.text(134, 126, "_φ_")

with Fig("wheretheyland", 150) as f:
    for x, name, dbl in ((66, "ℤ/4", {1: 2, 3: 2}), (190, "ℤ/2 × ℤ/2", {1: 0, 3: 0})):
        at = {0: (x - 26, 94), 2: (x + 26, 94), 1: (x - 26, 34), 3: (x + 26, 34)}
        f.box(x - 44, 76, 88, 36, r=18)
        for a, b in dbl.items():
            f.arrow(*at[a], *at[b])
        for i, p in at.items():
            f.dot(*p, "a" if i in (0, 2) else "c", 5.4)
        for i in at:
            f.text(at[i][0], (130 if i in (0, 2) else 22), (str(i), ("(0,0)", "(0,1)", "(1,0)", "(1,1)")[i])[x > 100], size=11)
        f.text(x, 146, name, size=13)

# ---- order of an element ----
with Fig("chainwheel", 190) as f:
    X, Y, R = 128, 92, 70
    links, step = 110, 44
    f.raw(f'<circle class="h" cx="{X}" cy="{Y}" r="{R}" fill="none"/>')
    at = lambda k, r=R: (X + r * math.sin(2 * math.pi * k / links), Y - r * math.cos(2 * math.pi * k / links))
    for k in range(links):
        f.dot(*at(k), "b", 1.3)
    met = [step * i % links for i in range(math.lcm(links, step) // step)]
    for a, b in zip(met, met[1:] + met[:1]):
        f.arrow(*at(a), *at(b), cut=(10, 10))
    for k in met:
        f.dot(*at(k), "a", 5.4)
        x, y = at(k, R + 16)
        f.text(x, y + 5, str(k), size=13)

with Fig("counted", 62) as f:
    n, d = 5, 21
    f.line(8, 24, 248, 24, "h")
    for k in range(-5, 6):
        f.dot(128 + d * k, 24, "a" if k % n == 0 else "c", 5 if k % n == 0 else 3.4)
        if k % n == 0:
            f.text(128 + d * k, 50, str(k).replace("-", "−"), size=13)

with Fig("runsinto", 74) as f:
    for i, x in enumerate((48, 118, 188)):
        f.dot(x, 48, "a" if i == 2 else "c", 5.4)
        f.text(x, 70, str(3 - i), size=13)
    f.arrow(48, 48, 118, 48, cut=(10, 10))
    f.arrow(118, 48, 188, 48, cut=(10, 10))
    f.loop(188, 48)

with Fig("halfturns", 120) as f:
    # p goes to 2A - p, then to 2B - (2A - p) = p + 2(B - A)
    A, B, p = (92, 58), (148, 58), (62, 92)
    q = (2 * A[0] - p[0], 2 * A[1] - p[1])
    s = (2 * B[0] - q[0], 2 * B[1] - q[1])
    assert s == (p[0] + 2 * (B[0] - A[0]), p[1])
    f.line(*p, *q, "h")
    f.line(*q, *s, "h")
    f.arrow(*p, *s, cut=(10, 10))
    for c, k in ((A, "a"), (B, "b")):
        f.dot(*c, k, 5.4)
    for c in (p, q, s):
        f.dot(*c, "c", 4.6)

# ---- group ----
with Fig("mattress", 262) as f:
    W, H = 26, 38                                    # half the width and length; the head is at the top
    places = {"e": (70, 56), "r": (186, 56), "t": (70, 206), "s": (186, 206)}
    corner = {"e": (-1, -1, "a"), "s": (1, 1, "a"), "r": (1, -1, "c"), "t": (-1, 1, "c")}
    for a, (x, y) in places.items():
        f.box(x - W, y - H, 2 * W, 2 * H, "wash" if corner[a][2] == "a" else "l", 6)
        dx, dy, k = corner[a]
        f.dot(x + dx * (W - 9), y + dy * (H - 9), k, 5)

    def both(x, y, u, v):
        f.arrow(x, y, u, v, cut=(0, 0))
        f.arrow(u, v, x, y, cut=(0, 0))
    both(102, 56, 154, 56), both(102, 206, 154, 206)          # roll
    both(70, 100, 70, 162), both(186, 100, 186, 162)          # tip
    both(103, 99, 153, 163)                                   # spin
    f.text(128, 46, "_r_"), f.text(128, 226, "_r_")
    f.text(56, 135, "_t_"), f.text(200, 135, "_t_")
    f.text(142, 128, "_s_")

# ---- the first isomorphism theorem ----
with Fig("lead", 262) as f:
    S, X, Y, N = 34, 60, 56, 5                       # scores (a, b), 0 to 4; a to the right, b upwards

    def at(a, b):
        return X + S * a, Y + S * (N - 1 - b)
    for d in range(-4, 5):                           # the line of the scores with a - b = d
        a, b = max(d, 0), max(-d, 0)
        n = min(N - 1 - a, N - 1 - b)
        (x, y), (u, v) = at(a - .45, b - .45), at(a + n + .45, b + n + .45)
        f.line(x, y, u, v, "h")
        f.text(u + 9, v - 3, str(d).replace("-", "−"), size=13)
    for a in range(N):
        for b in range(N):
            f.dot(*at(a, b), "a" if a == b else "c", 5)
    f.text(X + S * 2 + 14, Y + S * 5 + 14, "points of the first player", size=12)
    f.text(10, 16, "points of the second player", "start", 12)

with Fig("threesteps", 150) as f:
    K = "abc"
    for i in range(3):
        y = 34 + 36 * i
        f.box(8, y - 13, 62, 26, r=13)
        for j in range(3):
            f.dot(20 + 19 * j, y, K[i], 4.4)
        f.arrow(72, y, 112, y, cut=(2, 2))
        f.box(114, y - 13, 26, 26, r=13)
        f.dot(127, y, K[i], 5.4)
        f.arrow(142, y, 184, y, cut=(2, 2))
        f.dot(196, y, K[i], 5.4)
    f.box(178, 8, 70, 126, "l", 18)
    f.box(184, 16, 25, 108, "h", 12)
    for y in (34, 70, 106):
        f.dot(230, y, "l", 4)
    f.text(39, 146, "_G_"), f.text(127, 146, "_G_/_K_"), f.text(213, 148, "_H_")

# ---- subgroups of a cyclic group ----
with Fig("starpoints", 246) as f:
    for (cx, cy), n, k in (((62, 62), 5, 2), ((194, 62), 6, 2), ((62, 186), 7, 3), ((194, 186), 8, 3)):
        def at(j):
            a = 2 * math.pi * j / n
            return cx + 46 * math.sin(a), cy - 46 * math.cos(a)
        f.raw(f'<circle class="h" cx="{cx}" cy="{cy}" r="46" fill="none"/>')
        m = n // math.gcd(n, k)
        for i in range(m):
            f.line(*at(k * i), *at(k * i + k))
        reached = {k * i % n for i in range(m)}
        for j in range(n):
            f.dot(*at(j), "a" if j in reached else "c", 4.6)

with Fig("leftover", 92) as f:
    m, k, X, S, Y = 5, 17, 14, 13, 52                # a remainder would be smaller than m
    f.line(X - 6, Y, X + S * k + 12, Y, "h")
    for j in range(k + 1):
        f.dot(X + S * j, Y, "c", 1.8)
    for j in range(k, m - 1, -m):
        f.arrow(X + S * j, Y - 7, X + S * (j - m), Y - 7, bend=24, cut=(3, 3))
    for j, s in ((0, "0"), (k % m, "_r_"), (m, "_m_"), (k, "_k_")):
        f.dot(X + S * j, Y, "b" if s == "_r_" else "a", 4.6)
        f.text(X + S * j, Y + 24, s, size=13)

# ---- how many Sylow subgroups ----
with Fig("ballgames", 190) as f:
    def turned(c, k):                                # the cycle c, a list of places, moved up k places
        return [(j + k) % 5 for j in c]

    def group(c):                                    # the patterns g, g^2, g^3, g^4, each as a map
        return frozenset(tuple(c[(c.index(j) + k) % 5] for j in range(5)) for k in range(1, 5))
    c = [0, 1, 2, 4, 3]
    games = [[0, 1, 2, 3, 4]] + [turned(c, k) for k in range(5)]
    assert len({group(g) for g in games}) == 6
    for i, g in enumerate(games):
        cx, cy = 46 + 82 * (i % 3), 46 + 94 * (i // 3)

        def at(j):
            a = 2 * math.pi * j / 5
            return cx + 32 * math.sin(a), cy - 32 * math.cos(a)
        for j in range(5):
            f.arrow(*at(g[j]), *at(g[(j + 1) % 5]), cut=(6, 6), head=3.2)
        for j in range(5):
            f.dot(*at(j), "a" if i == 0 else "c", 4)

with Fig("onestays", 170) as f:
    import itertools

    def times(a, b):
        return tuple(a[i] for i in b)

    def three(t):                                    # the subgroup of the 3-cycle on the three things t
        x = list(range(5))
        x[t[0]], x[t[1]], x[t[2]] = t[1], t[2], t[0]
        return tuple(x)
    sets = [frozenset(t) for t in itertools.combinations(range(5), 3)]  # one subgroup for each triple
    s, left, orbits = three((0, 1, 2)), set(sets), []
    while left:
        t = min(left, key=sorted)
        orbit = [t]
        while (n := frozenset(s[i] for i in orbit[-1])) != t:
            orbit.append(n)
        orbits.append(orbit)
        left -= set(orbit)
    orbits.sort(key=len)
    assert [len(o) for o in orbits] == [1, 3, 3, 3]
    f.dot(128, 40, "a", 7)
    f.loop(128, 33)
    for i in range(3):
        cx, cy = 46 + 82 * i, 118
        pts = [(cx + 27 * math.sin(2 * math.pi * j / 3), cy - 27 * math.cos(2 * math.pi * j / 3)) for j in range(3)]
        for j in range(3):
            f.arrow(*pts[j], *pts[(j + 1) % 3], bend=-12, cut=(9, 9))
        for x, y in pts:
            f.dot(x, y, "c", 6)
