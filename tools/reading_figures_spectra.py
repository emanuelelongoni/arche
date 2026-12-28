"""Draw the figures of the readings on primes in the plane, spectra and local properties.

    python3 tools/reading_figures_spectra.py
"""
import itertools as it
import math

import drill_figures as df

DEV = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = DEV / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- Which primes touch a given set of primes?
folder("dev.ring.spec.touching.what-odd-primes-know")
PRIMES = [2, 3, 5, 7, 11, 13, 17]

with Fig("odd", 62) as f:
    X = lambda i: 20 + 32 * i
    f.path(f"M8 26H{X(6) + 14}", "h")
    for i, p in enumerate(PRIMES):
        f.dot(X(i), 26, "a" if p % 2 else "c")
        f.text(X(i), 52, str(p))
    f.path(f"M{X(0) - 11} 26a11 11 0 1 0 22 0a11 11 0 1 0 -22 0", "x")
    f.text(244, 30, "…")

with Fig("six", 132) as f:
    f.box(28, 72, 200, 44, "wash", 22)
    f.dot(76, 94); f.dot(180, 94); f.dot(128, 26, "c")
    f.text(56, 99, "(2)"); f.text(204, 99, "(3)"); f.text(128, 13, "(6)")
    f.path("M128 34V68", "l"); f.path("M124 62L128 68L132 62", "l")

with Fig("witness", 150) as f:
    f.box(12, 84, 104, 46, "wash", 20); f.box(140, 84, 104, 46, "wash", 20)
    for x in (32, 64, 96, 160, 192, 224):
        f.dot(x, 107, "a", 3.6)
    f.dot(128, 30, "c")
    f.text(128, 16, "_P_"); f.text(24, 146, "_A_"); f.text(232, 146, "_B_")
    f.line(120, 36, 64, 82, "h"); f.line(136, 36, 192, 82, "h")
    f.text(76, 48, "_f_ ≠ 0", "end", 13); f.text(180, 48, "_g_ ≠ 0", "start", 13)
    f.text(82, 146, "_f_ = 0", size=13); f.text(172, 146, "_g_ = 0", size=13)
    f.text(128, 62, "_fg_ ≠ 0", size=13)

with Fig("stripe", 84) as f:
    X = lambda i: 26 + 32 * i
    f.box(6, 14, 244, 32, "wash", 16)
    for i, p in enumerate(PRIMES):
        f.dot(X(i), 30)
        f.text(X(i), 66, str(p))
    f.text(242, 66, "…")

with Fig("two", 62) as f:
    f.dot(76, 26); f.dot(180, 26, "c")
    f.arrow(76, 26, 180, 26)
    f.text(76, 52, "(5)"); f.text(180, 52, "(0)")

with Fig("cover", 142) as f:
    X = {2: 92, 3: 132, 5: 172, 7: 212}
    for p, x in X.items():
        f.text(x, 18, str(p))
    f.text(244, 18, "…"); f.text(244, 131, "…")
    for r, n in enumerate((36, 100, 225)):
        y = 44 + 40 * r
        f.path(f"M74 {y}H232", "h")
        f.text(46, y + 5, str(n))
        for p, x in X.items():
            f.dot(x, y, "a" if n % p == 0 else "c")
        if r < 2:
            f.text(244, y + 5, "…")


# ---------------------------------------------------------------- Can a function be zero at every point and not be zero?
folder("dev.ring.spec.radical.zero-everywhere")

with Fig("blur", 112) as f:
    for x, r, t in ((78, 33, "2"), (178, 22, "3")):
        f.box(x - r, 44 - r, 2 * r, 2 * r, "wash", r)
        f.dot(x, 44)
        f.text(x, 100, t)

with Fig("chain", 176) as f:
    for i, r in enumerate((78, 56, 36, 18)):
        f.path(f"M{128 - r} 88a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-2 * r} 0", "h" if i else "l")
    for r, t in ((67, "1"), (46, "5"), (27, "25")):
        a = math.radians(-58)
        x, y = 128 + r * math.cos(a), 88 + r * math.sin(a)
        f.dot(x, y, "a", 3)
        f.text(214, {"1": 26, "5": 48, "25": 70}[t] + 4, t, "start", 12)
        f.line(x + 5, y, 209, {"1": 26, "5": 48, "25": 70}[t], "h")
    f.text(128, 93, "(0)", size=12)

with Fig("meet", 160) as f:
    f.path("M34 74a62 50 0 1 0 124 0a62 50 0 1 0 -124 0", "h")
    f.path("M98 74a62 50 0 1 0 124 0a62 50 0 1 0 -124 0", "h")
    f.box(104, 48, 48, 52, "wash", 20)
    f.text(128, 79, "_P_")
    f.dot(50, 96, "a", 3.4); f.dot(206, 96, "a", 3.4)
    f.text(64, 92, "_a_<tspan dy=\"-5\" font-size=\"10\">k</tspan>", size=13)
    f.text(192, 92, "_a_<tspan dy=\"-5\" font-size=\"10\">l</tspan>", size=13)
    f.text(72, 62, "_b_", size=13); f.text(184, 62, "_c_", size=13)
    f.text(76, 146, "_P_ and _b_", size=13); f.text(180, 146, "_P_ and _c_", size=13)


# ---------------------------------------------------------------- When does the space of primes fall into two pieces?
folder("dev.ring.spec.pieces.two-islands")

with Fig("cut", 96) as f:
    X = lambda i: 24 + 41.6 * i
    f.box(4, 22, 122, 34, "wash", 14); f.box(130, 22, 122, 34, "wash", 14)
    for i in range(6):
        a, b = 5 - i, i
        sup = lambda n: "" if n == 1 else f'<tspan dy="-5" font-size="10">{n}</tspan><tspan dy="5" font-size="1"> </tspan>'
        f.text(X(i), 44, ("_a_" + sup(a) if a else "") + ("_b_" + sup(b) if b else ""), size=14)
    f.path("M128 10V68", "x")
    f.text(65, 84, "_e_"); f.text(191, 84, "_f_")

with Fig("smooth", 196) as f:
    s = 150
    X, Y = (lambda x: 53 + s * x), (lambda y: 168 - s * y)
    f.path(f"M{X(-.12)} {Y(0)}H{X(1.15)}M{X(0)} {Y(-.08)}V{Y(1.1)}", "h")
    f.path(f"M{X(0)} {Y(1)}H{X(1)}V{Y(0)}", "h")
    f.line(X(0), Y(0), X(1), Y(1), "h")
    f.path("M" + "L".join(f"{X(i / 60):.1f} {Y(3 * (i / 60) ** 2 - 2 * (i / 60) ** 3):.1f}" for i in range(61)), "l")
    f.dot(X(0), Y(0), "a", 3.6); f.dot(X(1), Y(1), "a", 3.6)
    f.text(X(0) - 10, Y(0) + 16, "0", size=13); f.text(X(1), Y(0) + 17, "1", size=13); f.text(X(0) - 11, Y(1) + 5, "1", size=13)

with Fig("islands", 150) as f:
    f.box(6, 92, 54, 30, "wash", 14); f.box(74, 92, 54, 30, "wash", 14)
    for x in (22, 42, 90, 110):
        f.dot(x, 107, "a", 3.2)
    f.path("M8 34H58", "l"); f.path("M76 74H126", "l"); f.path("M6 74H128", "h")
    f.text(33, 26, "1"); f.text(101, 64, "0"); f.text(66, 144, "_e_ on the points", size=12)
    f.box(152, 34, 40, 40, "l", 6); f.box(206, 34, 40, 40, "l", 6)
    f.text(172, 59, "_S_"); f.text(226, 59, "_T_"); f.text(199, 59, "×")
    f.text(199, 112, "(1, 0)"); f.text(199, 144, "_e_ in the ring", size=12)


# ---------------------------------------------------------------- Can an element be put together from fractions?
folder("dev.ring.spec.glue.three-ways")

with Fig("holes", 142) as f:
    X = {2: 82, 3: 120, 5: 158, 7: 196, 11: 234}
    for p, x in X.items():
        f.text(x, 18, str(p))
    for r, n in enumerate((36, 100, 225)):
        y = 44 + 38 * r
        runs, start = [], None
        for p, x in X.items():
            ok = n % p != 0
            if ok and start is None:
                start = x
            if not ok and start is not None:
                runs.append((start, last)); start = None
            last = x
        if start is not None:
            runs.append((start, 256))
        for a, b in runs:
            f.box(a - 13, y - 13, min(b + 13, 254) - a + 13, 26, "wash", 13)
        for p, x in X.items():
            f.dot(x, y, "a" if n % p else "c", 4)
        f.text(34, y + 5, f"_D_({n})", size=14)

with Fig("pieces", 128) as f:
    cuts = (10, 82, 176, 246)
    for i in range(3):
        a, b = cuts[i], cuts[i + 1]
        m = (a + b) / 2
        f.box(a, 28, b - a - 4, 28, "wash", 8)
        f.text(m - 2, 47, f"_c_{'₁₂₃'[i]}_g_{'₁₂₃'[i]}", size=14)
        f.arrow(m - 2, 58, m - 2, 92, cut=(3, 3))
        f.text(m - 2, 110, f"_c_{'₁₂₃'[i]}_b_{'₁₂₃'[i]}", size=14)
        if i:
            f.text(a - 2, 110, "+", size=14)
    f.text(126, 18, "1")
    f.text(126, 126, "= _s_", size=14)


# ---------------------------------------------------------------- Does one ever look in the first direction again?
folder("dev.ring.gauss.directions.never-again")

with Fig("step", 176) as f:
    s, z, d = 25, complex(20, 150), complex(1, 0)
    f.line(20, 150, 240, 150, "h")
    for k in range(3):
        a = z + 2 * s * complex(d.real, -d.imag)
        left = d * 1j
        b = a + s * complex(left.real, -left.imag)
        f.line(z.real, z.imag, a.real, a.imag, "h"); f.line(a.real, a.imag, b.real, b.imag, "h")
        f.arrow(z.real, z.imag, b.real, b.imag)
        z, d = b, d * (2 + 1j) / abs(2 + 1j)

with Fig("angles", 176) as f:
    s = 32
    X, Y = (lambda x: 60 + s * x), (lambda y: 152 - s * y)
    for x in range(-1, 6):
        for y in range(0, 5):
            f.dot(X(x), Y(y), "c", 1.6)
    f.line(X(-1.3), Y(0), X(5.4), Y(0), "h")
    f.arrow(X(0), Y(0), X(2), Y(1), cut=(0, 3)); f.arrow(X(0), Y(0), X(3), Y(4), cut=(0, 3))
    f.dot(X(2), Y(1), "a", 3.4); f.dot(X(3), Y(4), "a", 3.4)
    f.text(X(2) + 10, Y(1) + 16, "2 + _i_", "start", 13); f.text(X(3) + 6, Y(4) - 9, "3 + 4_i_", "middle", 13)

with Fig("euler", 150) as f:
    s = 22
    X, Y = (lambda x: 60 + s * x), (lambda y: 130 - s * y)
    f.line(X(-.5), Y(0), X(7), Y(0), "h")
    f.arrow(X(0), Y(0), X(4), Y(2), cut=(0, 3)); f.arrow(X(0), Y(0), X(5), Y(5), cut=(0, 3))
    f.dot(X(4), Y(2), "a", 3.2); f.dot(X(5), Y(5), "a", 3.2)
    t1, t2 = math.atan2(1, 2), math.pi / 4
    r = 58
    f.path(f"M{X(0) + r} {Y(0)}A{r} {r} 0 0 0 {X(0) + r * math.cos(t1):.1f} {Y(0) - r * math.sin(t1):.1f}", "x")
    q = 66
    f.path(f"M{X(0) + q * math.cos(t1):.1f} {Y(0) - q * math.sin(t1):.1f}A{q} {q} 0 0 0 {X(0) + q * math.cos(t2):.1f} {Y(0) - q * math.sin(t2):.1f}", "x")
    f.text(X(4) + 10, Y(2) + 5, "2 + _i_, doubled", "start", 12)
    f.text(X(5) + 10, Y(5) + 6, "5 + 5_i_", "start", 13)

with Fig("rays", 150) as f:
    for k in range(8):
        t = k * math.pi / 4
        f.line(66, 70, 66 + 54 * math.cos(t), 70 - 54 * math.sin(t), "l")
    for k in range(1, 41):
        t = k * math.atan2(1, 2)
        f.line(190, 70, 190 + 54 * math.cos(t), 70 - 54 * math.sin(t), "l")
    f.text(66, 144, "of 1 + _i_", size=13); f.text(190, 144, "of 2 + _i_", size=13)


# ---------------------------------------------------------------- What may be checked near each point?
folder("dev.ring.near.checking.bring-a-solution")

with Fig("copies", 176) as f:
    f.path("M8 142H248", "h")
    f.text(228, 81, "…")
    for i, p in enumerate((2, 3, 5, 7)):
        x = 34 + 50 * i
        f.dot(x, 142); f.text(x, 166, str(p))
        f.box(x - 17, 14, 34, 108, "wash", 12)
        f.text(x, 34, "⋮")
        f.dot(x - 6, 54, "c", 2.8); f.dot(x - 6, 76, "a", 3.6); f.dot(x - 6, 98, "c", 2.8)
        f.text(x + 7, 81, f"1/{p}", size=10)
        f.text(x, 116, "⋮")

with Fig("absorb", 128) as f:
    f.text(42, 34, "_a_"); f.text(128, 34, "_ub_"); f.text(214, 34, "0")
    f.arrow(52, 29, 112, 29, cut=(2, 2)); f.arrow(144, 29, 204, 29, cut=(2, 2))
    f.text(42, 100, "_a_ / _us_"); f.text(128, 100, "_b_ / _s_"); f.text(214, 100, "0")
    f.arrow(66, 95, 106, 95, cut=(2, 2)); f.arrow(150, 95, 204, 95, cut=(2, 2))
    f.text(82, 20, "_f_", size=13); f.text(172, 20, "_g_", size=13)

# ---------------------------------------------------------------- When do generators at one point generate?
folder("dev.ring.near.fewest.hundred-columns")

with Fig("shadow", 122) as f:
    A = ((3, 2, -4), (0, 5, 8), (6, 2, -7))
    for i in range(3):
        for j in range(3):
            x, y = 24 + 32 * j, 34 + 30 * i
            if i == j:
                f.box(x - 14, y - 17, 28, 26, "wash", 8); f.box(x + 132, y - 17, 28, 26, "wash", 8)
            f.text(x, y + 1, str(A[i][j]).replace("-", "−")); f.text(x + 146, y + 1, str(A[i][j] % 2))
    f.arrow(108, 60, 146, 60)

with Fig("lift", 156) as f:
    f.box(20, 122, 216, 24, "wash", 12)
    for x, k in ((76, 0), (180, 2)):
        f.line(x, 14, x, 126, "h")
        for i in range(4):
            f.dot(x, 26 + 24 * i, "a" if i == k else "c", 3.8 if i == k else 3)
        f.dot(x, 134)
    f.text(128, 62, "_M_"); f.text(128, 139, "shadow", size=12)

# ---------------------------------------------------------------- What can a calculation modulo 2 say about real numbers?
folder("dev.ring.near.spread.is-fifty-possible")

with Fig("bars", 112) as f:
    f.path("M8 74H248", "h")
    for i, p in enumerate((2, 3, 5, 7, 11, 13)):
        x = 28 + 38 * i
        if p == 5:
            f.box(x - 9, 24, 18, 50, "wash", 3); f.text(x, 17, "1", size=13)
        else:
            f.text(x, 62, "0", size=13)
        f.dot(x, 74); f.text(x, 100, str(p))

with Fig("steps", 150) as f:
    f.path("M34 70a94 56 0 1 0 188 0a94 56 0 1 0 -188 0", "h")
    f.path("M88 70a40 30 0 1 0 80 0a40 30 0 1 0 -80 0", "h")
    f.dot(128, 70)
    f.text(128, 60, "_P_", size=13)
    f.arrow(128, 70, 158, 70, cut=(5, 0)); f.arrow(168, 70, 208, 70, cut=(3, 0))
    f.text(128, 116, "near _P_", size=12); f.text(128, 143, "where _f_ is not zero", size=12)


# ---------------------------------------------------------------- Which primes stay prime?
folder("dev.ring.gauss.worlds.three-tables")

with Fig("worlds", 132) as f:
    for p, x0, d in ((2, 22, 20), (3, 82, 20), (5, 160, 20)):
        for x in range(p):
            for y in range(p):
                bad = (x or y) and (x * x + y * y) % p == 0
                f.dot(x0 + d * x, 96 - d * y, "c" if bad else "a", 4.2)
        f.text(x0 + d * (p - 1) / 2, 124, str(p))

with Fig("nearest", 150) as f:
    X = lambda x: 68 + 60 * x
    Y = lambda y: 135 - 60 * y
    for k in range(3):
        f.line(X(k), Y(0), X(k), Y(2), "h"); f.line(X(0), Y(k), X(2), Y(k), "h")
    for a, b in ((1, 1), (2, 1), (1, 2), (2, 2)):
        f.line(X(1.5), Y(1.5), X(a), Y(b))
    for x in range(3):
        for y in range(3):
            f.dot(X(x), Y(y))
    f.dot(X(1.5), Y(1.5), "c")

# ---------------------------------------------------------------- What does the p-th power do to a Gaussian integer?
folder("dev.ring.gauss.power.mirror-by-seven")


def power(z, n, p):
    r = (1, 0)
    for _ in range(n):
        r = ((r[0] * z[0] - r[1] * z[1]) % p, (r[0] * z[1] + r[1] * z[0]) % p)
    return r


with Fig("mirror", 290) as f:
    for p, cy in ((7, 88), (5, 236)):
        h, d = p // 2, 24 if p == 7 else 20
        near = lambda c: (c + h) % p - h
        f.path(f"M{128 - d * (h + 1)} {cy}H{128 + d * (h + 1)}", "h")
        for x in range(-h, h + 1):
            for y in range(-h, h + 1):
                u, v = map(near, power((x % p, y % p), p, p))
                f.dot(128 + d * x, cy - d * y, "a", 3.2)
                if v < y:
                    f.arrow(128 + d * x, cy - d * y, 128 + d * u, cy - d * v, 9 * (1 if y % 2 else .5), "h", cut=(4, 4), head=3)
        f.text(128 + d * (h + 1) + 14, cy + 5, f"mod {p}", size=12)

with Fig("eighth", 150) as f:
    f.path("M20 126H236M96 142V8", "h")
    f.line(96, 126, 146, 76); f.line(96, 126, 96, 26)
    f.dot(146, 76); f.dot(96, 76, "c"); f.dot(96, 26); f.dot(146, 126, "c")
    f.text(170, 74, "1 + _i_"); f.text(80, 80, "_i_"); f.text(78, 30, "2_i_"); f.text(146, 145, "1", size=13)
    f.path("M124 126A28 28 0 0 0 115.8 106.2", "l"); f.text(140, 116, "⅛", size=13)

# ---------------------------------------------------------------- What is left if a Gaussian integer is set to zero?
folder("dev.ring.gauss.residues.crosses-on-a-board")

with Fig("board", 200) as f:
    c = 26
    X = lambda x: 128 + c * x
    Y = lambda y: 100 - c * y
    for a, b in ((1, 1), (2, 1), (0, 1), (1, 2), (1, 0)):
        f.box(X(a) - c / 2, Y(b) - c / 2, c, c, "wash", 0)
    for k in range(-3, 5):
        f.line(X(k) - c / 2, Y(3) - c / 2, X(k) - c / 2, Y(-3) + c / 2, "h")
        f.line(X(-3) - c / 2, Y(k) + c / 2, X(3) + c / 2, Y(k) + c / 2, "h")
    f.path(f"M{X(0) - 13} {Y(0) - 13}h26v26h-26z")
    for x in range(-3, 4):
        for y in range(-3, 4):
            f.text(X(x), Y(y) + 5, str((x - 2 * y) % 5), size=13)

with Fig("crosses", 200) as f:
    c = 22
    X = lambda x: 106 + c * x
    Y = lambda y: 122 - c * y
    inside = lambda x, y: -4 <= x <= 6 and -3 <= y <= 5
    for x in range(-4, 7):
        for y in range(-3, 6):
            if (x - 2 * y) % 5 == 0 and all(inside(x + a, y + b) for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1))):
                f.path(f"M{X(x) - 11} {Y(y) - 33}h22v22h22v22h-22v22h-22v-22h-22v-22h22z", "wash" if (x, y) == (0, 0) else "h")
    for x in range(-4, 7):
        for y in range(-3, 6):
            f.dot(X(x), Y(y), "a" if (x - 2 * y) % 5 == 0 else "c", 3.6 if (x - 2 * y) % 5 == 0 else 2)
    f.path(f"M{X(0)} {Y(0)}L{X(2)} {Y(1)}L{X(1)} {Y(3)}L{X(-1)} {Y(2)}Z")

# ---------------------------------------------------------------- Which rings with a square root of a negative number allow division?
folder("dev.ring.quadratic.discs.fill-the-holes")


def grid(f, n, fine, cx, cy, u, w, h, r=2.6):
    """The points of the grid of sqrt(-n) in a window of w by h units around (cx, cy), with discs of radius 1."""
    s = math.sqrt(n)
    P = [(x, y * s) for x in range(-9, 10) for y in range(-9, 10)]
    if fine:
        P += [(x + .5, (y + .5) * s) for x, y0 in P for y in [round(y0 / s)]]
    P = [(x, y) for x, y in P if abs(x) <= w + 1e-6 and abs(y) <= h + 1e-6]
    for x, y in P:
        f.raw(f'<circle class="h" fill="none" cx="{df.n1(cx + u * x)}" cy="{df.n1(cy - u * y)}" r="{u}"/>')
    for x, y in P:
        f.dot(cx + u * x, cy - u * y, "a", r)


with Fig("three", 200) as f:
    grid(f, 3, False, 128, 100, 32, 2, 1.8, 3.6)
    for x in (-1.5, -.5, .5, 1.5):
        for y in (-.5, .5):
            f.dot(128 + 32 * x, 100 - 32 * y * math.sqrt(3), "c", 3.6)

with Fig("triangle", 196) as f:
    s, h = 100, 100 * math.sqrt(11) / 2
    O, A, W = (78, 180), (178, 180), (128, 180 - h)
    M = (128, 180 - s * 10 / (4 * math.sqrt(11)))
    f.path(f"M{O[0]} {O[1]}L{A[0]} {A[1]}L{W[0]} {df.n1(W[1])}Z")
    foot = lambda P, Q: ((P[0] + Q[0]) / 2, (P[1] + Q[1]) / 2)
    for P in (O, A, W):
        f.line(*M, *P)
    for P, Q in ((O, A), (A, W), (W, O)):
        f.line(*M, *foot(P, Q), "h")
    for P in (O, A, W):
        f.dot(*P)
    f.dot(*M, "c")
    f.text(64, 185, "0"); f.text(194, 185, "1"); f.text(146, 22, "_w_")

with Fig("five", 344) as f:
    for i, (n, fine) in enumerate(((1, False), (2, False), (3, True), (7, True), (11, True), (15, True))):
        cx, cy = 66 + 124 * (i % 2), 50 + 114 * (i // 2)
        s = math.sqrt(n)
        high = 1.0 if n == 1 else s * (1 if n < 7 else .5)
        grid(f, n, fine, cx, cy, 15, 1.6, high + .01, 1.8)
        if n == 15:
            f.dot(cx + 7.5, cy - 15 * 14 / (4 * s), "c", 2.4)
        f.text(cx, cy + 15 * (high + 1) + 15, f"√−{n}", size=12)

# ---------------------------------------------------------------- Can one walk to infinity on the Gaussian primes?
folder("dev.ring.gauss.holes.walk-to-infinity")


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, int(n ** .5) + 1))


def gaussian_prime(x, y):
    x, y = abs(x), abs(y)
    return is_prime(x + y) and (x + y) % 4 == 3 if x * y == 0 else is_prime(x * x + y * y)


with Fig("island", 256) as f:
    seen, todo = {(1, 1)}, [(1, 1)]
    while todo:
        x, y = todo.pop()
        for z in it.product((x - 1, x, x + 1), (y - 1, y, y + 1)):
            if z not in seen and gaussian_prime(*z):
                seen.add(z); todo.append(z)
    assert len(seen) == 100 and max(x * x + y * y for x, y in seen) == 137
    for x, y in it.product(range(-31, 32), repeat=2):
        if x * x + y * y <= 1000 and gaussian_prime(x, y):
            f.dot(128 + 3.9 * x, 128 - 3.9 * y, "a" if (x, y) in seen else "b", 1.9)

with Fig("gap", 52) as f:
    f.path("M8 22H248", "h")
    for i, n in enumerate(range(83, 104)):
        x = 18 + 11 * i
        if is_prime(n):
            f.dot(x, 22, "a", 3.6)
            f.text(x, 44, str(n), size=11)

with Fig("around", 190) as f:
    f.path("M8 24H92", "h"); f.path("M164 24H248", "h")
    for x in (16, 38, 60, 88, 168, 192, 218, 240):
        f.dot(x, 24, "a", 3.6)
    f.path("M34 116a34 28 0 1 0 68 0a34 28 0 1 0 -68 0", "wash")
    for x, y in ((10, 122), (22, 98), (36, 78), (62, 70), (90, 74), (108, 92), (122, 112)):
        f.dot(x, y, "a", 3.6)
    f.path("M10 122L22 98L36 78L62 70L90 74L108 92L122 112")
    f.raw('<path class="wash" fill-rule="evenodd" d="M132 116a56 54 0 1 0 112 0a56 54 0 1 0 -112 0M158 116a30 28 0 1 0 60 0a30 28 0 1 0 -60 0"/>')
    for x, y in ((180, 108), (194, 122), (200, 104), (176, 126)):
        f.dot(x, y, "a", 3.6)
    f.path("M176 126L180 108L200 104L194 122")

# ---------------------------------------------------------------- What does a map of rings do to the points?
folder("dev.ring.spec.map.make-twelve-zero")
PR = [2, 3, 5, 7, 11, 13]

with Fig("cut", 226) as f:
    X = lambda i: 24 + 36 * i
    f.box(8, 40, 240, 12, "wash", 6); f.text(128, 30, "ℤ")
    for i, p in enumerate(PR):
        f.dot(X(i), 74); f.text(X(i), 98, str(p))
    f.text(238, 78, "…")
    f.path("M42 106V126", "l"); f.path("M38 120L42 126L46 120", "l")
    f.path("M160 106V126", "l"); f.path("M156 120L160 126L164 120", "l")
    f.text(42, 146, "ℤ/12"); f.text(160, 146, "ℤ[1/12]")
    f.box(78, 162, 170, 12, "wash", 6)
    for i, p in enumerate(PR):
        f.dot(X(i), 192, "a" if i > 1 else "c"); f.text(X(i), 216, str(p))
    f.text(238, 196, "…")

with Fig("curve", 186) as f:
    X = lambda i: 24 + 36 * i
    f.line(8, 148, 200, 148, "h")
    # over 2 a fold, over 3, 7 and 11 one point, over 5 and 13 two
    f.path(f"M{X(0)} 60C{X(0) + 14} 34 {X(1) - 14} 34 {X(1)} 60C{X(1) + 10} 78 {X(2) - 12} 92 {X(2)} 92"
           f"S{X(3) - 10} 78 {X(3)} 60C{X(3) + 12} 40 {X(4) - 12} 40 {X(4)} 60C{X(4) + 10} 78 {X(5) - 14} 92 {X(5)} 92H{X(5) + 10}", "l")
    f.path(f"M{X(0)} 60C{X(0) + 14} 86 {X(1) - 14} 86 {X(1)} 60C{X(1) + 10} 42 {X(2) - 12} 28 {X(2)} 28"
           f"S{X(3) - 10} 42 {X(3)} 60C{X(3) + 12} 80 {X(4) - 12} 80 {X(4)} 60C{X(4) + 10} 42 {X(5) - 14} 28 {X(5)} 28H{X(5) + 10}", "l")
    for i, p in enumerate(PR):
        f.dot(X(i), 148); f.text(X(i), 172, str(p))
        if p % 4 == 1:
            f.dot(X(i), 28); f.dot(X(i), 92)
        else:
            f.dot(X(i), 60, "a", 4.6 if p == 2 else 7)
        f.line(X(i), 108, X(i), 138, "h")
    f.text(238, 64, "ℤ[_i_]"); f.text(238, 152, "ℤ")

# ---------------------------------------------------------------- What does ab = 0 say about the shape of the points?
folder("dev.ring.spec.minimal.two-that-meet")

with Fig("cross", 170) as f:
    at = lambda t, s: (20 + 36 * t, 78 + s * (t - 2.5) * 22)
    for s in (1, -1):
        f.line(*at(-.3, s), *at(5.6, s), "l")
    for t, p in ((0, 2), (1, 3), (4, 7), (5, 11)):
        for s in (1, -1):
            x, y = at(t, s)
            f.dot(x, y); f.text(x, y + (-12 if (t - 2.5) * s < 0 else 20), str(p))
    f.dot(*at(2.5, 1), "a", 6); f.text(at(2.5, 1)[0], 104, "5")

with Fig("hidden", 74) as f:
    f.line(8, 34, 240, 34, "l")
    for i, p in enumerate(PR):
        x = 24 + 38 * i
        f.dot(x, 34); f.text(x, 62, str(p))
    f.path("M89 34a11 11 0 1 0 22 0a11 11 0 1 0 -22 0", "x")
    f.text(100, 14, "_X_")

# ---------------------------------------------------------------- What does the space of Z[X] look like?
folder("dev.ring.spec.surface.where-curves-meet")

with Fig("surface", 292) as f:
    PS = [2, 3, 5, 7, 13]
    X = {p: 26 + 44 * i for i, p in enumerate(PS)}
    Y = lambda r: 248 - 14 * r
    TOP = {3: 176, 7: 120}
    curves = [lambda p: [0], lambda p: [5 % p], lambda p: [7 % p],
              lambda p: [r for r in range(p) if (r * r + 1) % p == 0] or ["thick"]]
    y = lambda p, r: TOP[p] if r == "thick" else Y(r)
    for p in PS:
        f.line(X[p], 258, X[p], 40, "h")
        f.text(X[p], 282, str(p))
    f.line(8, 264, 244, 264, "l")

    def through(pts):
        d = f"M{n1(pts[0][0] - 14)} {n1(pts[0][1])}L{n1(pts[0][0])} {n1(pts[0][1])}"
        for (x, u), (z, v) in zip(pts, pts[1:]):
            d += f"C{n1(x + 20)} {n1(u)} {n1(z - 20)} {n1(v)} {n1(z)} {n1(v)}"
        return d + f"H{n1(pts[-1][0] + 14)}"

    n1 = df.n1
    for c in curves[:3]:
        f.path(through([(X[p], y(p, c(p)[0])) for p in PS]), "l")
    for k in (0, -1):
        f.path(through([(X[p], y(p, curves[3](p)[k])) for p in PS]), "x")
    for p in PS:
        on = [y(p, r) for c in curves for r in c(p)]
        for r in range(p):
            f.dot(X[p], Y(r), "a" if Y(r) in on else "c", 2.8 if Y(r) in on else 2.2)
            if on.count(Y(r)) > 1:
                f.path(f"M{X[p] - 6.5} {Y(r)}a6.5 6.5 0 1 0 13 0a6.5 6.5 0 1 0 -13 0", "l")
        if p in TOP:
            f.dot(X[p], TOP[p], "a", 6)
    f.text(218, Y(0) + 4, "_X_", "start", 12); f.text(218, Y(5) - 9, "_X_ − 5", "start", 12)
    f.text(218, Y(7) + 4, "_X_ − 7", "start", 12); f.text(218, Y(8) - 8, "_X_² + 1", "start", 12)

# ---------------------------------------------------------------- If one generator is enough near every point, is one enough?
folder("dev.ring.near.twist.one-for-all")

with Fig("pieces", 150) as f:
    f.box(10, 26, 150, 84, "wash", 40)
    f.path("M136 26H206a40 42 0 0 1 0 84H136a40 42 0 0 1 0 -84", "l")
    f.text(56, 73, "2"); f.text(208, 73, "1 + √−5", size=13)
    f.arrow(110, 68, 152, 68, 0, "l", (0, 0)); f.text(131, 58, "_c_")
    f.text(62, 134, "divide by 2", size=12); f.text(196, 134, "divide by 3", size=12)

with Fig("strip", 220) as f:
    cx, cy, r, h = 128, 108, 66, 22
    f.path(f"M{cx - r} {cy}a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-2 * r} 0", "h")
    for k in range(24):
        t = 2 * math.pi * k / 24
        x, y = cx + r * math.cos(t), cy - r * math.sin(t)
        u, v = h * math.cos(t / 2), -h * math.sin(t / 2)
        f.line(x - u, y - v, x + u, y + v, "l")
        f.dot(x + u, y + v, "a", 2.8)

# ---------------------------------------------------------------- How many generators does an ideal need?
folder("dev.ring.near.complete.name-any-element")

with Fig("pins", 176) as f:
    for x, zero, name in ((44, False, "(2, 1 + √−5)"), (128, True, "(3, 1 + √−5)"), (212, False, "(3, 1 − √−5)")):
        f.line(x, 18, x, 130, "l")
        f.line(x - 7, 100, x + 7, 100, "l"); f.text(x + 16, 104, "0", size=12)
        f.dot(x, 100 if zero else 48, "c" if zero else "a", 5)
        f.text(x, 158, name, size=11)
    f.line(8, 136, 248, 136, "h")

# ---------------------------------------------------------------- What can a matrix with E² = E look like?
folder("dev.ring.near.idempotent.both-ranks")

with Fig("stroke", 170) as f:
    f.line(14, 132, 236, 58, "l"); f.text(236, 48, "image", "end", 13)
    f.line(60, 14, 100, 154, "h"); f.text(56, 28, "kernel", "end", 13)
    # the origin is the common point of the two lines
    s = 132 + 14 * 74 / 222
    ox = (s - 14 + 60 * 3.5) / (3.5 + 74 / 222); oy = 14 + (ox - 60) * 3.5
    f.dot(ox, oy, "a", 3.6)
    vx, vy = 168, 46
    # the projection along the kernel: v + m (40, 140) on the image line
    m = (s - vy - 74 / 222 * vx) / (140 + 74 / 222 * 40)
    px, py = vx + 40 * m, vy + 140 * m
    assert abs(py - (s - 74 / 222 * px)) < 1e-6
    f.arrow(ox, oy, vx, vy, 0, "l", (5, 5)); f.arrow(ox, oy, px, py, 0, "l", (5, 5))
    f.arrow(vx, vy, px, py, 0, "x", (3, 5))
    f.dot(vx, vy, "c"); f.dot(px, py)
    f.text(vx - 4, vy - 10, "_v_"); f.text(px + 8, py + 20, "_Ev_")
