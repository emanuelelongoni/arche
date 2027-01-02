"""Draw the figures of the readings on primes in the plane, spectra and local properties.

    python3 tools/reading_figures_spectra.py
"""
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
