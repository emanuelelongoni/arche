"""Draw the figures of the readings on modules under other rings and on lifts. Positions are computed from the numbers they show.

    python3 tools/reading_figures_modules.py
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


def around(x, y, r, part):
    """The place at this part of a whole turn, from the top and clockwise."""
    a = 2 * math.pi * part
    return x + r * math.sin(a), y - r * math.cos(a)


# ---------------------------------------------------------------- rules on finite groups
folder("dev.mod.scalars.rules.endless-factorials")
short = [sum(math.factorial(k) for k in range(m)) for m in range(1, 6)]
assert short == [1, 2, 4, 10, 34]
with Fig("clocks", 190) as f:
    for x, m in ((46, 3), (128, 4), (210, 5)):
        n, s = math.factorial(m), short[m - 1]
        ring(f, x, 46, 32)
        for h in range(0, n, max(1, n // 24)):
            f.line(*around(x, 46, 29 if n > 6 else 27, h / n), *around(x, 46, 32, h / n), "h")
        u, v = around(x, 46, 26, s / n)
        f.line(x, 46, u, v)
        f.dot(u, v, "b", 4)
        f.text(x, 98, str(n))
    X = lambda v: 16 + v * 6.4
    f.line(X(0), 148, 248, 148, "h")
    for v in [0] + short[2:]:
        f.dot(X(v), 148, "b" if v else "c", 4)
        f.text(X(v), 174, str(v))
    f.arrow(X(4), 148, X(10), 148, -16, cut=(5, 6))
    f.arrow(X(10), 148, X(34), 148, -26, cut=(5, 6))

# ---------------------------------------------------------------- room for a quarter turn
folder("dev.mod.scalars.change.room-for-a-quarter-turn")
with Fig("nine", 196) as f:
    p = lambda a, b: (76 + 52 * a, 150 - 52 * b)
    f.line(*p(-0.6, 0), *p(2.6, 0), "h")
    f.line(*p(0, -0.6), *p(0, 2.6), "h")
    for a in range(3):
        for b in range(3):
            f.dot(*p(a, b), "a" if b == 0 else "b" if a == 0 else "c", 5)
    for a in (1, 2):
        f.arrow(*p(a, 0), *p(0, a), 14 * a, "h")
        f.text(p(a, 0)[0], 176, str(a))
    f.text(p(0, 0)[0] - 13, 172, "0")
    f.text(p(0, 1)[0] - 17, p(0, 1)[1] + 6, "_i_")
    f.text(p(0, 2)[0] - 20, p(0, 2)[1] + 6, "2_i_")
with Fig("twenty-five", 218) as f:
    p = lambda a, b: (44 + 42 * a, 186 - 42 * b)
    dark = {(2 * k % 5, k) for k in range(5)}
    green = {(3 * k % 5, k) for k in range(5)}
    for a, b in dark:
        assert ((-b) % 5, a) == (2 * a % 5, 2 * b % 5)
    for a, b in green:
        assert ((-b) % 5, a) == (3 * a % 5, 3 * b % 5)
    assert dark & green == {(0, 0)}
    for a in range(5):
        for b in range(5):
            q = (a, b)
            if q == (0, 0):
                f.dot(*p(a, b), "b", 8)
                f.dot(*p(a, b), "a", 4.6)
            else:
                f.dot(*p(a, b), "a" if q in dark else "b" if q in green else "h", 5.4 if q in dark | green else 2)
    f.text(p(0, 0)[0], 210, "0")
    f.text(p(2, 1)[0] + 6, p(2, 1)[1] + 21, "2 + _i_", size=14)
    f.text(p(3, 1)[0] + 8, p(3, 1)[1] + 21, "3 + _i_", size=14)

# ---------------------------------------------------------------- the culprit
folder("dev.mod.scalars.lost.four-goes-missing")
with Fig("culprit", 132) as f:
    X = lambda v: 14 + v * 9
    f.line(6, 82, 250, 82, "h")
    for v in range(0, 26):
        f.dot(X(v), 82, "a" if v % 6 == 0 else "h", 5 if v % 6 == 0 else 1.8)
        if v % 6 == 0:
            f.text(X(v), 108, str(v))
    f.dot(X(3), 82, "x", 5)
    f.text(X(3), 108, "3")
    assert 8 * 3 == 24
    f.arrow(X(3), 82, X(24), 82, -60, cut=(8, 9))
    f.text(X(13.5), 42, "8 times")

# ---------------------------------------------------------------- one value
folder("dev.mod.scalars.watts.one-value")
with Fig("stairs", 176) as f:
    xs = (38, 128, 214)
    for x, s in zip(xs, ("_R_", "sums of _R_", "_M_")):
        f.text(x, 28, s)
    for x, k in zip(xs, "acc"):
        f.box(x - 24, 104, 48, 40, "wash", 12)
        f.dot(x, 124, k, 5)
    for x in xs:
        f.arrow(x, 34, x, 104, 0, "h", cut=(6, 6))
    f.text(xs[0] + 13, 74, "_F_")
    for a, b in zip(xs, xs[1:]):
        f.arrow(a, 124, b, 124, 0, cut=(28, 28))
    f.text(xs[0], 168, "_P_")
    f.text(xs[2], 168, "_F_(_M_)")

# ---------------------------------------------------------------- one module and its ring
folder("dev.mod.scalars.one-module.forget-the-operator")
with Fig("detour", 168) as f:
    M, R, N = (44, 116), (128, 34), (212, 116)
    for (x, y), s, dy in ((M, "_M_", 40), (R, "_R_", 0), (N, "_M_", 40)):
        f.box(x - 28, y - 22, 56, 44, "wash", 14)
        f.dot(x, y, "a", 5)
        f.text(x + (44 if not dy else 0), y + (dy or 6), s)
    f.text(M[0], M[1] - 9, "_v_", size=15)
    f.text(R[0], R[1] - 8, "1", size=15)
    f.text(N[0], N[1] - 9, "_m_", size=15)
    f.arrow(*M, *R, 0, cut=(32, 34))
    f.arrow(*R, *N, 0, cut=(34, 32))
    f.arrow(*M, *N, 0, "h", cut=(32, 32))
    f.text(68, 72, "_u_")
with Fig("clouds", 232) as f:
    # Above: polynomials, the sheet, back. Below: triangular, multiples of 1, all.
    f.box(12, 34, 44, 44, "wash", 20)
    f.dot(34, 56, "a", 5)
    f.text(34, 48, "_T_", size=14)
    f.box(164, 14, 84, 84, "wash", 32)
    f.arrow(58, 46, 164, 46, -12, cut=(4, 5))
    f.arrow(164, 66, 58, 66, -12, cut=(5, 4))
    f.text(34, 104, "polynomials", size=14)
    f.text(206, 60, "243", size=15)
    f.box(8, 140, 60, 60, "wash", 24)
    f.box(116, 156, 28, 28, "wash", 13)
    f.dot(130, 170, "a", 5)
    f.box(172, 132, 76, 76, "wash", 30)
    f.arrow(68, 170, 116, 170, 0, cut=(4, 4))
    f.arrow(144, 170, 172, 170, 0, cut=(4, 4))
    f.text(38, 224, "triangular", size=14)
    f.text(130, 204, "1", size=14)
    f.text(210, 175, "all", size=15)

# ---------------------------------------------------------------- new solutions
folder("dev.mod.lost.solutions.four-on-the-circle")
with Fig("three", 182) as f:
    xs = (30, 100, 194)
    y = 76
    f.dot(xs[0], y, "a", 5)
    f.dot(xs[1], y, "a", 5)
    ring(f, xs[2], y, 38)
    for k in range(4):
        # 0 at the left, where the arrow comes in.
        a = math.pi + k * math.pi / 2
        x, v = xs[2] + 38 * math.cos(a), y + 38 * math.sin(a)
        f.dot(x, v, "c" if k else "a", 5)
    f.arrow(xs[0], y, xs[1], y, 0)
    f.arrow(xs[1], y, xs[2] - 38, y, 0)
    for x, s in zip(xs, ("whole", "fractions", "modulo 1")):
        f.text(x, 162, s, size=15)
    f.text(xs[0], y - 13, "0")
    f.text(xs[1], y - 13, "0")
    f.text(xs[2] - 24, y + 6, "0")
    f.text(xs[2], y - 48, "¼", size=17)
    f.text(xs[2] + 53, y + 6, "½", size=17)
    f.text(xs[2], y + 60, "¾", size=17)

# ---------------------------------------------------------------- lifts and summands
folder("dev.mod.lost.projective.one-multiplication")
with Fig("lift", 184) as f:
    f.box(120, 14, 122, 58, "wash", 22)
    f.box(120, 122, 122, 40, "wash", 18)
    f.box(12, 122, 56, 40, "wash", 18)
    for x in (152, 182, 212):
        f.dot(x, 43, "b" if x == 152 else "c", 5)
        f.arrow(x, 43, 182, 142, 0, "h", cut=(8, 9))
    f.dot(182, 142, "a", 5)
    f.dot(40, 142, "a", 5)
    f.arrow(40, 142, 182, 142, 0, cut=(9, 9))
    f.arrow(40, 142, 152, 43, 0, cut=(9, 9))
    f.text(94, 162, "_u_")
    f.text(228, 48, "_M_")
    f.text(228, 148, "_N_")
    f.text(22, 148, "_P_")
with Fig("ten", 214) as f:
    f.box(15, 5, 82, 34, "wash", 14)
    f.box(15, 5, 38, 190, "wash", 14)
    for h in range(10):
        r, c = h % 5, h % 2
        f.text(34 + 44 * c, 28 + 38 * r, str(h))
    ring(f, 188, 96, 42)
    f.box(171, 32, 34, 128, "wash", 14)
    for h in range(4):
        x, y = around(188, 96, 42, h / 4)
        f.dot(x, y, "a" if h % 2 == 0 else "c", 5)
        u, v = around(188, 96, 24, h / 4)
        f.text(u, v + 6, str(h), size=15)
