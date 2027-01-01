"""Draw the figures of the readings on equations and root signs. What the figures state is computed.

    python3 tools/reading_figures_radical.py
"""
import cmath
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig
W = cmath.exp(2j * math.pi / 3)


def folder(name):
    df.HERE = READINGS / f"dev.fld.radical.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- the six values of Lagrange's sum
folder("cubic.six-and-two")
U, V = (3 + 5**0.5) / 2, (3 - 5**0.5) / 2
roots = [U + V, W**2 * U + W * V, W * U + W**2 * V]
assert all(abs(x**3 - 3 * x - 18) < 1e-9 for x in roots)
with Fig("triangles", 224) as f:
    at = lambda z: (118 + 11.5 * z.real, 112 - 11.5 * z.imag)
    f.path("M8 112H248M118 6V218", "h")
    for r, name, k in ((3 * U, "_u_", "l"), (3 * V, "_v_", "h")):
        ps = [at(r * W**j) for j in range(3)]
        f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in ps) + "Z", k)
        for j, (x, y) in enumerate(ps):
            f.dot(x, y, "a" if k == "l" else "b")
        x, y = ps[0]
        f.text(x + 9, y - 8, name, "start", size=16)
        if k == "l":
            f.text(ps[1][0] - 9, ps[1][1] + 2, "_ωu_", "end", size=16)
            f.text(ps[2][0] - 9, ps[2][1] + 8, "_ω_²_u_", "end", size=16)
    u = roots[0] + W * roots[1] + W**2 * roots[2]
    assert abs(u - 3 * U) < 1e-9

# ---------------------------------------------------------------- three lines
folder("step.more-symmetries")
with Fig("lines", 190) as f:
    for i, (name, by) in enumerate((("1", "stays"), ("∛2", "times _ω_"), ("∛4", "times _ω_²"))):
        x = 48 + 80 * i
        f.line(x, 34, x, 136)
        f.text(x, 22, name, size=16)
        f.dot(x, 85, "c", 4)
        f.dot(x, 52, "a")
        f.text(x, 162, by, size=15)
    f.text(88, 90, "+", size=17); f.text(168, 90, "+", size=17)

# ---------------------------------------------------------------- two ladders
folder("tower.out-and-back")
with Fig("ladders", 214) as f:
    order = [8, 4, 2, 1]
    names = ["ℚ", "√2", "√(1+√2)", "√(1−√2)"]
    for k, (n, s) in enumerate(zip(order, names)):
        y = 186 - 50 * k
        f.line(10, y, 124, y); f.line(166, y, 246, y)
        f.text(67, y - 8, s, size=16)
        f.text(206, y - 8, str(n), size=16)
    for x in (10, 124, 166, 246):
        f.line(x, 26, x, 200, "h")

# ---------------------------------------------------------------- the circle, and the first step that reaches L
folder("real.no-shortcut")
with Fig("circle", 236) as f:
    cx, cy, r = 128, 100, 84
    f.raw(f'<circle class="h" cx="{cx}" cy="{cy}" r="{r}"/>')
    f.path(f"M22 {cy}H234M22 214H234", "h")
    for d in (40, 160, 280):
        z = cmath.exp(1j * math.radians(d))
        assert abs((2 * z.real) ** 3 - 6 * z.real + 1) < 1e-9
        x, y = cx + r * z.real, cy - r * z.imag
        f.line(cx, cy, x, y)
        f.line(x, y, x, 214, "h")
        f.dot(x, y, "a"); f.dot(x, 214, "b")
        f.text(x + (12 if z.real > 0.5 else -10 if z.real < 0 else 10), y + (-6 if z.imag > 0 else 14), f"{d}°", "start" if z.real > 0 else "end", size=14)
with Fig("first", 204) as f:
    f.line(78, 60, 78, 158); f.path("M178 26V112", "l")
    f.line(78, 158, 178, 112, "h"); f.line(78, 60, 178, 26, "h")
    for x, y, s, a in ((78, 158, "_F_", "end"), (78, 60, "_L_", "end"), (178, 112, "_E_", "start"), (178, 26, "_LE_ = _E_(_b_)", "start")):
        f.dot(x, y, "a")
        f.text(x + (-12 if a == "end" else 12) if s != "_LE_ = _E_(_b_)" else x, y + 5 if s != "_LE_ = _E_(_b_)" else y - 10, s, a if s != "_LE_ = _E_(_b_)" else "middle", size=16)
    f.text(66, 114, "_p_", "end", size=15); f.text(190, 74, "_p_", "start", size=15)
    f.text(128, 194, "all fields are real", size=14)

# ---------------------------------------------------------------- the curve and three heights
folder("fifth.three-neighbours")
with Fig("curve", 236) as f:
    X, Y = lambda x: 122 + 50 * x, lambda y: 100 - 6.4 * y
    f.path("M10 100H246M122 6V230", "h")
    pts = [(-2.06 + 4.04 * i / 120) for i in range(121)]
    g = lambda x: x**5 - 5 * x
    pts = [x for x in pts if -20 < g(x) < 14.5]
    f.path("M" + "L".join(f"{X(x):.1f} {Y(g(x)):.1f}" for x in pts), "l")
    for y, n in ((-1, 3), (-3, 3), (-12, 1)):
        f.path(f"M10 {Y(y):.1f}H246", "h")
        zs = []
        for i in range(4000):
            a, b = -2.4 + 4.8 * i / 4000, -2.4 + 4.8 * (i + 1) / 4000
            if (g(a) - y) * (g(b) - y) <= 0:
                zs.append((a + b) / 2)
        assert len(zs) == n
        for z in zs:
            f.dot(X(z), Y(y), "a" if n == 3 else "b", 4)
    f.text(238, Y(-1) - 4, "−1", size=13); f.text(238, Y(-3) + 14, "−3", size=13); f.text(238, Y(-12) + 14, "−12", size=13)

# ---------------------------------------------------------------- the wheel
folder("prime.three-is-forbidden")
with Fig("wheel", 226) as f:
    at = lambda k: (124 + 82 * math.cos(2 * math.pi * k / 5), 112 - 82 * math.sin(2 * math.pi * k / 5))
    f.raw('<circle class="h" cx="124" cy="112" r="82"/>')
    for k in range(1, 5):
        f.arrow(*at(k), *at(2 * k % 5), bend=10)
    for k in range(5):
        x, y = at(k)
        f.dot(x, y, "b" if k == 0 else "a", 5.4)
        a = 2 * math.pi * k / 5
        f.text(x + 17 * math.cos(a), y - 17 * math.sin(a) + 5, str(k), size=16)
