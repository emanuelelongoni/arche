"""Draw the figures of the readings on extensions of modules. What the figures state is computed.

    python3 tools/reading_figures_glue.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / f"dev.mod.glue.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- six rules in the plane
folder("one-rule.sixfold-is-two")
with Fig("plane", 262) as f:
    at = lambda n, k: (58 + 28 * n, 40 + 32 * k)
    for n in range(6):
        for k in range(7):
            f.dot(*at(n, k), "x", 1.8)
    for a in range(6):
        f.line(*at(0, 0), *at(a, 6), "l" if a == 2 else "h")
    for a in range(6):
        g = math.gcd(a, 6)
        for j in range(1, g):
            assert a * j % g == 0 and 6 * j % g == 0
            f.dot(*at(a * j // g, 6 * j // g), "c", 4.6)
        f.dot(*at(a, 6), "a")
        f.text(at(a, 6)[0], at(a, 6)[1] + 22, str(a), size=14)
    f.dot(*at(0, 0), "a")
    f.text(at(0, 0)[0], 26, "0", size=16)
    f.arrow(43, 118, *at(1, 3), -6, "h", cut=(2, 7)); f.text(42, 121, "1 − 3_x_", "end", 14)

# ---------------------------------------------------------------- heights are added
folder("sum.where-did-they-go")
with Fig("steps", 188) as f:
    for i, (a, name) in enumerate(((2, "6_x_ = 2"), (3, "6_y_ = 3"), (5, "6_z_ = 5"))):
        x0 = 8 + 84 * i
        for fl in range(3):
            f.line(x0, 150 - 60 * fl, x0 + 72, 150 - 60 * fl, "h")
        for k in range(6):
            h = a * k % 6 / 6
            for fl in (0, 1):
                f.dot(x0 + 6 + 12 * k, 150 - 60 * (h + fl), "a" if h + fl == 0 else "c", 3.6)
        f.text(x0 + 36, 176, name, size=14)

# ---------------------------------------------------------------- three buildings
folder("six.spiral-staircase")
with Fig("one", 262) as f:
    at = lambda h, k: (128 + 74 * math.sin(math.pi * k / 2 + 0.35), 200 - 68 * h + 22 * math.cos(math.pi * k / 2 + 0.35))
    for fl in range(3):
        f.raw(f'<ellipse class="h" cx="128" cy="{200 - 68 * fl}" rx="74" ry="22"/>')
        f.text(30, 205 - 68 * fl, str(fl), size=15)
    f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in (at(j / 4, j % 4) for j in range(9))), "l")
    for j in range(9):
        f.dot(*at(j / 4, j % 4), "a", 4.4)
    for k, (dx, dy) in enumerate(((0, 20), (15, 5), (0, -11), (-15, 5))):
        x, y = at(k / 4, k)
        f.text(x + dx, y + dy, str(k), size=15)
with Fig("stairs", 232) as f:
    for i, (a, name) in enumerate(((1, "_k_/4"), (2, "_k_/2"), (0, "0"))):
        cx = 45 + 84 * i
        at = lambda h, k: (cx + 30 * math.sin(math.pi * k / 2 + 0.35), 176 - 62 * h + 9 * math.cos(math.pi * k / 2 + 0.35))
        for fl in range(3):
            f.raw(f'<ellipse class="h" cx="{cx}" cy="{176 - 62 * fl}" rx="30" ry="9"/>')
        if a:
            for start in ((0,) if a == 1 else (0, 2)):
                pts = [at(j * a / 4, (start + j) % 4) for j in range(8 // a + 1)]
                f.path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts), "l" if start == 0 else "h")
        else:
            for k in range(4):
                f.line(*at(0, k), *at(2, k), "h" if k else "l")
        for k in range(4):
            for n in range(3):
                h = a * k % 4 / 4 + n
                if h <= 2:
                    second = (a == 2 and round(2 * h - k) % 4) or a == 0 and k
                    f.dot(*at(h, k), "b" if second else "a", 4)
        f.text(cx, 220, name, size=15)

# ---------------------------------------------------------------- relations above, an extension below
folder("one-rule.sixfold-is-two")
with Fig("rows", 146) as f:
    for y, row in ((32, "KPC"), (116, "AEC")):
        for x, n in zip((40, 128, 216), row):
            f.text(x, y + 6, f"_{n}_", size=17)
        for x in (52, 140):
            f.arrow(x, y, x + 64, y, 0, "h", cut=(2, 2))
    f.arrow(40, 46, 40, 100, 0, "l", cut=(2, 2)); f.arrow(128, 46, 128, 100, 0, "l", cut=(2, 2))
    f.line(213, 48, 213, 98, "h"); f.line(219, 48, 219, 98, "h")
    f.text(26, 78, "_u_", size=16); f.text(114, 78, "_w_", size=16)

# ---------------------------------------------------------------- 0 to 48 on two clocks
folder("common.twenty-four")
with Fig("wound", 140) as f:
    X = lambda n: 14 + 228 * n / 48
    f.line(X(0), 60, X(48), 60, "h")
    tops = [n for n in range(49) if n % 6 == 0 and n % 8 == 0]
    assert tops == [0, 24, 48]
    for n in range(0, 49, 6):
        f.line(X(n), 60, X(n), 34, "l")
    for n in range(0, 49, 8):
        f.line(X(n), 60, X(n), 86, "l")
    for n in tops:
        f.dot(X(n), 60, "a")
        f.text(X(n), 106, str(n), size=15)
    f.text(128, 22, "every sixth number", size=14); f.text(128, 134, "every eighth number", size=14)
with Fig("square", 196) as f:
    f.raw('<rect class="h" x="14" y="26" width="228" height="156" rx="8"/>')
    f.raw('<ellipse class="l" cx="98" cy="104" rx="70" ry="52"/><ellipse class="l" cx="158" cy="104" rx="70" ry="52"/>')
    f.raw('<ellipse class="wash" cx="128" cy="104" rx="25" ry="20"/>')
    f.text(62, 109, "_K_ ⊗ _Q_", size=14); f.text(196, 109, "_P_ ⊗ _L_", size=14)
    f.text(128, 109, "_KL_", size=13); f.text(128, 18, "_P_ ⊗ _Q_", size=15)
with Fig("rows", 150) as f:
    xs = (40, 128, 216)
    for r, (y, n) in enumerate(((36, "_K_"), (118, "_P_"))):
        for x, m in zip(xs, "ABC"):
            f.text(x, y + 5, f"{n} ⊗ _{m}_", size=15)
        k = "l" if r == 0 else "h"
        f.arrow(66, y, 102, y, 0, "h", cut=(2, 2)); f.arrow(154, y, 190, y, 0, "h", cut=(2, 2))
    for x in xs:
        f.arrow(x, 46, x, 104, 0, "l" if x == 128 else "h", cut=(2, 2))
    f.arrow(206, 24, 140, 24, 10, "l", cut=(2, 2)); f.arrow(120, 130, 52, 130, -10, "l", cut=(2, 2))

# ---------------------------------------------------------------- three layers
folder("towers.three-layers")
with Fig("tower", 176) as f:
    for i, s in enumerate(("0, 4", "2, 6", "1, 3, 5, 7")):
        y = 126 - 46 * i
        f.raw(f'<rect class="{"wash" if i == 1 else "h"}" x="70" y="{y}" width="116" height="40" rx="6"/>')
        f.text(128, y + 26, s, size=16)
    f.path("M58 82H46V166H58", "l"); f.path("M198 34H210V120H198", "l")
    f.text(36, 129, "ℤ/4", "end", 14); f.text(220, 81, "ℤ/4", "start", 14)
with Fig("ladder", 154) as f:
    for i in range(3):
        x = 44 + 84 * i
        for j in range(4):
            f.dot(x, 24 + 32 * j, "a" if j % 2 == 0 else "c", 4.4)
            f.text(x - 12 if i == 0 else x + 12, 29 + 32 * j, str(j), "end" if i == 0 else "start", 14) if i != 1 else None
        if i < 2:
            for j in range(4):
                f.arrow(x + 4, 24 + 32 * j, x + 72, 24 + 32 * (2 * j % 4), 0, "l" if j % 2 else "h", cut=(3, 8))

# ---------------------------------------------------------------- horizontal lines
folder("corner.find-the-shear")
with Fig("plane", 206) as f:
    f.arrow(128, 194, 128, 12, 0, "h", cut=(0, 0)); f.text(142, 20, "_t_", size=16); f.text(246, 122, "_s_", size=16)
    for j in (-2, -1, 1, 2):
        f.line(16, 104 - 36 * j, 236, 104 - 36 * j, "h")
    f.line(16, 104, 236, 104, "l")
    f.arrow(70, 68, 190, 68, 0, "l", cut=(8, 8)); f.dot(70, 68, "b"); f.dot(190, 68, "b")
    f.dot(128, 104, "a")

# ---------------------------------------------------------------- the cube of extensions
folder("among-groups.commutative-sum")
with Fig("cube", 218) as f:
    at = lambda p, q, c: (42 + 104 * p + 56 * c, 188 - 104 * q - 40 * c)
    V = [(p, q, c) for p in (0, 1) for q in (0, 1) for c in (0, 1)]
    for v in V:
        for i in range(3):
            if not v[i]:
                w = tuple(1 if j == i else x for j, x in enumerate(v))
                f.line(*at(*v), *at(*w), "h")
    for v in V:
        two = sum((r * v[0] + s * v[1] + r * s * v[2]) % 2 == 0 for r in (0, 1) for s in (0, 1))
        f.dot(*at(*v), "c" if v[2] else "a", 5.4)
        name = {(1, 1): "_H_", (3, 1): "_D_"}.get((two, v[2]), "")
        if name:
            f.text(at(*v)[0] + 15, at(*v)[1] - 7, name, size=16)

# ---------------------------------------------------------------- the two full pages
df.HERE = READINGS.parent / "drills/figures"
with Fig("mirror-grids", 176) as f:
    for i, half in enumerate((0, 0.5)):
        cx = 62 + 132 * i
        f.line(cx, 10, cx, 166, "h")
        for m in range(-2, 3):
            for n in range(-3, 4):
                y = 88 - 34 * (n + (half if m % 2 else 0))
                if 12 < y < 164:
                    f.dot(cx + 24 * m, y, "a" if m == 0 else "c" if abs(m) == 1 else "x", 4.6 if abs(m) < 2 else 2.4)
        f.text(cx - 9, 84, "0", "end", 14)
with Fig("drawer-subgroups", 104) as f:
    for i, g in enumerate(((0, 1), (2, 1), (2, 0))):
        sub = {(g[0] * k % 8, g[1] * k % 4) for k in range(8)}
        assert len(sub) == 4
        for x in range(8):
            for y in range(4):
                on = (x, y) in sub
                f.dot(8 + 84 * i + 10 * x, 60 - 14 * y, "a" if on else "x", 4 if on else 1.8)
        f.text(43 + 84 * i, 92, str(g), size=14)
