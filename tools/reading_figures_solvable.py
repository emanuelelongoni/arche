"""Draw the figures of the readings on solvable groups. What the figures state is computed from the groups they show.

    python3 tools/reading_figures_solvable.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, mul, inv = df.Fig, df.mul, df.inv


def folder(name):
    df.HERE = READINGS / f"dev.grp.solvable.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def generate(*gens):
    new, all_ = [tuple(range(len(gens[0])))], set()
    while new:
        x = new.pop()
        if x not in all_:
            all_.add(x)
            new += [mul(g, x) for g in gens]
    return all_


com = lambda a, b: mul(mul(a, b), mul(inv(a), inv(b)))
derived = lambda g: generate(*{com(a, b) for a in g for b in g})

# ---------------------------------------------------------------- the symmetries of a square modulo the half turn
folder("commutators.order-of-factors")
turn, flip = (1, 2, 3, 0), (0, 3, 2, 1)
D4 = generate(turn, flip)
half = mul(turn, turn)
assert derived(D4) == {(0, 1, 2, 3), half}
with Fig("square", 200) as f:
    power = [(0, 1, 2, 3), turn, half, mul(half, turn)]
    names = {p: n for p, n in zip(power, ("_e_", "_r_", "_r_²", "_r_³"))} | {mul(p, flip): n for p, n in zip(power, ("_s_", "_rs_", "_r_²_s_", "_r_³_s_"))}
    for i, g in enumerate((power[0], turn, flip, mul(turn, flip))):
        x, y = 12 + 122 * (i % 2), 10 + 94 * (i // 2)
        pair = (g, mul(half, g))
        f.box(x, y, 110, 82)
        for j, h in enumerate(pair):
            cx, cy, k = x + 30 + 50 * j, y + 32, 17
            corner = [(cx - k, cy - k), (cx + k, cy - k), (cx + k, cy + k), (cx - k, cy + k)]
            f.path("M" + "L".join(f"{df.n1(a)} {df.n1(b)}" for a, b in corner) + "Z", "h")
            f.dot(*corner[h[0]], "a", 4.4)
            f.dot(*corner[h[1]], "b", 4.4)
            f.text(cx, y + 73, names[h], size=16)

# ---------------------------------------------------------------- the derived series for four and for five books
folder("rounds.four-books")
S4, S5 = generate((1, 0, 2, 3), (1, 2, 3, 0)), generate((1, 0, 2, 3, 4), (1, 2, 3, 4, 0))
with Fig("stairs", 196) as f:
    for g, x in ((S4, 14), (S5, 146)):
        size = []
        for _ in range(4):
            size.append(len(g))
            g = derived(g)
        y, d, level = 30, f"M{x} 30", []
        for i, n in enumerate(size):
            level.append(y)
            d += f"H{x + 25 * (i + 1)}"
            if i < 3 and size[i + 1] < n:
                y += 40
                d += f"V{y}"
        f.path(d)
        for i, n in enumerate(size):
            f.text(x + 25 * i + 12.5, level[i] - 7, str(n), size=15)
    assert size == [120, 60, 60, 60]
    f.text(64, 186, "four books", size=15); f.text(196, 186, "five books", size=15)

# ---------------------------------------------------------------- the plan for two rooms
folder("five-objects.four-switches")
with Fig("and", 176) as f:
    for i, (a, b) in enumerate(((0, 0), (1, 0), (0, 1), (1, 1))):
        y = 34 + 36 * i
        f.text(30, y + 5, ("off, off", "on, off", "off, on", "on, on")[i], size=14)
        for j, (v, s) in enumerate(((a, "α"), (b, "β"), (a, "α⁻¹"), (b, "β⁻¹"))):
            x = 66 + 35 * j
            f.box(x, y - 14, 31, 28, "wash" if v else "h", 8)
            if v:
                f.text(x + 16, y + 5, s, size=15)
        f.text(233, y + 5, "moved" if a and b else "_e_", size=14)

# ---------------------------------------------------------------- opposite corners, a plane with four points, missed layers
folder("maximal.friends-and-layers")
with Fig("blocks", 180) as f:
    p = [(128 + 72 * math.cos(math.pi * k / 3), 90 - 72 * math.sin(math.pi * k / 3)) for k in range(6)]
    f.path("M" + "L".join(f"{df.n1(x)} {df.n1(y)}" for x, y in p) + "Z", "h")
    for k in range(3):
        f.line(*p[k], *p[k + 3])
    for k in range(6):
        f.dot(*p[k], "abc"[k % 3], 6.4)
V = [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)]
three = (1, 2, 0, 3)
with Fig("plane", 172) as f:
    at = {V[0]: (128, 92), V[1]: (128, 26), V[2]: (62, 136), V[3]: (194, 136)}
    for v in V[1:]:
        f.line(*at[V[0]], *at[v], "h")
        w = mul(mul(three, v), inv(three))
        f.arrow(*at[v], *at[w], 30 if (at[v][0] - 128) * (at[w][1] - 92) - (at[v][1] - 92) * (at[w][0] - 128) < 0 else -30)
    for i, v in enumerate(V):
        f.dot(*at[v], "xabc"[i], 5.4)
    f.text(140, 90, "_e_", "start", 16)
    f.text(128, 14, "(1 2)(3 4)", size=14); f.text(56, 160, "(1 3)(2 4)", size=14); f.text(200, 160, "(1 4)(2 3)", size=14)
with Fig("missing", 176) as f:
    A4 = generate(three, V[1])
    chain = [S4, A4, set(V), {V[0]}]
    kinds = [A4, generate((1, 2, 3, 0), (2, 1, 0, 3)), {g for g in S4 if g[3] == 3}]
    for j, M in enumerate(kinds):
        x = 14 + 82 * j
        for i in range(3):
            full = len(chain[i]) // len(chain[i + 1])
            here = len(M & chain[i]) // len(M & chain[i + 1])
            assert here in (1, full)
            f.box(x, 10 + 44 * i, 66, 38, "wash" if here == full else "h", 10)
            if here == full:
                f.text(x + 33, 35 + 44 * i, str(full), size=16)
        f.text(x + 33, 164, f"{len(M)}", size=16)

# ---------------------------------------------------------------- taking a group apart
folder("orders.harmless-numbers")
with Fig("apart", 180) as f:
    f.box(82, 8, 92, 34); f.text(128, 31, "120", size=17)
    f.box(30, 72, 84, 34); f.text(72, 95, "60", size=17)
    f.box(142, 72, 84, 34, "h"); f.text(184, 95, "2", size=17)
    f.arrow(118, 42, 78, 72, 0, cut=(2, 3)); f.arrow(138, 42, 178, 72, 0, cut=(2, 3))
    f.arrow(72, 106, 72, 138, 0, cut=(2, 3))
    f.text(72, 160, "simple", size=16); f.text(184, 130, "solvable", size=16)

# ---------------------------------------------------------------- a ladder with one layer cut off
folder("hall.several-primes")
with Fig("ladder", 184) as f:
    left = 1
    for i in range(3):
        n = len(chain[i]) // len(chain[i + 1])
        y, keep = 12 + 54 * i, n % 2 == 0
        f.box(14, y, 120, 42, "wash" if keep else "h", 10)
        f.text(74, y + 27, ("_S_₄/_A_₄", "_A_₄/_V_", "_V_")[i], size=17)
        f.text(148, y + 27, str(n), size=17)
        f.text(208, y + 27, "keep" if keep else "cut off", size=16)
        left *= n if keep else 1
    assert left == 8

# ---------------------------------------------------------------- pairs of cosets, and a system
folder("complements.locked-up")
with Fig("pairs", 192) as f:
    for i in range(7):
        for j in range(8):
            f.box(30 + 27 * j, 28 + 22 * i, 24, 19, "wash" if (i, j) != (0, 0) else "l", 5)
    f.text(137, 18, "8 cosets of _B_", size=15)
    f.text(14, 108, "7", size=15)
with Fig("system", 190) as f:
    p = {2: (128, 26), 3: (44, 152), 5: (212, 152)}
    for a, b, x, y in ((2, 3, 66, 86), (2, 5, 192, 86), (3, 5, 128, 144)):
        f.line(*p[a], *p[b])
        f.text(x, y, str(a * b), size=17)
    for q, (x, y) in p.items():
        f.dot(x, y, {2: "a", 3: "b", 5: "c"}[q], 7)
        f.text(x, y + (28 if q > 2 else -11), str(q), size=17)

# ---------------------------------------------------------------- a chain that is not normal, and sorting
folder("supersolvable.every-divisor")
with Fig("chain", 176) as f:
    for i, (s, n) in enumerate((("_A_₄", 3), ("_V_", 2), ("_C_", 2), ("_e_", 0))):
        y = 20 + 44 * i
        f.text(30, y + 6, s, size=17)
        if n:
            f.line(30, y + 13, 30, y + 31); f.text(46, y + 28, str(n), size=15)
    for k in range(3):
        t = math.radians(90 + 120 * k)
        x, y = 172 + 56 * math.cos(t), 88 - 56 * math.sin(t)
        f.line(172, 88, x, y, "l" if k == 0 else "h")
        f.dot(x, y, "abc"[k], 5.6)
        u = math.radians(90 + 120 * (k + 1))
        f.arrow(x, y, 172 + 56 * math.cos(u), 88 - 56 * math.sin(u), 26, "h")
    f.dot(172, 88, "x", 4)
with Fig("sort", 172) as f:
    tower, x = [2, 7, 3], 20
    while True:
        for i, q in enumerate(tower):
            f.box(x, 116 - 44 * i, 52, 38, "wash", 10)
            f.text(x + 26, 141 - 44 * i, str(q), size=17)
        bad = [i for i in (1, 0) if tower[i] < tower[i + 1]]
        if not bad or x > 160:
            break
        i = bad[0]
        tower[i], tower[i + 1] = tower[i + 1], tower[i]
        f.arrow(x + 54, 90, x + 80, 90, 0, cut=(2, 2))
        x += 82
    assert tower == [7, 3, 2]

# ---------------------------------------------------------------- a hidden floor
folder("huppert.hidden-floor")
with Fig("floor", 196) as f:
    f.box(20, 146, 150, 38, "wash", 10); f.text(95, 171, "_N_", size=17)
    for i in range(3):
        y = 104 - 42 * i
        f.box(20, y, 150, 34, "h", 10)
        f.text(95, y + 23, "_p_", size=17)
    f.text(224, 100, "_Q_", size=18)
    for i in range(3):
        f.arrow(212, 94, 174, 121 - 42 * i, 0, cut=(6, 2))
    f.arrow(214, 106, 174, 162, 0, cut=(4, 2))

# ---------------------------------------------------------------- the diamond
folder("every-divisor.diamond")
with Fig("diamond", 214) as f:
    P, D, E, B = (128, 30), (52, 106), (204, 106), (128, 182)
    for a, b, k in ((P, D, "l"), (E, B, "l"), (P, E, "h"), (D, B, "h")):
        f.line(*a, *b, k)
    for c, k in ((P, "x"), (D, "a"), (E, "b"), (B, "x")):
        f.dot(*c, k, 6)
    f.text(128, 17, "_P_ = _DE_", size=16); f.text(38, 111, "_D_", "end", 17); f.text(218, 111, "_E_", "start", 17)
    f.text(128, 206, "_D_ ∩ _E_", size=16)
    f.text(178, 60, "_p_", "start", 16)
