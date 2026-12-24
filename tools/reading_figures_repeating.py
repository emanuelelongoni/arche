"""Draw the figures of the reading on repeating a step. Positions are computed from the maps themselves.

    python3 tools/reading_figures_repeating.py
"""
import math

import drill_figures as df

df.HERE = df.HERE.parents[2] / "library/developments/dev.ana.contract.banach.repeating-a-step/figures"
Fig, n1 = df.Fig, df.n1


def walk(step, x, n):
    out = [x]
    for _ in range(n):
        out.append(step(out[-1]))
    return out


def axis(f, y, at, a, b, marks):
    f.line(at(a), y, at(b), y, "h")
    for v, s in marks:
        f.line(at(v), y - 3, at(v), y + 3, "h")
        f.text(at(v), y + 18, s)


half = lambda x: x / 2 + 1

# Two walks for x/2 + 1: every hop is half as long as the one before.
with Fig("walks", 96) as f:
    at = lambda v: 14 + v * 22.6
    axis(f, 58, at, 0, 10, [(0, "0"), (2, "2"), (10, "10")])
    for start, k in ((10, "a"), (0, "b")):
        w = walk(half, start, 5)
        for a, b in zip(w, w[1:3]):
            f.arrow(at(a), 58, at(b), 58, bend=(24 if a > b else -24) * min(1, abs(a - b) / 2), cut=(6, 6))
        for v in w[:5]:
            f.dot(at(v), 58, k, 3.6 if abs(v - 2) > .6 else 2)

# Two walkers and their gap, one row for each step.
with Fig("two", 128) as f:
    at = lambda v: 14 + v * 22.6
    a, b = walk(half, 0, 3), walk(half, 10, 3)
    for i, (x, y) in enumerate(zip(a, b)):
        h = 16 + 30 * i
        f.line(at(x), h, at(y), h, "l")
        f.dot(at(x), h, "b"); f.dot(at(y), h, "a")
        f.text((at(x) + at(y)) / 2, h - 5, n1(y - x) if y - x != 1.25 else "1¼", size=11.5)

with Fig("detour", 104) as f:
    f.line(24, 78, 232, 78); f.line(24, 78, 150, 22, "h"); f.line(150, 22, 232, 78, "h")
    for x, y, s, tx, ty in ((24, 78, "_x_", 24, 97), (232, 78, "_y_", 232, 97), (150, 22, "_z_", 164, 18)):
        f.dot(x, y, "a" if s != "_z_" else "c"); f.text(tx, ty, s)

# Steps c, c/2, c/4, ... laid end to end inside 2c.
with Fig("steps", 84) as f:
    left, c = 14, 113
    x = left
    for n in range(7):
        w = c / 2 ** n
        f.box(x, 26, max(w - 1.5, .8), 22, "wash", r=min(5, w / 4))
        if n < 4:
            f.text(x + w / 2, 41, ["_c_", "_c_/2", "_c_/4", "_c_/8"][n], size=[13, 12, 10, 7][n])
        x += w
    f.line(left, 60, left + 2 * c, 60, "h")
    f.line(left, 56, left, 64, "h"); f.line(left + 2 * c, 56, left + 2 * c, 64, "h")
    f.text(left + c, 78, "2_c_")

# The walk of 1 + 1/x from 2, one row for each step; the hole is at (1 + sqrt 5)/2.
gold = lambda x: 1 + 1 / x
with Fig("hole", 172) as f:
    phi = (1 + math.sqrt(5)) / 2
    at = lambda v: 22 + (v - 1.5) * 424
    f.line(at(phi), 10, at(phi), 136, "h")
    w = walk(gold, 2, 5)
    for i, v in enumerate(w):
        if i:
            f.line(at(w[i - 1]), 14 + 22 * (i - 1), at(v), 14 + 22 * i)
    for i, v in enumerate(w):
        f.dot(at(v), 14 + 22 * i, "a", 4)
    f.line(at(1.5), 146, at(phi) - 6, 146); f.line(at(phi) + 6, 146, at(2), 146)
    f.dot(at(phi), 146, "c", 5)
    f.text(at(1.5), 166, "3/2"); f.text(at(2), 166, "2"); f.text(at(phi), 166, "?")

# The walk of x + 1/x from 1.
with Fig("away", 66) as f:
    at = lambda v: 14 + (v - 1) * 38
    f.line(at(1), 30, 238, 30, "h")
    f.path("M232 26L238 30L232 34", "h")
    w = walk(lambda x: x + 1 / x, 1, 60)
    for v in w:
        if at(v) < 226:
            f.dot(at(v), 30, "a", 3)
    for v in (1, 2, 3, 4, 5, 6):
        f.line(at(v), 38, at(v), 42, "h"); f.text(at(v), 58, str(v))

# Two points that hardly move, and the detour through their images.
with Fig("still", 98) as f:
    P = dict(x=(24, 64), Tx=(62, 34), Ty=(196, 34), y=(234, 64))
    f.line(*P["x"], *P["y"], "h")
    f.arrow(*P["x"], *P["Tx"], cut=(6, 6)); f.arrow(*P["y"], *P["Ty"], cut=(6, 6))
    f.line(P["Tx"][0] + 7, 34, P["Ty"][0] - 7, 34)
    for k, (x, y) in P.items():
        f.dot(x, y, "a" if len(k) == 1 else "b")
        f.text(x, y + (20 if len(k) == 1 else -11), f"_{k}_")
    f.text(129, 26, "at most _q_ · _d_(_x_, _y_)", size=11.5); f.text(129, 82, "_d_(_x_, _y_)", size=12)

# From one step to the error: p lies in the disc.
with Fig("verdict", 120) as f:
    f.raw('<circle class="wash" cx="128" cy="58" r="50"/>')
    f.dot(128, 58, "a"); f.dot(145, 51, "b"); f.dot(100, 34, "c")
    f.line(133, 56, 140, 53)
    f.text(120, 74, "_y_"); f.text(157, 50, "_Ty_"); f.text(90, 32, "_p_")

# The first three functions of the walk on [0, 1/2], and the largest gap between the first two.
with Fig("gap", 158) as f:
    X = lambda t: 26 + t * 400
    Y = lambda v: 128 - (v - 1) * 150
    f.line(X(0), Y(1) + 8, X(.5), Y(1) + 8, "h")
    fs = [lambda t: 1, lambda t: 1 + t, lambda t: 1 + t + t * t / 2]
    for g, k in zip(fs, "hll"):
        f.path("M" + "L".join(f"{n1(X(i / 40))} {n1(Y(g(i / 40)))}" for i in range(21)), k)
    f.line(X(.5), Y(1), X(.5), Y(1.5), "x")
    f.text(X(.5) + 6, Y(1.25) + 4, "½", "start"); f.text(X(0), Y(1) + 24, "0"); f.text(X(.5), Y(1) + 24, "½")
    f.text(X(.25), Y(1) - 6, "1"); f.text(X(.33), Y(1.33) + 17, "1 + _t_"); f.text(X(.24), Y(1.5), "1 + _t_ + _t_²/2")
