"""Draw the figures of the readings on Baire's theorem and on calculus in several variables. Positions that state
something are computed.

    python3 tools/reading_figures_real.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def disc(f, x, y, r, k="wash"):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"/>')


def curve(f, g, X, Y, a, b, k="l", n=80):
    f.path("M" + "L".join(f"{n1(X(a + (b - a) * i / n))} {n1(Y(g(a + (b - a) * i / n)))}" for i in range(n + 1)), k)

# ---------------------------------------------------------------- Can countably many thin sets fill the plane?
reading("dev.top.most.baire.keep-some-room")

with Fig("lines", 184) as f:
    f.raw('<clipPath id="km-win"><rect x="40" y="4" width="176" height="176"/></clipPath><g clip-path="url(#km-win)">')
    X, Y = (lambda x: 128 + 44 * x), (lambda y: 92 - 44 * y)
    for a in (-1, -.5, 0, .5, 1):
        for b in range(-9, 10):
            f.line(X(-2), Y(-2 * a + b / 2), X(2), Y(2 * a + b / 2), "h")
    f.raw("</g>")
    f.dot(X(math.sqrt(2)), Y(math.sqrt(3)), "a")

# The first rows of the numbers with the digits 0 and 9: each piece leaves its lowest and its highest tenth.
with Fig("dust", 128) as f:
    pieces = [(0.0, 1.0)]
    for k in range(4):
        y = 18 + 27 * k
        for a, b in pieces:
            f.box(16 + 224 * a, y, max(224 * (b - a), .7), 11, "a", r=0)
        pieces = [p for a, b in pieces for p in ((a, a + (b - a) / 10), (b - (b - a) / 10, b))]
    f.text(16, 124, "0"); f.text(240, 124, "1"); f.text(16 + 22.4, 124, "0.1", size=12); f.text(240 - 22.4, 124, "0.9", size=12)

with Fig("limit", 150) as f:
    Y = lambda v: 118 - 100 * v
    f.line(16, Y(0), 240, Y(0))
    for n in range(0, 7):
        f.dot(128, Y(2.0 ** -n), "b", 3.6)
        if n < 3:
            f.text(142, Y(2.0 ** -n) + 5, f"_p_{'₁₂₃₄'[n]}", "start", 13)
    f.dot(128, Y(0), "c", 5); f.text(128, Y(0) + 24, "_p_"); f.text(226, Y(0) + 20, "_F_₁", size=13)

with Fig("rooms", 190) as f:
    wave = lambda x0, y0, w, a, k, ph: "M" + "L".join(f"{n1(x0 + w * i / 40)} {n1(y0 + a * math.sin(k * i / 40 * 2 * math.pi + ph))}" for i in range(41))
    disc(f, 128, 95, 88)
    f.path(wave(30, 104, 196, 22, 1.1, .3))
    disc(f, 104, 50, 34, "h"); disc(f, 104, 50, 34)
    f.path("M66 66L144 40", "l")
    disc(f, 116, 65, 13, "h"); disc(f, 116, 65, 13)
    disc(f, 116, 65, 1.4, "a")
    f.text(188, 60, "_B_₀"); f.text(62, 34, "_B_₁"); f.text(146, 78, "_B_₂"); f.text(214, 128, "_F_₁"); f.text(156, 36, "_F_₂")

# ---------------------------------------------------------------- If each point has its own bound, is there a common one?
reading("dev.top.most.one-bound.hair-wide-targets")
primes = [p for p in range(2, 60) if all(p % q for q in range(2, p))]

with Fig("targets", 92) as f:
    X = lambda t: 14 + 33 * t
    f.line(X(0), 56, 250, 56, "h")
    for p in primes:
        if math.sqrt(p) < 7:
            f.line(X(math.sqrt(p)), 44, X(math.sqrt(p)), 68)
    for n in range(6):
        f.arrow(X(1.1 * n), 56, X(1.1 * (n + 1)), 56, bend=-17, cut=(3, 3), k="h", head=3.4)
        f.dot(X(1.1 * n), 56, "a", 3)
    f.dot(X(6.6), 56, "a", 3)
    for p, s in ((2, "√2"), (5, "√5"), (11, "√11"), (23, "√23"), (37, "√37")):
        f.text(X(math.sqrt(p)), 86, s, size=12)

# The pieces from n to 5n/4, on two lines in turn.
with Fig("tiles", 92) as f:
    X = lambda t: 12 + 29 * t
    f.line(X(0), 62, 250, 62, "h")
    for n in range(1, 8):
        a, b = X(n), min(X(1.25 * n), 250)
        f.box(a, 26 if n % 2 else 40, b - a, 11, "a" if n % 2 else "b", r=2)
        f.line(a, 58, a, 66, "h"); f.text(a, 82, str(n), size=13)
    f.text(X(0), 82, "0", size=13)

with Fig("tents", 170) as f:
    X, Y = (lambda x: 16 + 224 * x), (lambda y: 146 - 32 * y)
    f.line(X(0), Y(0), X(1), Y(0), "h")
    f.path(f"M{n1(X(0))} {n1(Y(0))}L{n1(X(1))} {n1(Y(1))}")
    for n in (2, 3, 4):
        f.path(f"M{n1(X(0))} {n1(Y(0))}L{n1(X(1 / n))} {n1(Y(n))}L{n1(X(2 / n))} {n1(Y(0))}")
    f.text(X(0), 164, "0", size=13)
    for n, s in ((1, "1"), (2, "½"), (3, "⅓"), (4, "¼")):
        f.text(X(1 / n), 164, s, size=13)

with Fig("grow", 150) as f:
    O, W = (92, 100), (190, 44)
    disc(f, *O, 62, "h"); disc(f, *O, 27); disc(f, *W, 27)
    f.arrow(*W, *O, k="h", cut=(8, 8)); f.arrow(*O, 40, 72, cut=(5, 0)); f.arrow(*O, 74, 89.5, cut=(3, 0), k="l")
    f.dot(*O, "a", 3.4); f.dot(*W, "b", 3.4)
    f.text(O[0] + 9, O[1] + 16, "0", size=13); f.text(W[0] + 10, W[1] + 6, "_w_"); f.text(32, 68, "_v_")

# ---------------------------------------------------------------- How discontinuous can a limit of continuous functions be?
reading("dev.top.most.pointwise-limit.with-more-patience")

with Fig("powers", 172) as f:
    X, Y = (lambda x: 36 + 184 * x), (lambda y: 148 - 134 * y)
    f.line(X(0), Y(0), X(1), Y(0), "h")
    for n in (1, 2, 4, 10, 40):
        curve(f, lambda x: x ** n, X, Y, 0, 1, n=160)
    f.dot(X(1), Y(1), "a"); f.dot(X(1), Y(0), "c")
    f.text(X(0), 166, "0", size=13); f.text(X(1), 166, "1", size=13)

# Two levels, and intervals inside each other on which some stage is above the upper or below the lower one.
with Fig("swing", 160) as f:
    up, low = 48, 100
    f.line(12, up, 244, up, "h"); f.line(12, low, 244, low, "h")
    for a, b, y in ((30, 226, 26), (70, 190, 122), (104, 160, 26), (118, 142, 122)):
        f.path(f"M{a} {y}Q{(a + b) / 2} {y + (-14 if y < 60 else 14)} {b} {y}")
        for x in (a, b):
            f.line(x, y, x, 146, "h")
    f.line(12, 146, 244, 146); f.line(118, 146, 142, 146, "x")
    f.text(250, up - 4, "⅔", "end", 13); f.text(250, low + 16, "⅓", "end", 13)

with Fig("ramps", 196) as f:
    X = lambda x: 20 + 216 * x
    rs = [(.5, .5), (1 / 3, .25), (2 / 3, .125), (.25, .0625)]
    for y0, k in ((86, 14), (180, 1e9)):
        g = lambda x: sum(h * min(1, max(0, (x - r) * k)) for r, h in rs)
        Y = lambda v: y0 - 72 * v
        f.line(X(0), y0, X(1), y0, "h")
        if k < 100:
            curve(f, g, X, Y, 0, 1, n=216)
        else:
            cuts = [0] + sorted(r for r, _ in rs) + [1]
            for a, b in zip(cuts, cuts[1:]):
                f.line(X(a), Y(g((a + b) / 2)), X(b), Y(g((a + b) / 2)))

with Fig("wave", 150) as f:
    X, Y = (lambda x: 128 + 400 * x), (lambda y: 75 - 1000 * y)
    curve(f, lambda x: x * x, X, Y, -.265, .265, "h"); curve(f, lambda x: -x * x, X, Y, -.265, .265, "h")
    f.line(14, 75, 242, 75, "h")
    for s in (1, -1):
        curve(f, lambda x: x * x * math.sin(1 / x), X, Y, s * .02, s * .28, n=700)
    f.text(128, 146, "0", size=13)

with Fig("ends", 74) as f:
    X = lambda x: 14 + 228 * x
    f.line(X(0), 48, X(1), 48, "h")
    pieces = [(0.0, 1.0)]
    for k in range(4):
        new = []
        for a, b in pieces:
            t = (b - a) / 3
            for e in (a + t, b - t):
                f.dot(X(e), 48, "a", [3.6, 3, 2.3, 1.5][k])
            f.path(f"M{n1(X(a + t))} 40Q{n1(X((a + b) / 2))} {n1(40 - 170 * t * .55)} {n1(X(b - t))} 40", "h")
            new += [(a, a + t), (b - t, b)]
        pieces = new
    f.text(X(0), 70, "0", size=13); f.text(X(1), 70, "1", size=13)

# ---------------------------------------------------------------- Must a function be a polynomial if ... ?
reading("dev.top.most.vanishing-derivative.name-a-point")


def cantor(x, k=9):
    if k == 0:
        return x
    return cantor(3 * x, k - 1) / 2 if x < 1 / 3 else .5 if x <= 2 / 3 else .5 + cantor(3 * x - 2, k - 1) / 2


with Fig("staircase", 176) as f:
    X, Y = (lambda x: 26 + 204 * x), (lambda y: 152 - 136 * y)
    f.line(X(0), Y(0), X(1), Y(0), "h")
    curve(f, cantor, X, Y, 0, 1, n=729)
    f.text(X(0), 170, "0", size=13); f.text(X(1), 170, "1", size=13); f.text(X(0) - 8, Y(1) + 5, "1", "end", 13)

DUST = [.30, .322, .33, .36, .366, .37, .60, .612, .70, .708, .712, .73]
with Fig("rest", 78) as f:
    X = lambda x: 10 + 236 * x
    for a, b, s in ((0, .30, "3"), (.37, .60, "0"), (.612, .70, "7"), (.73, 1, "2")):
        f.line(X(a) + 3, 40, X(b) - 3, 40); f.text((X(a) + X(b)) / 2, 28, s, size=14)
    for x in DUST:
        f.dot(X(x), 40, "a", 2)
    f.text(X(.335), 66, "?"); f.text(X(.715), 66, "?")

with Fig("gap", 92) as f:
    X = lambda x: 10 + 236 * x
    f.line(X(0), 44, X(1), 44, "h")
    f.box(X(.18), 34, X(.86) - X(.18), 20, "wash", r=3)
    for x in (.05, .08, .1, .30, .316, .322, .34, .72, .735, .75, .79, .92, .95):
        f.dot(X(x), 44, "a", 2.4)
    f.line(X(.34) + 4, 44, X(.72) - 4, 44); f.dot(X(.55), 44, "b", 3.6)
    f.text(X(.55), 28, "_y_"); f.text(X(.34) + 2, 72, "_c_"); f.text(X(.47), 72, "_J_"); f.text(X(.82), 24, "_I_")

with Fig("flat", 116) as f:
    X, Y = (lambda x: 96 + 58 * x), (lambda y: 98 - 104 * y)
    f.line(12, Y(0), 244, Y(0), "h"); f.line(X(0), 98, X(0), 104, "h")
    f.line(12, Y(0), X(0), Y(0)); curve(f, lambda x: math.exp(-1 / x) if x > 0 else 0, X, Y, 0, 2.5)
    f.text(X(0), 114, "0", size=13)

# ---------------------------------------------------------------- Can one find a thing by showing that most things are like it?
reading("dev.ana.second-proofs.nowhere.one-more-wish")
dist = lambda u: abs(u - round(u))
zigzags = lambda x, n: sum(dist(2 ** k * x) / 2 ** k for k in range(n))

with Fig("stages", 268) as f:
    X = lambda x: 18 + 220 * x
    for i, n in enumerate((1, 2, 3, 8)):
        y0 = 58 + 66 * i
        f.line(X(0), y0, X(1), y0, "h")
        m = 2 ** min(n + 1, 9)
        f.path("M" + "L".join(f"{n1(X(j / m))} {n1(y0 - 72 * zigzags(j / m, n))}" for j in range(m + 1)))

smooth = lambda x: .5 + .3 * math.sin(4.2 * x + .4) - .1 * math.cos(9 * x)
with Fig("ribbon", 150) as f:
    X, Y = (lambda x: 12 + 232 * x), (lambda y: 128 - 110 * y)
    top = [(X(i / 60), Y(smooth(i / 60) + .15)) for i in range(61)]
    low = [(X(i / 60), Y(smooth(i / 60) - .15)) for i in range(60, -1, -1)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in top + low) + "Z", "wash")
    curve(f, smooth, X, Y, 0, 1)
    f.path("M" + "L".join(f"{n1(X(j / 48))} {n1(Y(smooth(j / 48) + .24 * dist(24 * j / 48) - .06))}" for j in range(49)), "h")

with Fig("cone", 160) as f:
    X, Y = (lambda x: 12 + 232 * x), (lambda y: 146 - 130 * y)
    g = lambda x: .5 + 1.35 * (x - .45) * (1 if x > .45 else .75) * math.cos(7 * (x - .45)) + .05 * math.sin(60 * (x - .45)) * min(1, abs(x - .45) * 9)
    n = 1.9
    assert all(abs(g(i / 400) - .5) <= n * abs(i / 400 - .45) + 1e-9 for i in range(401))
    a, b = .45 - .5 / n, .45 + .5 / n
    f.path(f"M{n1(X(.45))} {n1(Y(.5))}L{n1(X(b))} {n1(Y(1))}L{n1(X(1))} {n1(Y(1))}L{n1(X(1))} {n1(Y(0))}L{n1(X(b))} {n1(Y(0))}Z", "wash")
    f.path(f"M{n1(X(.45))} {n1(Y(.5))}L{n1(X(a))} {n1(Y(1))}L{n1(X(0))} {n1(Y(1))}L{n1(X(0))} {n1(Y(0))}L{n1(X(a))} {n1(Y(0))}Z", "wash")
    curve(f, g, X, Y, 0, 1, n=300)
    f.dot(X(.45), Y(.5), "a")

with Fig("fine", 120) as f:
    X, Y = (lambda x: 12 + 232 * x), (lambda y: 108 - 110 * y)
    h = lambda x: .3 + .35 * x
    f.path(f"M{n1(X(0))} {n1(Y(h(0) + .2))}L{n1(X(1))} {n1(Y(h(1) + .2))}L{n1(X(1))} {n1(Y(h(1) - .2))}L{n1(X(0))} {n1(Y(h(0) - .2))}Z", "wash")
    f.line(X(0), Y(h(0)), X(1), Y(h(1)), "h")
    f.path("M" + "L".join(f"{n1(X(j / 40))} {n1(Y(h(j / 40) + .36 * dist(20 * j / 40)))}" for j in range(41)))

# ---------------------------------------------------------------- Can most points lie in a set of length zero?
reading("dev.top.most.two-mosts.halving-the-umbrellas")

with Fig("tree", 150) as f:
    P = lambda n, k: (128 + ((n + .5) / 2 ** k - .5) * 236, 12 + 30 * k)
    one, two = (1, 0, 0, 1), (1, 0, 1, 1)
    code = lambda w: int("".join(map(str, w)), 2) if w else 0
    marked = {(len(w[:k]), code(w[:k])) for w in (one, two) for k in range(5)}
    for k in range(4):
        for n in range(2 ** k):
            for b in (0, 1):
                f.line(*P(n, k), *P(2 * n + b, k + 1), "l" if (k + 1, 2 * n + b) in marked else "h")
    for w in (one, two):
        x, y = P(code(w), 4); f.dot(x, y, "a", 3.6)
    f.text(P(2, 2)[0] + 10, P(2, 2)[1] - 2, "10", "start", 12)

with Fig("halved", 168) as f:
    X = lambda x: 14 + 228 * x
    qs = [0, 1, .5, 1 / 3, 2 / 3, .25, .75, .2, .4, .6, .8]
    for i in range(4):
        y = 24 + 40 * i
        for k, q in enumerate(qs):
            w = max(56 * .72 ** k / 2 ** i, 1.6)
            a, b = max(X(q) - w / 2, X(0)), min(X(q) + w / 2, X(1))
            f.box(a, y - 9, b - a, 7, "a" if k < 3 else "b", r=1.5)
        f.line(X(0), y, X(1), y, "h")
    f.text(X(0), 164, "0", size=13); f.text(X(1), 164, "1", size=13)

# Two balances with the heaps A and B: one weighs length, the other room.
with Fig("scales", 190) as f:
    for oy, tilt, s in ((8, 1, "length"), (102, -1, "room")):
        cx, cy, d = 100, oy + 12, 9 * tilt
        f.line(cx, cy, cx, oy + 64); f.line(cx - 16, oy + 64, cx + 16, oy + 64)
        f.line(cx - 58, cy + d, cx + 58, cy - d)
        for x, y, t in ((cx - 58, cy + d, "_A_"), (cx + 58, cy - d, "_B_")):
            f.line(x, y, x - 14, y + 26, "h"); f.line(x, y, x + 14, y + 26, "h")
            f.path(f"M{x - 17} {n1(y + 26)}H{x + 17}Q{x} {n1(y + 40)} {x - 17} {n1(y + 26)}Z", "wash")
            f.text(x, y + 22, t, size=14)
        f.text(186, oy + 40, s, "start", 14)

# ---------------------------------------------------------------- Walls at the holes
reading("dev.top.metrisation.polish.walls-at-the-holes")

with Fig("wall", 176) as f:
    X, Y = lambda x: 128 + 104 * x, lambda h: 158 - 13 * h
    f.line(X(-1.1), Y(0), X(1.1), Y(0), "h")
    for s in (-1, 1):
        curve(f, lambda x: 1 / abs(x), X, Y, s * 1.1, s * .087)
        for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10):
            if s > 0: f.dot(X(1 / n), Y(n), "a", 3.4); f.dot(X(1 / n), Y(0), "b", 2.2)
    f.dot(X(0), Y(0), "o", 4)

with Fig("walls", 150) as f:
    X = lambda x: 14 + 228 * x
    f.line(X(0), 138, X(1), 138, "h")
    for k, q in enumerate([0, 1, .5, 1 / 3, 2 / 3, .25, .75, .2, .4, .6, .8]):
        h = 118 * .8 ** k; w = .055 * .9 ** k
        for s in (-1, 1):
            # The wall at q: steep near q, flat at the foot.
            pts = [(q + s * w * t / 10, h * (1 / (1 + .9 * t) - .1) / .9) for t in range(0, 11)]
            pts = [(X(x), 138 - max(y, 0)) for x, y in pts if -.0001 <= x <= 1.0001]
            if len(pts) > 1: f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts), "l" if k < 3 else "h")

with Fig("axis", 130) as f:
    f.box(12, 8, 232, 96, "wash", r=2)
    from math import gcd
    f.line(12, 108, 244, 108, "h")
    for q in range(1, 9):
        for p in range(-q, q + 1):
            if gcd(abs(p), q) == 1: f.dot(128 + 110 * p / q, 108, "b", max(3.6 - .35 * q, 1.2))
    f.text(128, 60, "all points", size=14); f.text(128, 128, "only the fractions", size=13)


# ================================================================ Solving for some of the variables
def joints(a, b, L=1.0):
    """The elbow and the hand of an arm with two parts of length L."""
    from math import cos, sin
    e = (L * cos(a), L * sin(a))
    return e, (e[0] + L * cos(a + b), e[1] + L * sin(a + b))


reading("dev.ana.contract.inverse-function.arm-on-a-table")

with Fig("arm", 190) as f:
    from math import cos, sin
    X, Y = lambda x: 36 + 118 * x, lambda y: 168 - 118 * y
    a, b = .35, .85
    e, h = joints(a, b)
    f.line(X(0), Y(0), X(1.6), Y(0), "h"); f.line(X(e[0]), Y(e[1]), X(1.62 * e[0]), Y(1.62 * e[1]), "h")
    f.line(X(0), Y(0), X(e[0]), Y(e[1])); f.line(X(e[0]), Y(e[1]), X(h[0]), Y(h[1]))
    for p, k in (((0, 0), "o"), (e, "o"), (h, "a")): f.dot(X(p[0]), Y(p[1]), k)
    f.text(X(.42), Y(.05), "α"); f.text(X(e[0] + .3 * cos(a + b / 2)), Y(e[1] + .3 * sin(a + b / 2)) + 4, "β")
    f.text(X(h[0]) + 8, Y(h[1]) - 6, "hand", "start")

with Fig("two", 180) as f:
    X, Y = lambda x: 40 + 116 * x, lambda y: 90 - 116 * y
    for s in (-1, 1):
        e, h = joints(s * .65, -s * 1.3)
        f.line(X(0), Y(0), X(e[0]), Y(e[1])); f.line(X(e[0]), Y(e[1]), X(h[0]), Y(h[1])); f.dot(X(e[0]), Y(e[1]), "o")
    f.dot(X(0), Y(0), "o"); f.dot(X(h[0]), Y(h[1]), "a")

with Fig("squares", 220) as f:
    for oy, a, b in ((104, 0, 1.57), (206, 0, .12)):
        d = .17
        f.box(16, oy - 78, 52, 52, "wash", r=1)
        X, Y = lambda x: 104 + 66 * x, lambda y: oy - 14 - 66 * y
        e, h = joints(a, b)
        path = []
        for (u, v), (w, z) in zip([(-d, -d), (d, -d), (d, d), (-d, d)], [(d, -d), (d, d), (-d, d), (-d, -d)]):
            path += [joints(a + u + (w - u) * t / 12, b + v + (z - v) * t / 12)[1] for t in range(12)]
        f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in path) + "Z", "wash")
        f.line(X(0), Y(0), X(e[0]), Y(e[1])); f.line(X(e[0]), Y(e[1]), X(h[0]), Y(h[1]))
        f.dot(X(0), Y(0), "o", 3.4); f.dot(X(e[0]), Y(e[1]), "o", 3.4); f.dot(X(h[0]), Y(h[1]), "a", 3.4)
        f.arrow(72, oy - 52, 100, oy - 52)


def level(f, F, X, Y, box, value=0.0, k="l", n=90):
    """The points with F(x, y) = value in the box (a, b, c, d), drawn as short strokes through the cells of a grid."""
    a, b, c, d = box
    xs = [a + (b - a) * i / n for i in range(n + 1)]
    ys = [c + (d - c) * i / n for i in range(n + 1)]
    v = [[F(x, y) - value for y in ys] for x in xs]
    strokes = {}
    def cut(p, q, s, t):
        w = s / (s - t)
        return round(p[0] + w * (q[0] - p[0]), 5), round(p[1] + w * (q[1] - p[1]), 5)
    for i in range(n):
        for j in range(n):
            for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i, j + 1), (i + 1, j + 1))):
                hits = []
                for (p, q), (r, s) in ((tri[0], tri[1]), (tri[1], tri[2]), (tri[0], tri[2])):
                    s0, s1 = v[p][q] or 1e-12, v[r][s] or 1e-12
                    if s0 * s1 < 0:
                        hits.append(cut((xs[p], ys[q]), (xs[r], ys[s]), s0, s1))
                if len(hits) == 2 and hits[0] != hits[1]:
                    for g, h in (hits, hits[::-1]):
                        strokes.setdefault(g, []).append(h)
    # Join the strokes to long lines.
    d_ = []
    while strokes:
        start = min(strokes, key=lambda p: (len(strokes[p]) % 2 == 0, p))
        way = [start]
        while strokes.get(way[-1]):
            q = strokes[way[-1]].pop(0)
            strokes[q].remove(way[-1])
            if not strokes[way[-1]]:
                del strokes[way[-1]]
            way.append(q)
        if not strokes.get(way[-1], 1):
            del strokes[way[-1]]
        if len(way) > 1:
            keep = [p for m, p in enumerate(way) if m % 2 == 0 or m == len(way) - 1]
            d_.append("M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in keep))
    if d_:
        f.path("".join(d_), k)


reading("dev.ana.contract.implicit-function.where-the-line-crosses")

with Fig("map", 170) as f:
    from math import exp
    X, Y = lambda x: 128 + 58 * x, lambda y: 85 - 58 * y
    hill = lambda x, y: exp(-1.3 * ((x + .95) ** 2 + y * y)) + .85 * exp(-1.5 * ((x - .9) ** 2 + (y - .1) ** 2))
    # The height of the pass between the summits: the least value of the highest way along the ridge.
    ridge = min((max((hill(-.6 + 1.2 * i / 300, y / 200), y / 200) for y in range(-60, 60)), -.6 + 1.2 * i / 300) for i in range(301))
    (h, py), px = ridge
    for c in (.12, .24, .55, .7, .82, .93):
        level(f, hill, X, Y, (-2.2, 2.2, -1.45, 1.45), c, "h")
    level(f, hill, X, Y, (-2.2, 2.2, -1.45, 1.45), h, "l", 120)
    f.dot(X(px), Y(py), "a")

with Fig("box", 170) as f:
    X, Y = lambda x: 128 + 88 * x, lambda y: 85 - 62 * y
    f.box(X(-1), Y(1), 176, 124, "wash", r=1)
    curve(f, lambda x: .42 * x + .3 * x * x - .1, X, Y, -1, 1)
    for x in (-.75, -.25, .25, .75):
        f.text(X(x), Y(1) + 17, "+"); f.text(X(x), Y(-1) - 6, "−")
    f.line(X(.5), Y(-1), X(.5), Y(1), "h"); f.dot(X(.5), Y(.42 * .5 + .075 - .1), "a"); f.dot(X(0), Y(-.1), "o")

with Fig("folium", 200) as f:
    X, Y = lambda x: 118 + 56 * x, lambda y: 112 - 56 * y
    f.line(X(-1.9), Y(0), X(2.2), Y(0), "h"); f.line(X(0), Y(-1.5), X(0), Y(1.9), "h")
    # Rational parametrisation x = 3s/(1+s^3), y = 3s^2/(1+s^3).
    for a, b, n in ((-.62, 60, 400), (-60, -1.62, 300)):
        pts = []
        from math import tan, atan
        for i in range(n + 1):
            s = tan(atan(a) + (atan(b) - atan(a)) * i / n)
            x, y = 3 * s / (1 + s ** 3), 3 * s * s / (1 + s ** 3)
            if -1.9 <= x <= 2.2 and -1.5 <= y <= 1.95: pts.append(f"{n1(X(x))} {n1(Y(y))}")
        f.path("M" + "L".join(pts))
    f.dot(X(0), Y(0), "a")

with Fig("fork", 150) as f:
    X, Y = lambda c: 108 + 66 * c, lambda t: 75 - 46 * t
    f.line(X(-1.4), Y(0), X(2.1), Y(0), "h")
    f.path("M" + "L".join(f"{n1(X(t * t))} {n1(Y(t))}" for t in [i / 30 - 1.4 for i in range(85)]))
    f.dot(X(0), Y(0), "a"); f.text(X(2.1) - 4, Y(0) + 18, "_c_"); f.text(X(.05) - 14, Y(1.2), "_t_")


reading("dev.ana.contract.lagrange.path-touches-the-line")

with Fig("touch", 180) as f:
    X, Y = lambda x: 128 + 62 * x, lambda y: 74 - 62 * y
    # Ellipses around the summit; the path is the graph of p, and the highest line that it meets is found by search.
    H = lambda x, y: (x / 1.5) ** 2 + (y - .15) ** 2
    p = lambda x: -.62 + .22 * x + .1 * x * x
    top = min((i / 1000 for i in range(-1900, 1900)), key=lambda x: H(x, p(x)))
    c0 = H(top, p(top))
    for c in (.06, .22, c0, .95, 1.5):
        a = c ** .5
        f.raw(f'<ellipse class="{"l" if c == c0 else "h"}" cx="{n1(X(0))}" cy="{n1(Y(.15))}" rx="{n1(62 * 1.5 * a)}" ry="{n1(62 * a)}"/>')
    curve(f, p, X, Y, -1.95, 1.75)
    f.dot(X(top), Y(p(top)), "a"); f.dot(X(0), Y(.15), "o", 2.6)

with Fig("hyperbola", 200) as f:
    X, Y = lambda x: 128 + 30 * x, lambda y: 100 - 30 * y
    for s in (-1, 1): curve(f, lambda x: 1 / x, X, Y, s * .32, s * 3.2)
    for c in (-3.4, -2, 0, 2, 3.4):
        r = 2.0 + abs(c) * .28
        f.line(X(c / 2 - r), Y(c / 2 + r), X(c / 2 + r), Y(c / 2 - r), "h")
    for s in (-1, 1): f.dot(X(s), Y(s), "a")

with Fig("cusp", 160) as f:
    X, Y = lambda x: 70 + 90 * x, lambda y: 80 - 48 * y
    f.line(X(-.6), Y(0), X(1.7), Y(0), "h")
    for v in (0, .5, 1, 1.5): f.line(X(v), Y(1.5), X(v), Y(-1.5), "h")
    f.path("M" + "L".join(f"{n1(X(t * t))} {n1(Y(t ** 3))}" for t in [i / 30 - 1.14 for i in range(69)]))
    f.dot(X(0), Y(0), "a")

with Fig("fences", 180) as f:
    X, Y = lambda x: 24 + 74 * x, lambda y: 160 - 74 * y
    f.box(X(0), Y(1.75), 74 * 1.5, 74 * 1.75, "wash", r=1)
    f.line(X(1.5), Y(2), X(1.5), Y(0)); f.line(X(0), Y(1.75), X(1.7), Y(1.75))
    for r in (.4, .8, 1.2, 1.6):
        f.raw(f'<circle class="h" cx="{n1(X(2.3))}" cy="{n1(Y(1))}" r="{n1(74 * r)}"/>' if r < .9 else "")
    f.dot(X(2.3), Y(1), "o"); f.text(X(2.3) + 9, Y(1) + 5, "tree", "start", 13); f.dot(X(1.5), Y(1), "a")

# ---------------------------------------------------------------- What does the second derivative decide?
reading("dev.ana.linearise.level-point.every-line-goes-up")

with Fig("between", 170) as f:
    X, Y = lambda x: 128 + 80 * x, lambda y: 140 - 80 * y
    a, b = 1.27, 1.27 / 2 ** .5
    one = [(-a + 2 * a * i / 60) for i in range(61)]
    two = [(b - 2 * b * i / 60) for i in range(61)]
    f.path("M" + "L".join([f"{n1(X(x))} {n1(Y(x * x))}" for x in one] + [f"{n1(X(x))} {n1(Y(2 * x * x))}" for x in two]) + "Z", "wash")
    curve(f, lambda x: x * x, X, Y, -a, a); curve(f, lambda x: 2 * x * x, X, Y, -b, b)
    f.line(X(-1.4), Y(-.35), X(1.4), Y(.35), "h"); f.line(X(-.2), Y(-.34), X(.9), Y(1.53), "h")
    f.dot(X(0), Y(0), "a")
    f.text(X(1.34), Y(1.05), "_y_ = _x_²", "middle", 12); f.text(X(.05), Y(1.66), "_y_ = 2_x_²", "middle", 12)

with Fig("contours", 300) as f:
    for k, (F, name) in enumerate(((lambda x, y: x * x + .5 * y * y, "a pit"), (lambda x, y: x * x - y * y, "a pass"), (lambda x, y: x * x, "a level valley"))):
        cx, cy = (72, 60) if k == 0 else (190, 60) if k == 1 else (128, 208)
        X, Y = (lambda x, cx=cx: cx + 48 * x), (lambda y, cy=cy: cy - 48 * y)
        for v in ((.12, .4, .9) if k == 0 else (-.6, -.2, .2, .6) if k == 1 else (.06, .3, .7)):
            level(f, F, X, Y, (-1, 1, -1, 1), v, "h" if k != 1 or v < 0 else "h", n=30)
        if k == 1:
            f.line(X(-1), Y(-1), X(1), Y(1)); f.line(X(-1), Y(1), X(1), Y(-1))
        if k == 2:
            f.line(X(0), Y(-1), X(0), Y(1))
        f.dot(X(0), Y(0), "a"); f.text(cx, cy + 72, name, size=13)

# ---------------------------------------------------------------- When is a lowest point nearby the lowest of all?
reading("dev.ana.linearise.convex-test.one-hollow")

with Fig("map", 200) as f:
    X, Y = lambda x: 56 + 44 * x, lambda y: 100 - 22 * y
    F = lambda x, y: x * x + y * y * (1 - x) ** 3
    rim = [(1 + (4.4 - 1) * i / 60) for i in range(1, 61)]
    side = [(x, x / (x - 1) ** 1.5) for x in rim if x / (x - 1) ** 1.5 <= 4]
    f.path("M" + "L".join([f"{n1(X(x))} {n1(Y(y))}" for x, y in [(side[0][0], 4)] + side + [(4.4, 4)]]) + "Z", "wash")
    f.path("M" + "L".join([f"{n1(X(x))} {n1(Y(-y))}" for x, y in [(side[0][0], 4)] + side + [(4.4, 4)]]) + "Z", "wash")
    for v in (.15, .5, 2, 4): level(f, F, X, Y, (-1, 4.4, -4, 4), v, "h", n=90)
    f.raw(f'<path class="h" stroke-dasharray="4 4" d="M{n1(X(1))} {n1(Y(4))}V{n1(Y(-4))}"/>')
    f.dot(X(0), Y(0), "a")
    f.text(X(3.5), Y(2.6), "lower", size=12); f.text(X(3.5), Y(-3), "lower", size=12)

with Fig("chord", 150) as f:
    X, Y = lambda x: 128 + 52 * x, lambda y: 128 - 30 * y
    g = lambda x: .75 * x * x + .12 * x ** 3 + .1
    curve(f, g, X, Y, -2, 1.8)
    a, b = -1.5, 1.5
    f.line(X(a), Y(g(a)), X(b), Y(g(b)), "h")
    f.dot(X(a), Y(g(a)), "a"); f.dot(X(b), Y(g(b)), "a")
    f.text(X(a) - 8, Y(g(a)) + 18, "_x_"); f.text(X(b) + 10, Y(g(b)) + 18, "_y_")

with Fig("strings", 170) as f:
    cx, cy = 128, 92
    for k in range(3):
        w = math.radians(90 + 120 * k)
        x, y = cx + 66 * math.cos(w), cy - 66 * math.sin(w)
        f.line(cx, cy, x, y); f.dot(x, y, "o")
    f.dot(cx, cy, "a")
    p = "M" + "L".join(f"{n1(cx + 18 * math.cos(math.radians(a)))} {n1(cy - 18 * math.sin(math.radians(a)))}" for a in range(-30, 91, 6))
    f.path(p, "h"); f.text(cx + 40, cy - 14, "120°", size=12)

# ---------------------------------------------------------------- What do peaks, passes and pits count together?
reading("dev.top.morse.heights.seven-summits")

with Fig("pass", 170) as f:
    X, Y = lambda x: 128 + 62 * x, lambda y: 84 - 62 * y
    F = lambda x, y: (x * x + y * y) ** 2 - 2 * (x * x - y * y)
    for v in (-.8, -.4, 0, .9, 2.4): level(f, F, X, Y, (-1.95, 1.95, -1.25, 1.25), v, "l" if v == 0 else "h", n=100)
    f.dot(X(-1), Y(0), "o"); f.dot(X(1), Y(0), "o"); f.dot(X(0), Y(0), "a")

with Fig("sea", 190) as f:
    pts = [(128 + 62 * math.cos(math.radians(60 * k + 10)), 95 - 52 * math.sin(math.radians(60 * k + 10))) for k in range(6)]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in pts) + "Z", "wash")
    for k in range(6):
        (x, y), (u, v) = pts[k], pts[(k + 1) % 6]
        f.line(x, y, u, v); f.line(x, y, 120, 90)
        d = math.hypot(x - 128, y - 95); f.line(x, y, x + 34 * (x - 128) / d, y + 34 * (y - 95) / d, "h")
    for x, y in pts + [(120, 90)]: f.dot(x, y, "a")
    f.text(238, 22, "sea", size=13); f.text(16, 182, "sea", "start", 13)

with Fig("ring", 104) as f:
    for m, low in enumerate(((0, 1), (0, 3), (0, 2, 4))):
        cx, cy = 46 + 82 * m, 50
        q = [(cx + 32 * math.sin(math.radians(60 * k)), cy - 32 * math.cos(math.radians(60 * k))) for k in range(6)]
        for k in range(6):
            f.line(*q[k], *q[(k + 1) % 6], "l" if k in low and (k + 1) % 6 in low else "h"); f.line(cx, cy, *q[k], "l" if k in low else "h")
        for k in range(6): f.dot(*q[k], "a" if k in low else "o", 4)
        f.dot(cx, cy, "c", 4.6)
        f.text(cx, 100, ("one", "two", "three")[m], size=12)

with Fig("torus", 200) as f:
    f.raw('<path class="wash" fill-rule="evenodd" d="M62 100A66 88 0 1 1 194 100A66 88 0 1 1 62 100ZM106 100A22 40 0 1 1 150 100A22 40 0 1 1 106 100Z"/><ellipse class="l" cx="128" cy="100" rx="66" ry="88"/><ellipse class="l" cx="128" cy="100" rx="22" ry="40"/>')
    for y, k, name in ((188, "a", "pit"), (140, "b", "pass"), (60, "b", "pass"), (12, "a", "peak")):
        f.dot(128, y, k)
        f.text(206, y + 5, name, "start", 13); f.line(136, y, 200, y, "h")
