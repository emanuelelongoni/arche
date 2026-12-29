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

# ---------------------------------------------------------------- What does an average over a small ball tell?
reading("dev.ana.lebesgue.differentiation.grain-of-dust")


def dust(a, b, fine, start=0.0, n=0):
    """The pieces of the dust between a and b; what is shorter than `fine` is not cut any more."""
    piece = lambda m: (1 + 2.0 ** -m) / 2 ** (m + 1)
    w = piece(n)
    if start + w < a or start > b: return []
    if w < fine or n > 40: return [(start, start + w)]
    return dust(a, b, fine, start, n + 1) + dust(a, b, fine, start + piece(n + 1) + 4.0 ** -(n + 1), n + 1)


with Fig("edge", 150) as f:
    for k, name in ((3, "8"), (6, "64"), (9, "512")):
        r, y = 2.0 ** -k, 12 + 44 * (k // 3 - 1)
        X = lambda t: 128 + 88 * (t - .625) / r
        f.box(40, y, 176, 26, "wash", r=0)
        for a, b in dust(.625 - r, .625 + r, r / 60):
            u, v = max(40, X(a)), min(216, X(b))
            if v > u: f.box(u, y, max(v - u, .6), 26, "a", r=0)
        f.text(34, y + 18, f"× {name}", "end", 12)
    f.text(128, 148, "you", size=12); f.line(128, 6, 128, 132, "h")

with Fig("tower", 160) as f:
    X, Y = lambda x: 128 + 26 * x, lambda y: 132 - 12 * y
    f.line(12, Y(0), 244, Y(0))
    f.path(f"M{n1(X(-.25))} {n1(Y(0))}V{n1(Y(9))}H{n1(X(.25))}V{n1(Y(0))}", "l")
    # the shortest centred interval at x that contains the tower has the length 2|x| + 1/2, the mass is 9/2, so the average is above 1 for |x| < 2
    f.line(X(-3), Y(1), X(3), Y(1), "h"); f.text(X(3) + 12, Y(1) + 5, "_t_", "start", 13)
    f.box(X(-2), Y(0) + 4, X(2) - X(-2), 6, "a", r=0); f.text(128, 158, "large averages", size=12)

with Fig("three", 184) as f:
    cx, cy, r = 128, 92, 29
    disc(f, cx, cy, 3 * r); disc(f, cx, cy, 3 * r, "h"); disc(f, cx, cy, r, "l")
    for w, q in ((.5, 24), (2.4, 20), (4.3, 27)):
        d = r + q - 5
        disc(f, cx + d * math.cos(w), cy + d * math.sin(w), q, "h")
    f.dot(cx, cy, "a", 3); f.text(cx - 10, cy - 8, "_C_", size=13)

# ---------------------------------------------------------------- When does one measure have a density for another?
reading("dev.ana.density.decomposition.one-of-two-coins")

with Fig("escape", 150) as f:
    import random
    rng, p, l, path = random.Random(4), .6, 0.0, [0.0]
    for _ in range(600):
        l += math.log2(2 * (p if rng.random() < .5 else 1 - p)); path.append(l)
    low, top = min(path), max(path)
    X, Y = lambda i: 30 + 212 * i / 600, lambda v: 16 + 118 * (top - v) / (top - low)
    f.line(30, Y(0), 246, Y(0), "h"); f.text(22, Y(0) + 5, "1", "end", 13)
    f.path("M" + "L".join(f"{n1(X(i))} {n1(Y(path[i]))}" for i in range(0, 601, 3)), "l")
    f.text(246, 146, "throws", "end", 12)

with Fig("share", 150) as f:
    for i, (m, v, u) in enumerate(((4, 2, "⅓"), (3, 3, "½"), (5, 0, "0"), (2, 6, "¾"), (0, 4, "1"))):
        x = 22 + 46 * i
        f.box(x, 110 - 15 * m, 15, 15 * m, "wash", r=0)
        if v: f.box(x + 16, 110 - 15 * v, 15, 15 * v, "a", r=0)
        f.text(x + 16, 134, u, size=15)
    f.line(14, 110, 244, 110); f.text(8, 134, "_u_", size=13)

with Fig("cantor", 128) as f:
    rows = [(0.0, 1.0)]
    for k in range(4):
        for a, b in rows: f.box(16 + 224 * a, 6 + 31 * k, 224 * (b - a), 12, "a", r=0)
        if k < 3:
            for a, b in rows if k < 3 else (): f.text(16 + 112 * (a + b), 30 + 31 * k, ("1", "½", "¼")[k], size=11)
        rows = [q for a, b in rows for q in ((a, a + (b - a) / 3), (b - (b - a) / 3, b))]

# ---------------------------------------------------------------- When is a function the integral of its derivative?
reading("dev.ana.lebesgue.absolutely-continuous.level-staircase")


def stairs(n):
    if not n: return [(0, 0), (1, 1)]
    c = stairs(n - 1)
    return [(x / 3, y / 2) for x, y in c] + [((x + 2) / 3, (y + 1) / 2) for x, y in c]


with Fig("steps", 190) as f:
    X, Y = lambda x: 40 + 176 * x, lambda y: 182 - 174 * y
    f.line(40, 182, 222, 182, "h"); f.line(40, 4, 40, 182, "h")
    for n in (1, 2, 3):
        f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(y))}" for x, y in stairs(n)), "l" if n == 3 else "h")

with Fig("sun", 150) as f:
    X, Y = lambda x: 14 + 228 * x, lambda y: 128 - 92 * y
    g = lambda x: .45 + .33 * math.sin(9 * x + .4) + .3 * x - .55 * x * x
    top, end, i, N = -9, None, 0, 1200
    vals, runs, at = [g(i / N) for i in range(N + 1)], [], 1
    for i in range(N, -1, -1):
        if vals[i] >= top:
            if end is not None: runs.append(((i + 1) / N, end)); end = None
            top, at = vals[i], i / N
        elif end is None: end = at
    if end is not None: runs.append((0, end))
    for a, b in runs:
        pts = [(a + (b - a) * j / 60) for j in range(61)]
        f.path(f"M{n1(X(a))} {n1(Y(g(b)))}L" + "L".join(f"{n1(X(x))} {n1(Y(min(g(x), g(b))))}" for x in pts) + "Z", "wash")
        f.line(X(a), Y(g(b)), X(b), Y(g(b)), "h"); f.line(X(a), 146, X(b), 146)
    curve(f, g, X, Y, 0, 1)
    disc(f, 238, 22, 7, "l")
    f.arrow(222, 22, 190, 22, k="h")

with Fig("wild", 160) as f:
    X, Y = lambda x: 14 + 330 * x, lambda y: 80 - 158 * y
    curve(f, lambda x: x * x, X, Y, 0, .68, "h"); curve(f, lambda x: -x * x, X, Y, 0, .68, "h")
    # equal steps in 1/x^2, so that each wave has the same number of points
    q = [1 / math.sqrt(1 / .68 ** 2 + t * .12) for t in range(1500)]
    f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(x * x * math.sin(1 / x / x)))}" for x in q) + f"L{n1(X(0))} {n1(Y(0))}", "l")

# ---------------------------------------------------------------- How does a bent map move volume?
reading("dev.ana.lebesgue.change-of-variables.crowded-field")

with Fig("rings", 184) as f:
    for k in (4, 3, 2, 1): disc(f, 128, 92, 21 * k, "h")
    ring = lambda a, b: f.raw(f'<path class="wash" fill-rule="evenodd" d="M{128 - b} 92a{b} {b} 0 1 0 {2 * b} 0a{b} {b} 0 1 0 {-2 * b} 0ZM{128 - a} 92a{a} {a} 0 1 0 {2 * a} 0a{a} {a} 0 1 0 {-2 * a} 0Z"/>')
    ring(21, 42); ring(63, 84)
    import random
    rng = random.Random(2)
    for lo in (21, 63):
        for k in range(26):
            r, w = lo + 21 * rng.random(), 2 * math.pi * rng.random()
            f.dot(128 + r * math.cos(w), 92 + r * math.sin(w), "a", 1.7)

with Fig("double", 170) as f:
    for y, h1, h2, a, b in ((62, 40, 20, "1", "½"), (142, 40, 20, "2", "1")):
        f.box(18, y - h1, 40, h1, "wash", r=0); f.box(146, y - h2, 80, h2, "wash", r=0)
        f.line(12, y, 66, y); f.line(140, y, 236, y)
        f.arrow(80, y - 14, 126, y - 14); f.text(38, y - h1 / 2 + 5, a, size=13); f.text(186, y - h2 / 2 + 5, b, size=13)
        f.text(18, y + 15, "0", size=11); f.text(58, y + 15, "1", size=11); f.text(146, y + 15, "0", size=11); f.text(226, y + 15, "2", size=11)

with Fig("cell", 150) as f:
    g = lambda x, y: (128 + 62 * x + 26 * y + 9 * x * y + 7 * y * y - 7 * x * x, 76 - 18 * x - 42 * y - 5 * x * x + 7 * x * y)
    side = [(-1 + t / 10, -1) for t in range(21)] + [(1, -1 + t / 10) for t in range(21)] + [(1 - t / 10, 1) for t in range(21)] + [(-1, 1 - t / 10) for t in range(21)]
    p = [g(x, y) for x, y in side]
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in p) + "Z", "wash"); f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in p) + "Z", "l")
    # the smallest enlargement of the linear image that contains the bent one
    det = 62 * -42 - 26 * -18
    k = max(max(abs((-42 * (x - 128) - 26 * (y - 76)) / det), abs((18 * (x - 128) + 62 * (y - 76)) / det)) for x, y in p)
    f.path("M" + "L".join(f"{n1(128 + k * (62 * a + 26 * b))} {n1(76 + k * (-18 * a - 42 * b))}" for a, b in ((-1, -1), (1, -1), (1, 1), (-1, 1))) + "Z", "h")
    f.dot(128, 76, "a", 3)

# ---------------------------------------------------------------- The pages of the density theorem and of the substitution
reading("dev.ana.density.decomposition.one-of-two-coins")

with Fig("weight", 140) as f:
    X, Y = lambda x: 16 + 224 * x, lambda y: 116 - 92 * y
    h = lambda x: .3 + .55 * math.exp(-((x - .62) / .17) ** 2) + .25 * math.exp(-((x - .15) / .12) ** 2)
    a, b = .45, .72
    f.path(f"M{n1(X(a))} {n1(Y(0))}L" + "L".join(f"{n1(X(a + (b - a) * i / 40))} {n1(Y(h(a + (b - a) * i / 40)))}" for i in range(41)) + f"L{n1(X(b))} {n1(Y(0))}Z", "wash")
    curve(f, h, X, Y, 0, 1); f.line(16, Y(0), 240, Y(0), "h"); f.line(X(a), Y(0), X(b), Y(0))
    f.text(X(.585), 134, "_A_"); f.text(X(.93), Y(h(.93)) - 10, "_h_")

reading("dev.ana.lebesgue.change-of-variables.crowded-field")

with Fig("boxes", 130) as f:
    for i in range(7):
        f.line(10 + 13 * i, 26, 10 + 13 * i, 104, "h"); f.line(10, 26 + 13 * i, 88, 26 + 13 * i, "h")
    g = lambda x, y: (190 + 13 * (x - 3) + 4 * (y - 3) + .9 * (x - 3) * (y - 3), 65 + 12 * (y - 3) - 3.4 * (x - 3) + .8 * (x - 3) ** 2)
    run = lambda p, q: "M" + "L".join("%s %s" % tuple(n1(v) for v in g(p[0] + (q[0] - p[0]) * t / 20, p[1] + (q[1] - p[1]) * t / 20)) for t in range(21))
    for i in range(7): f.path(run((i, 0), (i, 6)), "h"); f.path(run((0, i), (6, i)), "h")
    f.box(10 + 13 * 4, 26 + 13 * 3, 13, 13, "a", r=0)
    f.path(run((4, 3), (5, 3)) + run((5, 3), (5, 4)).replace("M", "L") + run((5, 4), (4, 4)).replace("M", "L") + run((4, 4), (4, 3)).replace("M", "L") + "Z", "a")
    f.arrow(100, 65, 132, 65)

# ---------------------------------------------------------------- When does the work depend on the way?
reading("dev.ana.flux.work.wind-owes-nothing")

with Fig("step", 150) as f:
    X, Y = lambda t: 20 + 216 * t, lambda t: 112 - 62 * math.sin(2.4 * t) + 34 * t * t
    f.path("M" + "L".join(f"{n1(X(i / 40))} {n1(Y(i / 40))}" for i in range(41)), "l")
    t, d = .42, .16
    x, y = X(t), Y(t); u, v = 216, -62 * 2.4 * math.cos(2.4 * t) + 68 * t
    l = math.hypot(u, v); u, v = u / l, v / l
    F = (52, -58); s = F[0] * u + F[1] * v
    f.arrow(x, y, x + 46 * u, y + 46 * v, k="h", head=5)
    f.arrow(x, y, x + F[0], y + F[1]); f.raw(f'<path class="h" stroke-dasharray="4 4" d="M{n1(x + F[0])} {n1(y + F[1])}L{n1(x + s * u)} {n1(y + s * v)}"/>')
    f.dot(x, y, "a"); f.text(x + F[0] + 12, y + F[1] + 4, "_F_"); f.text(x + 30 * u, y + 30 * v + 24, "_h_")

with Fig("back", 130) as f:
    f.path("M30 100C70 10 170 10 226 70", "l"); f.path("M30 100C90 130 180 124 226 70", "l")
    z = lambda q, t: tuple((1 - t) ** 3 * a + 3 * t * (1 - t) ** 2 * b + 3 * t * t * (1 - t) * c + t ** 3 * d for a, b, c, d in zip(*q))
    up, down = ((30, 100), (70, 10), (170, 10), (226, 70)), ((30, 100), (90, 130), (180, 124), (226, 70))
    f.arrow(*z(up, .5), *z(up, .54), cut=(0, 0)); f.arrow(*z(down, .54), *z(down, .5), cut=(0, 0))
    f.dot(30, 100, "a"); f.dot(226, 70, "a"); f.text(18, 96, "_p_"); f.text(240, 68, "_q_")

with Fig("spiral", 170) as f:
    P = lambda w, r=1: (128 + 84 * r * math.cos(w), 116 + 38 * r * math.sin(w) - 6 * (w + math.pi / 2))
    seg = [(-math.pi / 2 + 2 * math.pi * i / 60) for i in range(61)]
    for r in (1, .45): f.path("M" + "L".join(f"{n1(P(w, r)[0])} {n1(P(w, r)[1])}" for w in seg), "l" if r == 1 else "h")
    for w in seg[::3]: f.line(*P(w), *P(w, .45), "h")
    a, b = P(seg[0]), P(seg[-1])
    f.raw(f'<path class="h" stroke-dasharray="4 4" d="M{n1(a[0])} {n1(a[1])}V{n1(b[1])}"/>'); f.dot(*a, "a"); f.dot(*b, "a"); f.text(b[0] + 18, (a[1] + b[1]) / 2 + 5, "2π", "start", 13)

# ---------------------------------------------------------------- What does a walk round a field know about its inside?
reading("dev.ana.flux.region.wheel-that-knows")

with Fig("cancel", 120) as f:
    f.box(24, 18, 208, 84, "wash", r=0); f.raw('<path class="l" d="M24 18H232V102H24Z"/>')
    f.arrow(119, 88, 119, 34, k="h"); f.arrow(137, 32, 137, 86, k="h"); f.raw('<path class="h" d="M128 18V102"/>')
    for x in (70, 186): f.arrow(x - 14, 102, x + 14, 102); f.arrow(x + 14, 18, x - 14, 18)
    f.arrow(232, 74, 232, 46); f.arrow(24, 46, 24, 74)

with Fig("graphs", 170) as f:
    X, Y = lambda x: 40 + 176 * x, lambda y: 140 - 120 * y
    lo, hi = lambda x: .12 + .3 * (x - .4) ** 2, lambda x: .72 + .18 * math.sin(4 * x)
    f.path("M" + "L".join(f"{n1(X(i / 30))} {n1(Y(lo(i / 30)))}" for i in range(31)) + "L" + "L".join(f"{n1(X(i / 30))} {n1(Y(hi(i / 30)))}" for i in range(30, -1, -1)) + "Z", "wash")
    curve(f, lo, X, Y, 0, 1); curve(f, hi, X, Y, 0, 1); f.line(X(0), Y(lo(0)), X(0), Y(hi(0))); f.line(X(1), Y(lo(1)), X(1), Y(hi(1)))
    f.arrow(X(.45), Y(lo(.5)), X(.6), Y(lo(.6))); f.arrow(X(.6), Y(hi(.6)), X(.45), Y(hi(.45)))
    f.line(24, 152, 232, 152, "h"); f.text(X(0), 168, "_a_"); f.text(X(1), 168, "_b_"); f.text(X(.24), Y(hi(.24)) - 8, "_h_"); f.text(X(.24), Y(lo(.24)) + 18, "_g_")

with Fig("rod", 150) as f:
    E, u = (40, 128), (math.cos(.12), -math.sin(.12)); n = (-math.sin(.12), -math.cos(.12))
    b, r, w = 176, 34, .3
    p = (E[0] + b * u[0], E[1] + b * u[1]); E2 = (E[0] + r * n[0], E[1] + r * n[1]); p2 = (p[0] + r * n[0], p[1] + r * n[1])
    u3 = (math.cos(.12 + w), -math.sin(.12 + w)); p3 = (E2[0] + b * u3[0], E2[1] + b * u3[1])
    f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in (E, p, p2, E2)) + "Z", "wash")
    f.path(f"M{n1(E2[0])} {n1(E2[1])}L{n1(p2[0])} {n1(p2[1])}A{b} {b} 0 0 0 {n1(p3[0])} {n1(p3[1])}Z", "wash")
    f.line(*E, *p); f.line(*E2, *p2, "h"); f.line(*E2, *p3); f.arrow(*E, *E2, k="h", cut=(4, 5))
    f.dot(*E, "a"); f.dot(*E2, "o"); f.dot(*p, "b"); f.dot(*p3, "b"); f.text(E[0] - 4, E[1] + 20, "_E_"); f.text(E[0] + 6, E[1] - 12, "d_r_", "start", 13)
    f.text(E2[0] + 88 * math.cos(.27), E2[1] - 88 * math.sin(.27) + 5, "d_φ_", size=13)

# ---------------------------------------------------------------- Why does the Earth pull as if it were a point?
reading("dev.ana.flux.shell.far-stones")

with Fig("count", 184) as f:
    cx, cy, R = 104, 92, 62
    disc(f, cx, cy, R); disc(f, cx, cy, R, "l")
    q = (cx - 14, cy + 10)
    for k in range(8):
        w = math.pi * k / 4 + .2; f.arrow(q[0] + 92 * math.cos(w), q[1] + 80 * math.sin(w), q[0] + 8 * math.cos(w), q[1] + 8 * math.sin(w), k="h", head=4)
    f.dot(*q, "a")
    s = (228, 60); f.dot(*s, "b")
    for w in (2.86, 3.1): f.raw(f'<path class="l" d="M{n1(s[0] + 218 * math.cos(w))} {n1(s[1] + 218 * math.sin(w))}L{n1(s[0] + 8 * math.cos(w))} {n1(s[1] + 8 * math.sin(w))}" stroke-dasharray="5 4"/>')

# ---------------------------------------------------------------- How do four laws about edges give a wave?
reading("dev.ana.flux.light.two-numbers")

with Fig("curl", 150) as f:
    # the axes: x to the lower left, y to the right, z upwards
    P = lambda x, y, z: (118 - 34 * x + 66 * y, 96 + 26 * x - 66 * z)
    for a in ((1.7, 0, 0), (0, 1.75, 0), (0, 0, 1.35)): f.arrow(*P(0, 0, 0), *P(*a), k="h")
    f.text(P(1.7, 0, 0)[0] - 10, P(1.7, 0, 0)[1] + 8, "_x_", size=13); f.text(P(0, 1.75, 0)[0] + 8, P(0, 1.75, 0)[1] + 16, "_y_", size=13); f.text(P(0, 0, 1.35)[0] + 14, P(0, 0, 1.35)[1] + 8, "_z_", size=13)
    for a, b, name in (((1, 0, 0), (0, 1, 0), "3"), ((0, 1, 0), (0, 0, 1), "1"), ((0, 0, 1), (1, 0, 0), "2")):
        c = [P(*[.2 * (a[i] + b[i]) + .75 * (s * a[i] + t * b[i]) for i in range(3)]) for s, t in ((0, 0), (1, 0), (1, 1), (0, 1))]
        f.path("M" + "L".join(f"{n1(x)} {n1(y)}" for x, y in c) + "Z", "wash")
        for i in range(4): f.arrow(*c[i], *c[(i + 1) % 4], head=4)
        f.text(sum(x for x, _ in c) / 4, sum(y for _, y in c) / 4 + 5, name, size=13)

with Fig("plates", 150) as f:
    f.line(8, 76, 128, 76); f.line(178, 76, 248, 76)
    f.box(128, 48, 5, 56, "a", r=0); f.box(173, 48, 5, 56, "a", r=0)
    for y in (56, 76, 96): f.arrow(137, y, 169, y, k="h", head=4)
    f.raw('<path class="wash" d="M70 34C200 4 200 148 70 118A12 42 0 0 0 70 34Z"/><path class="h" d="M70 34C200 4 200 148 70 118"/><ellipse class="wash" cx="70" cy="76" rx="12" ry="42"/><ellipse class="l" cx="70" cy="76" rx="12" ry="42"/>')
    f.arrow(20, 76, 44, 76); f.text(28, 66, "_I_")

# ---------------------------------------------------------------- What does a push at one place do everywhere?
reading("dev.ana.ends.green.here-and-there")

with Fig("piece", 176) as f:
    X, Y = lambda u: 60 + 150 * u, lambda x: 160 - 144 * x
    c = lambda x: .75 * math.sin(2.1 * x) + .02
    f.raw(f'<path class="h" stroke-dasharray="4 4" d="M{n1(X(0))} 164V8"/>')
    f.path("M" + "L".join(f"{n1(X(c(i / 40)))} {n1(Y(i / 40))}" for i in range(41)), "h")
    a, b = .38, .66
    f.raw('<path class="l" style="stroke-width:4" d="M' + "L".join(f"{n1(X(c(a + (b - a) * i / 20)))} {n1(Y(a + (b - a) * i / 20))}" for i in range(21)) + '"/>')
    for x, s, k in ((a, -1, 40), (b, 1, 56)):
        dx, dy = 150 * 2.1 * .75 * math.cos(2.1 * x), -144; l = math.hypot(dx, dy)
        f.arrow(X(c(x)), Y(x), X(c(x)) + s * k * dx / l, Y(x) + s * k * dy / l, cut=(3, 0))
    m = (a + b) / 2; f.arrow(X(c(m)) - 58, Y(m), X(c(m)) - 6, Y(m)); f.text(X(c(m)) - 70, Y(m) + 5, "_f_")
    f.text(X(c(a)) + 16, Y(a) + 8, "_x_", "start", 13); f.text(X(c(b)) + 16, Y(b) + 12, "_x_ + _h_", "start", 13)

with Fig("triangle", 124) as f:
    X, Y = lambda x: 20 + 216 * x, lambda u: 92 - 300 * u
    s = .3
    f.line(X(0), Y(0), X(1), Y(0), "h"); f.path(f"M{n1(X(0))} {n1(Y(0))}L{n1(X(s))} {n1(Y(s * (1 - s)))}L{n1(X(1))} {n1(Y(0))}")
    f.arrow(X(s), Y(0) - 6, X(s), Y(s * (1 - s)) + 6, k="h"); f.dot(X(0), Y(0)); f.dot(X(1), Y(0))
    f.text(X(0), Y(0) + 22, "0"); f.text(X(s), Y(0) + 22, "_s_"); f.text(X(1), Y(0) + 22, "1")

# ---------------------------------------------------------------- Which tones does an uneven string have?
reading("dev.ana.ends.tones.half-turns")
TONES = (5.0346, 20.519, 46.346)

with Fig("compare", 128) as f:
    X = lambda v: 14 + 226 * v / 105
    for n, t in enumerate(TONES, 1):
        a, b = n * n * math.pi ** 2 / 7, 8 * n * n * math.pi ** 2 / 7
        y = 14 + 28 * (n - 1); f.box(X(a), y, X(b) - X(a), 14, "wash", r=0); f.dot(X(t), y + 7, "a", 4)
    f.line(X(0), 100, X(105), 100, "h")
    for v in (0, 50, 100): f.line(X(v), 97, X(v), 103, "h"); f.text(X(v), 119, str(v), size=12)

with Fig("angle", 200) as f:
    lam, n = TONES[2], 3000; h = 1 / n; u, v, P = 0., 1., []
    for i in range(n + 1):
        P.append((v, u)); x = i * h
        um, vm = u + h / 2 * v / (1 / 7 + x), v - h / 2 * lam * u
        u, v = u + h * vm / (1 / 7 + x + h / 2), v - h * lam * um
    k = 6.8 ** .5  # heights are stretched so that the path is round
    m = max(math.hypot(a, k * b) for a, b in P); X, Y = lambda a: 128 + 92 * a / m, lambda b: 100 - 92 * k * b / m
    f.line(18, 100, 240, 100, "h"); f.line(128, 8, 128, 192, "h")
    f.path("M" + "L".join(f"{n1(X(a))} {n1(Y(b))}" for a, b in P[::20]))
    for j in range(1, n + 1):
        if P[j - 1][1] * P[j][1] < 0 or j == 1: f.dot(X(P[j][0]), 100, "a", 4)
    f.dot(X(P[n][0]), 100, "a", 4)
    q = P[60], P[68]; f.arrow(X(q[0][0]), Y(q[0][1]), X(q[1][0]), Y(q[1][1]), cut=(0, 0))
    f.text(236, 116, "_pu_′", size=13); f.text(140, 18, "_u_", size=13)

with Fig("drum", 150) as f:
    f.box(58, 5, 140, 140, "wash", r=0); f.raw('<path class="l" d="M58 5H198V145H58Z"/>')
    for i in (1, 2): f.line(58, 5 + 140 * i / 3, 198, 5 + 140 * i / 3)
    for i, s in enumerate("+−+"): f.text(128, 5 + 140 * (i + .5) / 3 + 6, s)

# ---------------------------------------------------------------- Is every shape a mixture of tones?
reading("dev.ana.ends.basis.tones-nobody-heard")

with Fig("diagonal", 130) as f:
    X, Y = lambda x: 20 + 216 * x, lambda u: 104 - 360 * u
    f.path(f"M{n1(X(0))} {n1(Y(0))}L" + "L".join(f"{n1(X(i / 40))} {n1(Y(i / 40 * (1 - i / 40)))}" for i in range(41)) + "Z", "wash")
    for i in range(1, 8): s = i / 8; f.path(f"M{n1(X(0))} {n1(Y(0))}L{n1(X(s))} {n1(Y(s * (1 - s)))}L{n1(X(1))} {n1(Y(0))}", "h"); f.dot(X(s), Y(s * (1 - s)), "a", 3)
    curve(f, lambda x: x * (1 - x), X, Y, 0, 1); f.line(X(0), Y(0), X(1), Y(0), "h"); f.text(X(0), 124, "0"); f.text(X(1), 124, "1")

# ---------------------------------------------------------------- What do solutions do near a point where the equation breaks down?
reading("dev.ana.ends.chain.lost-nail")

with Fig("nail", 150) as f:
    X, Y = lambda x: 22 + 214 * x, lambda u: 122 - 104 * u
    f.line(X(0), Y(0), X(1), Y(0), "h")
    for j, e in enumerate((1e-1, 1e-3, 1e-6, 1e-12)):
        xs = [0] + [10 ** (-12 + 12 * i / 160) for i in range(161)]
        f.path("M" + "L".join(f"{n1(X(x))} {n1(Y(1 - math.log(1 + x / e) / math.log(1 + 1 / e)))}" for x in xs if x == 0 or x > 2e-4 or e > x), "l" if j in (0, 3) else "h")
    f.dot(X(0), Y(1)); f.dot(X(1), Y(0)); f.text(X(0), Y(0) + 20, "0"); f.text(X(1), Y(0) + 20, "1")

with Fig("shape", 140) as f:
    def B(z):
        s = t = 1.
        for n in range(1, 70): t *= -z / n / n; s += t
        return s
    X, Y = lambda z: 16 + 224 * z / 36, lambda v: 86 - 72 * v
    f.line(X(0), Y(0), X(36), Y(0), "h"); curve(f, B, X, Y, 0, 36, n=160)
    for i, z in enumerate((1.4458, 7.6178, 18.7218, 34.7601)): f.dot(X(z), Y(0), "a", 3.6); f.text(X(z) + 2, Y(0) + (34 if i in (0, 2) else -12), f"μ{'₁₂₃₄'[i]}", size=13)
