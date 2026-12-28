"""Draw the figures of the readings on sliding nets and lens spaces. Every position that states something is computed.

    python3 tools/reading_figures_nets_lens.py
"""
import cmath
import math
from itertools import permutations

import drill_figures as df

READINGS = df.HERE.parents[1] / "developments"
Fig, n1 = df.Fig, df.n1
TAU = 2 * math.pi


def reading(name):
    df.HERE = READINGS / name / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def ring_of(n, r, cx, cy, first=0.0):
    """n places on a circle, clockwise from the top."""
    return [(cx + r * math.sin(TAU * i / n + first), cy - r * math.cos(TAU * i / n + first)) for i in range(n)]


def circle(f, x, y, r, k="l", more=""):
    f.raw(f'<circle class="{k}" cx="{n1(x)}" cy="{n1(y)}" r="{n1(r)}"{more}/>')


def dashed(f, d, k="l"):
    f.path(d, k, ' stroke-dasharray="3 4"')


def line(f, p, q, k="h"):
    f.line(*p, *q, k)


def place(f, p, s="", k="c", r=10):
    """A place with something written in it. The hole is dashed."""
    x, y = p
    circle(f, x, y, r, "c")
    if k == "hole":
        circle(f, x, y, r, "x", ' stroke-dasharray="3 3"')
    if s:
        f.text(x, y + 4.5, s)


def step(f, p, q, bend=0, k="l"):
    f.arrow(*p, *q, bend, k, cut=(13, 13))


def compose(*ps):
    """The product of permutations given as dictionaries, the last one first."""
    keys = set().union(*ps)
    out = {}
    for s in keys:
        t = s
        for p in reversed(ps):
            t = p.get(t, t)
        out[s] = t
    return {s: t for s, t in out.items() if s != t}


def cycle(*c):
    return {a: b for a, b in zip(c, c[1:] + c[:1])}


def back(p):
    return {b: a for a, b in p.items()}


# ---------------------------------------------------------------- What can sliding do to the tiles?
reading("dev.comb.nets.group.follow-the-hole")
HEX = [(i, (i + 1) % 6) for i in range(6)]

with Fig("lines", 118) as f:
    for cx, j in ((66, 2), (190, 3)):
        p = ring_of(6, 44, cx, 58)
        for a, b in HEX:
            line(f, p[a], p[b])
        line(f, p[0], p[j], "x")
        for q in p:
            f.dot(*q)

with Fig("round", 184) as f:
    p, q, t = ring_of(6, 58, 128, 92), ring_of(6, 84, 128, 92), ring_of(6, 32, 128, 92)
    for a, b in HEX:
        line(f, p[a], p[b])
    for i in range(6):
        place(f, p[i], str(i), "hole" if i == 0 else "c")
    dashed(f, "M%s %sA32 32 0 1 1 %s %s" % tuple(map(n1, (*t[0], *ring_of(6, 32, 128, 92, -.35)[0]))), "h")
    # The hole passes 1, 2, ..., 5 and comes home. The tile from i goes to i - 1, and the one from 1 to 5.
    tiles = {i: i for i in range(1, 6)}
    hole = 0
    for w in (1, 2, 3, 4, 5, 0):
        tiles[hole] = tiles.pop(w)
        hole = w
    goes = {t0: s for s, t0 in tiles.items()}
    assert goes == cycle(5, 4, 3, 2, 1)
    for a, b in goes.items():
        if (a - b) % 6 == 1:
            step(f, q[a], q[b], -9)
        else:
            f.path("M%s %sC%s %s %s %s %s %s" % tuple(map(n1, (q[a][0], q[a][1] - 11, q[a][0] - 6, 2, q[b][0] + 6, 2, q[b][0], q[b][1] - 11))), "l")
            f.path("M%s %sl4.5 7l4 -7" % (n1(q[b][0] - 4.5), n1(q[b][1] - 18)), "l")

with Fig("triangle", 150) as f:
    def small(x, y, tiles):
        p = [(x, y), (x + 34, y + 34), (x - 34, y + 34)]
        p = [p[0], p[1], p[2]]
        for a, b in ((0, 1), (1, 2), (0, 2)):
            line(f, p[a], p[b])
        for s in range(3):
            place(f, p[s], "_%s_" % tiles[s] if tiles[s] else "", "c" if tiles[s] else "hole")
    now = ["", "a", "b"]
    seen = [now[:]]
    hole = 0
    for w in (1, 2, 0):
        now[hole], now[w] = now[w], ""
        hole = w
        seen.append(now[:])
    assert seen[-1] == ["", "b", "a"]
    for i, tiles in enumerate(seen):
        small(60 + 136 * (i % 2), 18 + 76 * (i // 2), tiles)
    step(f, (100, 36), (156, 36)); step(f, (156, 62), (100, 88)); step(f, (100, 112), (156, 112))

with Fig("colours", 128) as f:
    for cx, j in ((66, 3), (190, 2)):
        p = ring_of(6, 44, cx, 64)
        for a, b in HEX:
            line(f, p[a], p[b])
        line(f, p[0], p[j], "l")
        for i, q in enumerate(p):
            f.dot(*q, "a" if i % 2 == 0 else "c", 6)
        for i, q in enumerate(ring_of(6, 58, cx, 64)):
            f.text(q[0], q[1] + 4.5, str(i), size=11)
        clash = [e for e in HEX + [(0, j)] if (e[0] - e[1]) % 2 == 0]
        assert len(clash) == (1 if j == 2 else 0)

with Fig("gate", 118) as f:
    c = (128, 59)
    L, R = [(58, 24), (58, 94)], [(198, 24), (198, 94)]
    for side in (L, R):
        line(f, c, side[0]); line(f, c, side[1]); line(f, *side)
    place(f, c, k="hole")
    for q, s in zip(L + R, "abcd"):
        place(f, q, f"_{s}_")

# ---------------------------------------------------------------- How can one move only three tiles?
reading("dev.comb.nets.wilson.undo-in-the-wrong-order")

with Fig("share", 168) as f:
    x, y = (128, 26), (128, 142)
    p = {s: (128 + d * a, b) for d, w in ((-1, "l"), (1, "r")) for s, (a, b) in zip((w + "1", w + "2", w + "3", w + "4"), ((44, 14), (84, 54), (84, 114), (44, 154)))}
    for w in "lr":
        way = [x] + [p[w + i] for i in "1234"] + [y]
        for a, b in zip(way, way[1:]):
            line(f, a, b)
    line(f, x, y, "l")
    for q in p.values():
        f.dot(*q, "a")
    place(f, x, "_x_", "hole"); place(f, y, "_y_")
    f.text(66, 88, "_L_"); f.text(190, 88, "_R_")

# The tiles from y, l, r after left, right, left back, right back.
sig, tau = cycle("y", "l1", "l2", "l3", "l"), cycle("y", "r1", "r2", "r3", "r")
kappa = compose(back(tau), back(sig), tau, sig)
assert kappa == cycle("y", "r", "l")
with Fig("three", 128) as f:
    p = {"y": (128, 100), "l": (58, 38), "r": (198, 38)}
    for s, t in kappa.items():
        step(f, p[s], p[t], 14)
    for s, q in p.items():
        place(f, q, f"_{s}_")


def theta(f, counts, w, top, low, name=True):
    """Two ends and three ways, drawn as arcs. Returns the places on each way, from x to y."""
    x, y = (128, top), (128, low)
    out = []
    for d, n in zip((-1, 0, 1), counts):
        at = lambda t: (128 + d * w * math.sin(math.pi * t) ** .8, top + (low - top) * t)
        pts = [at(i / 40) for i in range(41)]
        f.path("M" + "L".join(f"{n1(a)} {n1(b)}" for a, b in pts), "h")
        out.append([at((i + 1) / (n + 1)) for i in range(n)])
    return x, y, out


with Fig("ways", 162) as f:
    x, y, ways = theta(f, (2, 3, 4), 82, 24, 138)
    for w in ways:
        for q in w:
            f.dot(*q)
    place(f, x, "_x_", "hole"); place(f, y, "_y_")
    z = ways[2][1]
    f.text(z[0] + 13, z[1] + 4.5, "_z_", "start")

# Ways with 3, 3 and 3 places. The round on two ways goes out on the outer way and home on the middle one.
names = [[f"{w}{i}" for i in range(3)] for w in "abc"]
left, right = (cycle(*names[w], "y", *names[1][::-1]) for w in (0, 2))
kap = compose(back(right), back(left), right, left)
assert len(kap) == 4 and all(kap[kap[s]] == s for s in kap), kap
assert kap["a2"] == "c2" and kap["b0"] == "b1", kap
with Fig("two", 172) as f:
    x, y, ways = theta(f, (3, 3, 3), 84, 24, 148)
    p = {n: q for ns, qs in zip(names, ways) for n, q in zip(ns, qs)} | {"y": y}
    for q in p.values():
        f.dot(*q)
    done = set()
    for s, t in kap.items():
        if s in done:
            continue
        done |= {s, t}
        f.dot(*p[s], "a", 6); f.dot(*p[t], "a", 6)
        bend = 20 if s[0] != t[0] else 24
        f.arrow(*p[s], *p[t], bend, "x", cut=(9, 9)); f.arrow(*p[t], *p[s], bend, "x", cut=(9, 9))
    place(f, x, "_x_", "hole")
    place(f, y, "_y_")

# The right ring as a clock with seven tiles, and the pair of exchanges before and after a turn by j = 2.
hours = names[2] + ["y"] + names[1][::-1]
z = next(s for s in kap if s[0] == "a")
e = kap[z]
fg = [s for s in kap if s not in (z, e)]
turned = compose(*[back(right)] * 2, kap, *[right] * 2)
assert z in turned and set(turned) & set(kap) == {z}
with Fig("shift", 190) as f:
    p = dict(zip(hours, ring_of(7, 62, 150, 95)))
    q = dict(zip(hours, ring_of(7, 80, 150, 95)))
    circle(f, 150, 95, 62, "h")
    p[z] = (34, 95)
    for pair, k, mark in ((kap, "l", ""), (turned, "x", "′")):
        e1 = pair[z]
        a, b = [s for s in pair if s not in (z, e1)]
        line(f, p[z], p[e1], k); line(f, p[a], p[b], k)
        for s, n in ((e1, "e"), (a, "f"), (b, "g")):
            f.text(q[s][0], q[s][1] + 4.5, f"_{n}_{mark}")
    for s in hours:
        f.dot(*p[s])
    f.dot(*p[z]); f.text(34, 118, "_z_")

with Fig("ears", 158) as f:
    p = ring_of(7, 50, 104, 80)
    for i in range(7):
        line(f, p[i], p[(i + 1) % 7], "l")
    ear = [p[1], (188, 30), (214, 66), (200, 104), p[3]]
    for a, b in zip(ear, ear[1:]):
        line(f, a, b, "x")
    second = [p[4], (128, 150), (196, 144), ear[3]]
    for a, b in zip(second, second[1:]):
        dashed(f, "M%s %sL%s %s" % tuple(map(n1, (*a, *b))))
    for q in p + ear[1:4] + second[1:3]:
        f.dot(*q)

# ---------------------------------------------------------------- Why do seven places refuse?
reading("dev.comb.nets.seven.the-net-that-refuses")
WAYS = (("inf",), ("0", "1"), ("4", "3"))
SHOWN = {"inf": "∞"}


def seven(f, top, low, w, cx=128, mark=True):
    p = {"x": (cx, top), "2": (cx, low), "inf": (cx - w, (top + low) / 2)}
    for i, (a, b) in enumerate((("0", "4"), ("1", "3"))):
        p[a] = (cx, top + (low - top) * (i + 1) / 3)
        p[b] = (cx + w, top + (low - top) * (.26 + .48 * i))
    return p


def lines(way):
    s = ("x", *way, "2")
    return list(zip(s, s[1:]))


with Fig("rings", 112) as f:
    for i, out in enumerate(((0, 1), (1, 2), (0, 2))):
        p = seven(f, 12, 84, 26, 44 + 84 * i)
        for j, way in enumerate(WAYS):
            for a, b in lines(way):
                line(f, p[a], p[b], "l" if j in out else "h")
        for s, q in p.items():
            if s != "x":
                f.dot(*q, r=3.6)
        circle(f, *p["x"], 5, "c")
        f.text(44 + 84 * i, 106, str(2 + sum(len(WAYS[j]) for j in out)))

with Fig("two", 116) as f:
    for cx, (o, h) in ((44, (0, 2)), (128, (0, 1)), (212, (1, 2))):
        p = {j: (cx + 28 * (j - 1), 56) for j in range(3)}
        for j in range(3):
            c = cx + 56 * (j - 1)
            f.path(f"M{cx} 12Q{n1(c)} 56 {cx} 100", "h")
        for j, k, down in ((o, "l", True), (h, "x", False)):
            f.path(f"M{cx} 12Q{n1(cx + 56 * (j - 1))} 56 {cx} 100", k)
            m = (cx + 28 * (j - 1), 56)
            d = 4 if down else -4
            f.path(f"M{n1(m[0] - 4)} {m[1] - d}L{n1(m[0])} {m[1] + d}L{n1(m[0] + 4)} {m[1] - d}", k)
        circle(f, cx, 12, 5, "c"); f.dot(cx, 100)
    f.text(86, 61, "="); f.text(170, 61, "+")


def along(walk):
    """Where the tiles go when the hole takes this walk from x to x."""
    tiles = {s: s for s in ("inf", "0", "1", "2", "3", "4")}
    hole = "x"
    for w in walk + ["x"]:
        tiles[hole] = tiles.pop(w)
        hole = w
    return {t: s for s, t in tiles.items() if s != t}


LONG, SHORT = along(["4", "3", "2", "1", "0"]), along(["inf", "2", "1", "0"])
assert LONG == cycle("0", "1", "2", "3", "4") and SHORT == cycle("0", "1", "2", "inf")


def numbered(name, moves):
    with Fig(name, 186) as f:
        p = seven(f, 20, 164, 84)
        for way in WAYS:
            for a, b in lines(way):
                line(f, p[a], p[b])
        for a, b in moves.items():
            if {a, b} in ({"4", "0"}, {"inf", "0"}):
                d = 1 if a == "4" else -1
                (x, y), (u, v) = p[a], p[b]
                f.path(f"M{n1(x - 6 * d)} {n1(y - 13)}C{n1(x - 22 * d)} {n1(4 if d > 0 else 14)} {n1(u + 24 * d)} {n1(34)} {n1(u + 14 * d)} {n1(v - 6)}", "x")
                f.path(f"M{n1(u + 21 * d)} {n1(v - 13)}L{n1(u + 13.5 * d)} {n1(v - 6)}L{n1(u + 23 * d)} {n1(v - 4)}", "x")
            else:
                step(f, p[a], p[b], -14 if {a, b} == {"0", "1"} else 14 if a == "inf" or b == "inf" else 12, "x")
        for s, q in p.items():
            place(f, q, "_x_" if s == "x" else SHOWN.get(s, s), "hole" if s == "x" else "c")


numbered("clock", LONG)
numbered("short", SHORT)

# The classes, and what an exchange of the tiles on 0 and 1 does with them.
POINTS = [0, 1, 2, 3, 4, 5]                      # 5 stands for infinity
inverse = {1: 1, 2: 3, 3: 2, 4: 4}


def value(a, b, c, d, z):
    n, m = (a, c) if z == 5 else ((a * z + b) % 5, (c * z + d) % 5)
    return 5 if m == 0 else n * inverse[m] % 5


MAPS = {tuple(value(a, b, c, d, z) for z in POINTS) for a in range(5) for b in range(5) for c in range(5) for d in range(5) if (a * d - b * c) % 5}
assert len(MAPS) == 120
cls, first = {}, []
for pos in permutations(POINTS):
    if pos not in cls:
        first.append(pos)
        for m in MAPS:
            cls[tuple(m[z] for z in pos)] = len(first) - 1
assert len(first) == 6
pairs = {tuple(sorted((i, cls[(pos[1], pos[0]) + pos[2:]]))) for i, pos in enumerate(first)}
for pos, i in cls.items():
    assert tuple(sorted((i, cls[(pos[1], pos[0]) + pos[2:]]))) in pairs
assert len(pairs) == 3
with Fig("pairs", 130) as f:
    p = ring_of(6, 48, 128, 65, TAU / 12)
    order = [i for pair in sorted(pairs) for i in pair]
    at = dict(zip(order, (0, 5, 1, 4, 2, 3)))
    for a, b in pairs:
        f.arrow(*p[at[a]], *p[at[b]], 9, "x", cut=(14, 14)); f.arrow(*p[at[b]], *p[at[a]], 9, "x", cut=(14, 14))
    for i in range(6):
        circle(f, *p[at[i]], 11, "wash"); circle(f, *p[at[i]], 11, "l")

# ---------------------------------------------------------------- Which numbers give the same space?
reading("dev.top.lens.two-rings.glued-in-five-ways")


def ellipse(f, x, y, a, b, k="l", more=""):
    f.raw(f'<ellipse class="{k}" cx="{n1(x)}" cy="{n1(y)}" rx="{n1(a)}" ry="{n1(b)}"{more}/>')


def tyre(f, x, y, a=54, b=34):
    ellipse(f, x, y, a, b, "wash"); ellipse(f, x, y, a, b)
    f.path(f"M{n1(x - .5 * a)} {n1(y - 3)}Q{n1(x)} {n1(y + .52 * b)} {n1(x + .5 * a)} {n1(y - 3)}")
    f.path(f"M{n1(x - .4 * a)} {n1(y + 1)}Q{n1(x)} {n1(y - .36 * b)} {n1(x + .4 * a)} {n1(y + 1)}")


def on_tyre(x, y, along_, round_, a=54, b=34):
    """A point of the skin, seen a little from above, and whether it is in front."""
    A, r = .725 * a, .275 * a
    tilt = b / a
    rho = A + r * math.cos(round_)
    X, Y, Z = rho * math.cos(along_), rho * math.sin(along_), r * math.sin(round_)
    return x + X, y - Y * tilt * .8 - Z * .75, (-math.cos(round_) * math.sin(along_) * .8 + math.sin(round_) * .75) > -.02


def winding_line(f, x, y, p, q, a=54, b=34):
    run, pts = [], [on_tyre(x, y, TAU * p * t / 600, TAU * q * t / 600, a, b) for t in range(601)]
    for u, v, front in pts + [(0, 0, False)]:
        if front:
            run.append(f"{n1(u)} {n1(v)}")
        elif len(run) > 1:
            f.path("M" + "L".join(run), "x"); run = []
        else:
            run = []


with Fig("skins", 98) as f:
    tyre(f, 66, 46); tyre(f, 190, 46)
    winding_line(f, 66, 46, 2, 1)
    pts = [on_tyre(190, 46, -TAU / 4, TAU * t / 40) for t in range(41)]
    front = [p for p in pts if p[2]]
    front.sort(key=lambda p: p[1])
    f.path("M" + "L".join(f"{n1(a)} {n1(b)}" for a, b, _ in front), "x")
    f.arrow(176, 84, 84, 84, -12, "h", cut=(4, 4))

with Fig("slice", 104) as f:
    # a slice in front, and the rest as a bent cylinder
    A, tilt = 40, .62
    lo, hi = math.radians(-70), math.radians(250)
    P = lambda r, t: (96 + r * math.cos(t), 48 - r * tilt * math.sin(t))
    n = 40
    outer_, inner_ = ([P(r, lo + (hi - lo) * i / n) for i in range(n + 1)] for r in (62, 26))
    d = "M" + "L".join(f"{n1(a)} {n1(b)}" for a, b in outer_ + inner_[::-1]) + "Z"
    f.path(d, "wash"); f.path(d, "l")
    ellipse(f, 214, 52, 9, 17, "wash"); f.path("M208 35H214M208 69H214"); ellipse(f, 214, 52, 9, 17, "x")
    f.path("M208 35A9 17 0 0 0 208 69")
    f.text(96, 98, "a ball"); f.text(212, 98, "a slice")

with Fig("sphere", 158) as f:
    ox, oy, R = 70, 128, 104
    f.path(f"M{ox} 14V{oy}H190", "h")
    m = (ox + R * math.sqrt(.5), oy - R * math.sqrt(.5))
    f.path(f"M{ox} {oy - R}A{R} {R} 0 0 1 {n1(m[0])} {n1(m[1])}", "l")
    f.path(f"M{n1(m[0])} {n1(m[1])}A{R} {R} 0 0 1 {ox + R} {oy}", "x")
    f.dot(*m, "c", 5)
    f.text(ox - 12, 24, "|_w_|", "end"); f.text(190, oy + 18, "|_z_|")
    f.text(ox + 58, oy - 102, "one ring", "start"); f.text(ox + 104, oy - 44, "the other", "start"); f.text(m[0] + 10, m[1] + 2, "the skin", "start")

with Fig("families", 140) as f:
    for cx, p_ in ((66, 5), (190, 7)):
        p = ring_of(p_, 44, cx, 70)
        q = ring_of(p_, 58, cx, 70)
        circle(f, cx, 70, 44, "h")
        for a in range(1, p_):
            for b in range(a + 1, p_):
                if (a + b) % p_ == 0:
                    line(f, p[a], p[b], "l")
                elif a * b % p_ in (1, p_ - 1):
                    dashed(f, "M%s %sL%s %s" % tuple(map(n1, (*p[a], *p[b]))))
        for i in range(1, p_):
            f.dot(*p[i], "a" if i in (1, p_ - 1) else "c", 5.5)
            f.text(q[i][0], q[i][1] + 4.5, str(i), size=11.5)

# ---------------------------------------------------------------- Why do the zeros come in fives?
reading("dev.top.lens.equivariant.zeros-in-fives")

with Fig("cross", 92) as f:
    def rounds(s, n=360):
        z = [cmath.exp(1j * TAU * i / n) for i in range(n)]
        w = [(1 - s) * a + s * a ** 6 for a in z]
        return w, round(sum(cmath.phase(w[(i + 1) % n] / w[i]) for i in range(n)) / TAU) if s != .5 else None
    for cx, s in ((44, .4), (128, .5), (212, .6)):
        w, k = rounds(s)
        assert k == {.4: 1, .5: None, .6: 6}[s]
        f.path("M" + "L".join(f"{n1(cx + 36 * a.real)} {n1(40 - 36 * a.imag)}" for a in w[::2]) + "Z", "l")
        f.dot(cx, 40, "c", 3)
        f.text(cx, 90, str(k) if k else "–")

with Fig("rooms", 190) as f:
    c, r1, r2 = (128, 95), 38, 82
    P = lambda r, t: (c[0] + r * math.cos(t), c[1] - r * math.sin(t))
    a, b = 0, TAU / 5
    f.path("M%s %sA%d %d 0 0 0 %s %sL%s %sA%d %d 0 0 1 %s %sZ" % (*map(n1, P(r2, a)), r2, r2, *map(n1, P(r2, b)), *map(n1, P(r1, b)), r1, r1, *map(n1, P(r1, a))), "wash")
    circle(f, *c, r1, "l"); circle(f, *c, r2, "l")
    for j in range(5):
        line(f, P(r1, TAU * j / 5), P(r2, TAU * j / 5), "l")
        f.dot(*P(66, TAU * j / 5 + .42), "c", 4.4)
        f.arrow(*P(r2 + 9, TAU * j / 5 + .75), *P(r2 + 9, TAU * j / 5 + 1.75), 12, "h", cut=(0, 0))
    f.text(c[0], c[1] + 4.5, "_F_₀"); f.text(226, 22, "_F_₁")

with Fig("walls", 88) as f:
    f.line(18, 44, 74, 44, "h"); f.dot(18, 44); f.dot(74, 44)
    circle(f, 128, 44, 28, "wash"); circle(f, 128, 44, 28, "l")
    circle(f, 210, 44, 28, "wash"); circle(f, 210, 44, 28, "l")
    f.path("M182 44A28 9 0 0 0 238 44"); dashed(f, "M182 44A28 9 0 0 1 238 44")
    for x, s in ((46, "1"), (128, "2"), (210, "3")):
        f.text(x, 88, s)

# ---------------------------------------------------------------- Can two spaces have the same loops?
reading("dev.top.lens.square.same-threads")

with Fig("lift", 122) as f:
    a, b, c, d = (62, 26), (194, 26), (62, 100), (194, 100)
    for p, s in ((a, "_S_³"), (b, "_S_³"), (c, "_L_(5, 1)"), (d, "_L_(5, 2)")):
        f.text(p[0], p[1] + 4.5, s)
    f.arrow(*a, *b, 0, "x", cut=(16, 16)); f.arrow(*c, *d, 0, "l", cut=(30, 30))
    f.arrow(*a, *c, 0, "l", cut=(12, 14)); f.arrow(*b, *d, 0, "l", cut=(12, 14))
    f.text(128, 18, "_F_"); f.text(128, 116, "_f_")

with Fig("homotopy", 104) as f:
    c = (128, 52)
    f.raw(f'<path class="wash" fill-rule="evenodd" d="M{c[0] - 46} 52a46 46 0 1 0 92 0a46 46 0 1 0 -92 0M{c[0] - 18} 52a18 18 0 1 0 36 0a18 18 0 1 0 -36 0"/>')
    circle(f, *c, 46, "h"); circle(f, *c, 18, "h"); circle(f, *c, 32, "x")
    for i in range(8):
        t = TAU * i / 8 + .2
        for r, s in ((46, 32), (18, 32)):
            f.arrow(c[0] + r * math.cos(t), c[1] + r * math.sin(t), c[0] + s * math.cos(t), c[1] + s * math.sin(t), 0, "h", cut=(0, 2), head=3)

with Fig("clocks", 140) as f:
    for cx, p_ in ((66, 5), (190, 7)):
        p, q = ring_of(p_, 44, cx, 70), ring_of(p_, 58, cx, 70)
        circle(f, cx, 70, 44, "h")
        good = {s * k * k % p_ for k in range(1, p_) for s in (1, -1)}
        assert len(good) == (2 if p_ == 5 else 6)
        for i in range(1, p_):
            f.dot(*p[i], "a" if i in good else "c", 5.5)
            f.text(q[i][0], q[i][1] + 4.5, str(i), size=11.5)
