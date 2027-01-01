"""Draw the figures of the readings on remainders. Positions are computed from the numbers they show.

    python3 tools/reading_figures_remainders.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig = df.Fig


def folder(name):
    df.HERE = READINGS / f"dev.nt.remainders.{name}" / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def ring(f, x, y, r, k="h"):
    f.path(f"M{df.n1(x - r)} {df.n1(y)}a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-2 * r} 0", k)


def hour(x, y, r, h, m):
    a = 2 * math.pi * h / m
    return x + r * math.sin(a), y - r * math.cos(a)


def clock(f, x, y, r, m, kinds, label=None, size=15, out=19):
    """A clock with m hours; `kinds` gives the dot of each hour, and the hours in `label` get their number."""
    ring(f, x, y, r)
    for h in range(m):
        px, py = hour(x, y, r, h, m)
        f.dot(px, py, kinds(h), 5.4 if kinds(h) == "a" else 4.2)
        if label is None or h in label:
            tx, ty = hour(x, y, r + out, h, m)
            f.text(tx, ty + 5, str(h), size=size)


# ---------------------------------------------------------------- one modulus forbids
folder("power-classes.eleven-hours")
cubes = {pow(x, 3, 9) for x in range(9)}
sums = {(a + b + c) % 9 for a in cubes for b in cubes for c in cubes}
assert cubes == {0, 1, 8} and sums == set(range(9)) - {4, 5}
with Fig("nine", 212) as f:
    clock(f, 128, 106, 74, 9, lambda h: "a" if h in cubes else "b" if h in sums else "c")
fifth = {5 * s % 10 for s in range(10)}
assert fifth == {0, 5}
with Fig("ten", 200) as f:
    for s in range(10):
        x, t = 20 + 24 * s, 5 * s % 10
        f.line(x, 40, 20 + 24 * t, 150, "h" if s % 2 else "l")
    for s in range(10):
        x = 20 + 24 * s
        f.dot(x, 40, "b")
        f.dot(x, 150, "a" if s in fifth else "c", 5.4 if s in fifth else 3.4)
        f.text(x, 24, str(s), size=15)
        f.text(x, 176, str(s), size=15)
squares, shifted = {x * x % 11 for x in range(11)}, {(y**5 - 4) % 11 for y in range(11)}
assert not squares & shifted
with Fig("meet", 220) as f:
    ring(f, 128, 110, 76)
    for h in range(11):
        x, y = hour(128, 110, 76, h, 11)
        if h in squares:
            f.dot(x, y, "a", 5.4)
        else:
            f.dot(x, y, "b", 2.6)
        if h in shifted:
            ring(f, x, y, 9, "l")
        tx, ty = hour(128, 110, 98, h, 11)
        f.text(tx, ty + 5, str(h), size=15)

# ---------------------------------------------------------------- every modulus agrees
folder("every-clock.half-and-third")
with Fig("clocks", 218) as f:
    for row, (den, ms) in enumerate(((2, (3, 5, 7)), (3, (2, 4, 8)))):
        for col, m in enumerate(ms):
            x, y, r = 44 + 84 * col, 50 + 106 * row, 25
            hand = pow(den, -1, m)
            assert den * hand % m == 1
            clock(f, x, y, r, m, lambda h: "a" if h == hand else "b", {hand}, out=16)
            f.arrow(x, y, *hour(x, y, r, hand, m), 0, cut=(0, 8))
with Fig("sign", 84) as f:
    X = lambda v: 128 + 10.4 * v
    f.line(6, 34, 250, 34, "h")
    for v in range(-11, 12):
        f.dot(X(v), 34, "a" if v % 5 == 2 else "b", 5 if v % 5 == 2 else 2)
    for v in (-8, -3, 2, 7):
        f.text(X(v), 62, str(v).replace("-", "−"), size=15)
    f.text(X(0), 20, "0", size=15)
reach = {6 * x + 10 * y for x in range(-20, 21) for y in range(-20, 21)}
with Fig("values", 84) as f:
    X = lambda v: 16 + 18.6 * v
    f.line(6, 34, 250, 34, "h")
    for v in range(13):
        f.dot(X(v), 34, "a" if v in reach else "c", 7 if v in (6, 10) else 4.4 if v in reach else 3)
    for v in (0, 2, 6, 10):
        f.text(X(v), 62, str(v), size=15)
with Fig("lines", 226) as f:
    p = lambda a, b: (128 + 34 * a, 112 - 34 * b)
    f.line(*p(-3.2, 3.2), *p(3.2, -3.2), "h")
    f.line(*p(-2.2, -3.2), *p(3.4, 2.4), "h")
    for a in range(-3, 4):
        for b in range(-3, 4):
            if a + b == 0:
                f.dot(*p(a, b), "a", 5)
            elif a - b == 1:
                ring(f, *p(a, b), 5, "l")
            else:
                f.dot(*p(a, b), "b", 2)

# ---------------------------------------------------------------- powers that give every number back
folder("power-fixes-all.two-test-numbers")
primes = [p for p in range(2, 14) if 12 % (p - 1) == 0 and all(p % q for q in range(2, p))]
assert primes == [2, 3, 5, 7, 13]
with Fig("rows", 182) as f:
    X = lambda t: 48 + 16 * t
    for t in (0, 12):
        f.line(X(t), 12, X(t), 146, "h")
        f.text(X(t), 170, str(t), size=15)
    for i, p in enumerate(primes):
        y = 22 + 29 * i
        f.text(18, y + 5, str(p), size=16)
        f.line(X(0), y, X(12), y, "h")
        for t in range(0, 13, p - 1):
            f.dot(X(t), y, "a" if t in (0, 12) else "b", 5)
with Fig("plus", 130) as f:
    for i, d in enumerate(d for d in range(1, 13) if 12 % d == 0):
        x = 24 + 42 * i
        f.text(x, 112, str(d), size=16)
        f.arrow(x, 98, x, 56, 0, "h", cut=(2, 2))
        f.text(x, 42, str(d + 1), size=19)
        if d + 1 not in primes:
            f.line(x - 13, 44, x + 13, 27)

# ---------------------------------------------------------------- shuffles
folder("no-permutation.seven-against-three")
with Fig("turn", 212) as f:
    order = [pow(3, i, 7) for i in range(6)]
    assert order == [1, 3, 2, 6, 4, 5]
    ring(f, 128, 106, 66)
    for i, v in enumerate(order):
        a, b = hour(128, 106, 66, i, 6), hour(128, 106, 66, i + 1, 6)
        f.arrow(*a, *b, -14, cut=(9, 9))
        f.dot(*a, "a", 5.4)
        x, y = hour(128, 106, 90, i, 6)
        f.text(x, y + 6, str(v))
values = [(x**4 + 3 * x) % 7 for x in range(7)]
assert sorted(values) == list(range(7))
with Fig("four", 186) as f:
    X = lambda v: 24 + 34.6 * v
    for x, v in enumerate(values):
        f.arrow(X(x), 38, X(v), 146, 0, cut=(6, 7))
    for x in range(7):
        f.dot(X(x), 38, "b")
        f.dot(X(x), 146, "a", 5.2)
        f.text(X(x), 22, str(x), size=16)
        f.text(X(x), 173, str(x), size=16)

# ---------------------------------------------------------------- the second factor
folder("negative-powers.second-factor")
with Fig("pairs", 142) as f:
    X = lambda k: 28 + 40 * (k - 1)
    for k in (1, 2, 3):
        r = (X(7 - k) - X(k)) / 2
        f.path(f"M{X(k)} 84A{r} {r * .72} 0 0 1 {X(7 - k)} 84")
    for k in range(1, 7):
        f.dot(X(k), 84, "a", 5)
        f.text(X(k), 110, "1", size=16)
        f.line(X(k) - 7, 115, X(k) + 7, 115)
        f.text(X(k), 132, str(k), size=16)
quintic = lambda x: (x - 1) * (x - 2) * (x - 3) * (x - 4)
assert quintic(0) == quintic(5) == 24 and quintic(-5) == 3024
with Fig("graph", 206) as f:
    X, Y = lambda x: 40 + 36 * x, lambda y: 176 - 5.2 * y
    f.line(12, Y(0), 246, Y(0), "h")
    f.line(X(0), Y(24), X(5), Y(24), "h")
    pts = [(X(-.18 + i * .0536), Y(quintic(-.18 + i * .0536))) for i in range(101)]
    f.path("M" + "L".join(f"{df.n1(x)} {df.n1(y)}" for x, y in pts))
    for x in (0, 5):
        f.dot(X(x), Y(24), "a", 5.2)
        f.text(X(x), Y(0) + 22, str(x), size=16)
    for x in (1, 2, 3, 4):
        f.dot(X(x), Y(0), "b", 4)
    f.text(X(2.5), Y(24) - 9, "24", size=16)

# ---------------------------------------------------------------- numbers of solutions
folder("warning.never-fifty")
with Fig("layers", 178) as f:
    counts = []
    for x in range(7):
        ox, oy = (10 + 62 * x, 8) if x < 4 else (41 + 62 * (x - 4), 96)
        n = 0
        for y in range(7):
            for z in range(7):
                zero = (x * x + y * y + z * z + x * y + 3 * x + 5) % 7 == 0
                n += zero
                f.dot(ox + 7.6 * y, oy + 46 - 7.6 * z, "a" if zero else "b", 3 if zero else 1)
        counts.append(n)
        f.text(ox + 23, oy + 69, str(n), size=15)
    assert counts == [8, 1, 1, 8, 8, 8, 8]
with Fig("short", 150) as f:
    for i, fill in enumerate((6, 6, 0)):
        x = 26 + 76 * i
        f.path(f"M{x} 16V112H{x + 52}V16", "l")
        for j in range(6):
            f.dot(x + 14 + 24 * (j % 2), 98 - 30 * (j // 2), "a" if j < fill else "c", 6)
        f.text(x + 26, 138, f"_{'xyz'[i]}_")
with Fig("cloud", 150) as f:
    plane = [(x, y) for x in range(3) for y in range(3) if (x * x + y * y) % 3 == 0]
    space = [(x, y, z) for x in range(3) for y in range(3) for z in range(3) if (x * x + y * y + z * z) % 3 == 0]
    assert len(plane) == 1 and len(space) == 9
    for x in range(3):
        for y in range(3):
            f.dot(18 + 19 * x, 92 - 19 * y, "a" if (x, y) in plane else "b", 5.6 if (x, y) in plane else 2.4)
            for z in range(3):
                on = (x, y, z) in space
                f.dot(104 + 15 * x + 50 * z, 122 - 19 * y - 24 * z, "a" if on else "b", 5.6 if on else 2.4)

# ---------------------------------------------------------------- a whole average
folder("selections.a-whole-average")
with Fig("walk", 218) as f:
    steps, at = (4, 4, 3, 1, 2), 0
    seen = [0]
    for s in steps:
        at = (at + s) % 5
        seen.append(at)
    assert seen == [0, 4, 3, 1, 2, 4] and sum(steps[1:]) == 10
    ring(f, 128, 110, 72)
    for u, v in zip(seen, seen[1:]):
        f.arrow(*hour(128, 110, 72, u, 5), *hour(128, 110, 72, v, 5), 9, "h" if u == 0 else "l", cut=(9, 9))
    for h in range(5):
        f.dot(*hour(128, 110, 72, h, 5), "a" if h == 4 else "b", 6 if h == 4 else 4.6)
        x, y = hour(128, 110, 95, h, 5)
        f.text(x, y + 6, str(h))
with Fig("dials", 190) as f:
    terms, chosen = (0, 0, 1, 1, 2), (0, 2, 4)
    assert sum(terms[i] for i in chosen) % 3 == len(chosen) % 3 == 0
    for i, t in enumerate(terms):
        x = 36 + 46 * i
        if i in chosen:
            f.dot(x, 30, "a", 14)
        else:
            ring(f, x, 30, 14)
        f.text(x, 66, str(t))
    for x, word in ((72, "number"), (184, "sum")):
        clock(f, x, 128, 26, 3, lambda h: "a" if h == 0 else "b", (), out=0)
        f.arrow(x, 128, x, 102, 0, cut=(0, 9))
        f.text(x, 178, word, size=15)
with Fig("groups", 142) as f:
    row = (1, 3, 2, 4, 5, 9, 0, 2, 7, 3, 6)
    X = lambda i: 14 + 22.8 * i
    halves = []
    for j in range(5):
        a, b = row[2 * j], row[2 * j + 1]
        assert (a + b) % 2 == 0
        halves.append((a + b) // 2)
    good = (0, 1, 3)
    assert halves == [2, 3, 7, 1, 5] and sum(halves[j] for j in good) % 3 == 0
    for j in range(5):
        f.box(X(2 * j) - 10, 12, 42.8, 44, "wash" if j in good else "wash", 14)
        mid = X(2 * j) + 11.4
        f.line(mid, 58, mid, 92, "l" if j in good else "h")
        f.text(mid, 116, str(halves[j]), size=18)
        if j in good:
            ring(f, mid, 110, 15, "l")
    for i, v in enumerate(row):
        f.text(X(i), 40, str(v), size=17)
with Fig("grow", 232) as f:
    for y, m, start in ((58, 5, [0]), (174, 4, [0, 2])):
        visited, at = [0], 2 % m
        while at != 0:
            visited.append(at)
            at = (at + 2) % m
        assert len(visited) == (5 if m == 5 else 2)
        for u, v in zip(visited, visited[1:] + [0]):
            f.arrow(*hour(128, y, 34, u, m), *hour(128, y, 34, v, m), 7, cut=(8, 8))
        clock(f, 128, y, 34, m, lambda h: "a" if h in visited else "c", size=15, out=17)

# ---------------------------------------------------------------- the pages of two theorems
folder("warning.never-fifty")
with Fig("nine-buttons", 176) as f:
    for i, h in enumerate((1, 0, 2, 1)):
        x = 32 + 64 * i
        clock(f, x, 48, 24, 3, lambda s, h=h: "a" if s == h else "c", label=())
        px, py = hour(x, 48, 24, h, 3)
        f.line(x, 48, px, py, "h")
    for i in range(9):
        ring(f, 24 + 26 * i, 140, 9)
        if i in (1, 4, 5, 7):
            f.dot(24 + 26 * i, 140, "a", 5)
folder("power-classes.eleven-hours")
cubes = {x**3 % 13 for x in range(1, 13)}
assert cubes == {2**s % 13 for s in (0, 3, 6, 9)}
with Fig("thirteen", 226) as f:
    ring(f, 128, 113, 76)
    for s in range(12):
        px, py = hour(128, 113, 76, s, 12)
        f.dot(px, py, "a" if s % 3 == 0 else "c", 5.6 if s % 3 == 0 else 3.6)
        tx, ty = hour(128, 113, 97, s, 12)
        f.text(tx, ty + 5, str(2**s % 13), size=15)
