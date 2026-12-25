"""Draw the figures of the readings on logic and sets. What a figure asserts is computed from the maps themselves.

    python3 tools/reading_figures_logic.py
"""
import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def into(reading):
    df.HERE = READINGS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def faint(f, x, y, u, v, bend=0):
    """An arrow that could also be another one: dashed."""
    start = len(f.out)
    f.arrow(x, y, u, v, bend)
    f.out[start] = f.out[start].replace("/>", ' stroke-dasharray="3 4"/>')


def injective(m):
    return len(set(m.values())) == len(m)


# ------------------------------------------------- when can a map be undone?
into("dev.set.maps.composite.the-way-back")

with Fig("halves", 156) as f:
    X = lambda n: 24 + 34.6 * n
    top, bottom = 34, 122
    for n in range(7):
        f.text(X(n), top - 14, str(n), size=13)
        f.text(X(n), bottom + 24, str(n), size=13)
    for n in range(4):                                  # doubling, and halving on the even numbers
        assert (2 * n) // 2 == n
        if n == 0:
            f.arrow(X(0) - 3, top, X(0) - 3, bottom); f.arrow(X(0) + 3, bottom, X(0) + 3, top)
        else:
            f.arrow(X(n), top, X(2 * n), bottom, -7); f.arrow(X(2 * n), bottom, X(n), top, -7)
    for n in range(7):
        f.dot(X(n), top, "a"); f.dot(X(n), bottom, "a" if n % 2 == 0 else "c")

with Fig("columns", 214) as f:
    maps = [("neither", 3, {0: 0, 1: 0, 2: 2}), ("injective", 4, {0: 0, 1: 2, 2: 3}),
            ("surjective", 2, {0: 0, 1: 0, 2: 1}), ("bijective", 3, {0: 1, 1: 0, 2: 2})]
    for i, (name, m, g) in enumerate(maps):
        onto = set(g.values()) == set(range(m))
        assert name == {(0, 0): "neither", (1, 0): "injective", (0, 1): "surjective", (1, 1): "bijective"}[(injective(g), onto)]
        cx, cy = 64 + 128 * (i % 2), 14 + 108 * (i // 2)
        at = lambda k, n: cx + 27 * (k - (n - 1) / 2)
        for a, b in g.items():
            f.arrow(at(a, 3), cy, at(b, m), cy + 56)
        for a in range(3):
            f.dot(at(a, 3), cy, "a")
        for b in range(m):
            f.dot(at(b, m), cy + 56, "b" if b in g.values() else "c")
        f.text(cx, cy + 82, name, size=13)

with Fig("free", 124) as f:
    g = {0: 0, 1: 2}
    top, bottom = [(92, 22), (164, 22)], [(38 + 60 * k, 100) for k in range(4)]
    assert 2 ** (4 - len(g)) == 4
    for a, b in g.items():
        f.arrow(*bottom[b], *top[a])
    for b in range(4):
        if b not in g.values():
            for a in range(2):
                faint(f, *bottom[b], *top[a])
    for a in range(2):
        f.dot(*top[a], "a")
    for b in range(4):
        f.dot(*bottom[b], "a" if b in g.values() else "c")
    f.text(14, 27, "_X_"); f.text(14, 105, "_Y_")

with Fig("choose", 142) as f:
    pick = {0: 0, 1: 3, 2: 4, 3: 7}
    X = lambda m: 20 + 31 * m
    for n in range(4):
        assert pick[n] // 2 == n
        cx = (X(2 * n) + X(2 * n + 1)) / 2
        for m in (2 * n, 2 * n + 1):
            f.line(X(m), 34, cx, 106, "l" if m == pick[n] else "h")
        for m in (2 * n, 2 * n + 1):
            f.dot(X(m), 34, "a" if m == pick[n] else "c"); f.text(X(m), 18, str(m), size=13)
        f.dot(cx, 106, "b"); f.text(cx, 130, str(n), size=13)

with Fig("accident", 134) as f:
    f.arrow(100, 14, 70, 64); f.arrow(70, 64, 100, 114); f.arrow(130, 64, 100, 114)
    f.dot(100, 14, "a"); f.dot(70, 64, "a"); f.dot(130, 64, "c"); f.dot(100, 114, "a")
    f.text(70, 38, "_f_"); f.text(70, 98, "_g_"); f.text(130, 98, "_g_")
    f.text(176, 19, "_X_"); f.text(176, 69, "_Y_"); f.text(176, 119, "_Z_")


# ------------------------------------------------- what does a map do to subsets?
into("dev.set.maps.there-and-back.questions-at-a-distance")

with Fig("squares", 130) as f:
    X = Y = lambda n: 128 + 28 * n
    f.box(X(-3) - 13, 24, X(-1) - X(-3) + 26, 24, r=12); f.box(X(1) - 13, 24, X(3) - X(1) + 26, 24, r=12)
    for n in range(-4, 5):
        f.line(X(n), 41, Y(abs(n)), 100, "l" if 1 <= abs(n) <= 3 else "h")
    for n in range(-4, 5):
        f.dot(X(n), 36, "c" if abs(n) in (0, 4) else "a" if n < 0 else "b"); f.text(X(n), 18, str(n).replace("-", "−"), size=13)
    for m in range(5):
        f.dot(Y(m), 104, "a" if 1 <= m <= 3 else "c"); f.text(Y(m), 126, str(m * m), size=13)

with Fig("question", 170) as f:
    g, B = {0: 0, 1: 0, 2: 1, 3: 2, 4: 3}, {0, 2}
    xs, ys, zs = [40 + 36 * k for k in range(5)], [50 + 41 * k for k in range(4)], {1: 82, 0: 142}
    for a, b in g.items():
        f.arrow(xs[a], 20, ys[b], 82)
    for b in range(4):
        f.arrow(ys[b], 82, zs[int(b in B)], 142)
    for a, b in g.items():
        f.dot(xs[a], 20, "a" if b in B else "c")
    for b in range(4):
        f.dot(ys[b], 82, "a" if b in B else "c")
    f.dot(zs[1], 142, "a"); f.dot(zs[0], 142, "c")
    f.text(zs[1], 165, "1"); f.text(zs[0], 165, "0")
    f.text(236, 25, "_X_"); f.text(236, 87, "_Y_"); f.text(240, 56, "_f_"); f.text(240, 118, "_χ_"); f.text(249, 122, "_B_", size=10)

with Fig("round", 118) as f:
    # squares: {3} -> {9} -> {-3, 3}, and {4, 5} -> {-2, 2} -> {4}
    assert {n for n in range(-9, 10) if n * n == 9} == {-3, 3} and {n for n in range(-9, 10) if n * n in (4, 5)} == {-2, 2}
    f.dot(24, 34, "b"); f.dot(74, 34, "a"); f.dot(49, 86, "b")
    f.line(24, 40, 46, 81, "h"); f.line(74, 40, 52, 81)
    f.text(24, 20, "−3", size=13); f.text(74, 20, "3", size=13); f.text(49, 110, "9", size=13)
    f.dot(150, 34, "b"); f.dot(200, 34, "b"); f.dot(175, 86, "a"); f.dot(225, 86, "a")
    f.line(150, 40, 172, 81); f.line(200, 40, 178, 81)
    f.text(150, 20, "−2", size=13); f.text(200, 20, "2", size=13); f.text(175, 110, "4", size=13); f.text(225, 110, "5", size=13)


# ------------------------------------------------- what does a map forget?
into("dev.set.maps.quotient.what-a-map-forgets")


def blocks(xs, g):
    return [[x for x in xs if g(x) == v] for v in dict.fromkeys(map(g, xs))]


with Fig("sorted", 128) as f:
    for x in range(-3, 9):
        r, k = x % 3, (x + 3) // 3
        f.dot(74 + 46 * k, 22 + 42 * r, "abc"[r]); f.text(74 + 46 * k + (11 if x < 0 else 9), 27 + 42 * r, str(x).replace("-", "−"), at="start", size=13)
    for r in range(3):
        f.text(22, 27 + 42 * r, str(r)); f.line(40, 10 + 42 * r, 40, 34 + 42 * r, "h")

with Fig("five", 334) as f:
    sortings = [{0: 0, 1: 1, 2: 2}, {0: 0, 1: 0, 2: 1}, {0: 0, 1: 1, 2: 0}, {0: 0, 1: 1, 2: 1}, {0: 0, 1: 0, 2: 0}]
    every = {tuple(sorted(map(tuple, blocks(range(3), lambda x: g[x])))) for g in ({0: a, 1: b, 2: c} for a in range(3) for b in range(3) for c in range(3))}
    assert len(every) == 5 == len({tuple(sorted(map(tuple, blocks(range(3), g.get)))) for g in sortings})
    for i, g in enumerate(sortings):
        y = 38 + 66 * i
        at = [(18, y + 13), (40, y - 17), (62, y + 13)]
        for a in range(3):
            for b in range(a):
                if g[a] == g[b]:
                    f.line(*at[a], *at[b])
        for a in range(3):
            f.dot(*at[a], "a")
        for a in range(3):
            for b in range(3):
                f.dot(110 + 15 * b, y - 15 + 15 * a, "a" if g[a] == g[b] else "c", 3.4)
        n = len(set(g.values()))
        for a in range(3):
            f.arrow(188 + 22 * a, y - 17, 210 + 22 * (g[a] - (n - 1) / 2), y + 15, cut=(6, 6), head=3.4)
        for a in range(3):
            f.dot(188 + 22 * a, y - 17, "a", 4)
        for b in range(n):
            f.dot(210 + 22 * (b - (n - 1) / 2), y + 15, "b", 4)

with Fig("triangle", 122) as f:
    f.text(44, 28, "_X_"); f.text(44, 108, "_X_/~"); f.text(206, 28, "_Y_")
    f.arrow(44, 22, 206, 22, cut=(16, 14)); f.arrow(44, 28, 44, 98, cut=(8, 8)); f.arrow(44, 104, 206, 28, cut=(30, 14))
    f.text(122, 15, "_f_"); f.text(32, 68, "_π_"); f.text(142, 84, "_f_"); f.line(138, 71, 147, 71)

with Fig("stages", 236) as f:
    g = lambda x: x * x % 10
    X = lambda n: 20 + 24 * n
    cl = blocks(range(10), g); assert len(cl) == 6 and sum(map(len, cl)) == 10
    C = {g(c[0]): 20 + 43.2 * i for i, c in enumerate(cl)}
    for x in range(10):
        f.line(X(x), 32, C[g(x)], 86, "l"); f.text(X(x), 14, str(x), size=13)
    for v, x in C.items():
        f.arrow(x, 90, x, 152)
        f.line(x, 158, X(v), 206, "h"); f.text(x + 9, 164, str(v), at="start", size=12)
    for x in range(10):
        f.dot(X(x), 28, "a"); f.dot(X(x), 210, "b" if x in C else "c"); f.text(X(x), 232, str(x), size=13)
    for x in C.values():
        f.dot(x, 90, "a"); f.dot(x, 158, "b")

with Fig("lamp", 124) as f:
    X = lambda n: 32 + 32 * n
    assert 6 - 4 == 2
    f.arrow(X(0), 62, X(6), 62, -76); f.arrow(X(6), 62, X(2), 62, -52)
    for n in range(7):
        f.dot(X(n), 62, "a" if n in (0, 2, 6) else "c")
    f.text(X(3), 14, "+6", size=13); f.text(X(4), 106, "−4", size=13)
    f.text(X(0), 84, "0", size=13); f.text(X(2) - 4, 84, "2", size=13); f.text(X(6), 84, "6", size=13)


# ------------------------------------------------- how is a map known by its parts?
into("dev.set.maps.by-parts.known-in-pieces")

with Fig("papers", 196) as f:
    f.box(62, 6, 66, 122, r=14); f.box(96, 68, 66, 122, r=14)
    f.box(62, 6, 66, 122, "h", 14); f.box(96, 68, 66, 122, "h", 14)
    north, south = {0, 1, 2, 3}, {2, 3, 4, 5}
    X, Y = {0: 84, 1: 84, 2: 112, 3: 112, 4: 140, 5: 140}, lambda t: 22 + 30.5 * t
    for t in range(6):
        both = t in north & south
        assert (62 < X[t] < 128 and 6 < Y(t) < 128) == (t in north) and (96 < X[t] < 162 and 68 < Y(t) < 190) == (t in south)
        f.dot(X[t], Y(t), "a" if both else "b")
    f.text(44, 40, "_N_"); f.text(180, 168, "_S_")

with Fig("side", 176) as f:
    f.box(40, 14, 112, 34, r=17); f.box(104, 14, 112, 34, r=17)
    f.box(40, 14, 112, 34, "h", 17); f.box(104, 14, 112, 34, "h", 17)
    A, B = [60, 92 + 24, 92 + 48], [116, 140, 196]
    assert set(A) & set(B) == {116, 140}
    for x in sorted(set(A) | set(B)):
        f.dot(x, 31, "a" if x in A and x in B else "b")
    f.box(4, 108, 116, 34, r=17); f.box(136, 108, 116, 34, r=17)
    for i, S in enumerate((A, B)):
        for x in S:
            u = x - (38 if i == 0 else -34)
            f.line(u, 119, x, 37, "h"); f.dot(u, 125, "a" if x in A and x in B else "b")
    f.text(62, 164, "1", size=13); f.text(194, 164, "2", size=13)

with Fig("dual", 132) as f:
    for s, (top, mid) in enumerate((("_S_", "_X_₁×_X_₂"), ("_S_", "_X_₁⊔_X_₂"))):
        cx = 62 + 132 * s
        f.text(cx, 18, top); f.text(cx, 72, mid); f.text(cx - 36, 126, "_X_₁"); f.text(cx + 36, 126, "_X_₂")
        go = (lambda x, y, u, v, b=0: f.arrow(x, y, u, v, b, cut=(3, 3))) if s == 0 else (lambda x, y, u, v, b=0: f.arrow(u, v, x, y, -b, cut=(3, 3)))
        go(cx, 24, cx, 56); go(cx - 8, 78, cx - 30, 110); go(cx + 8, 78, cx + 30, 110)
        f.text(cx + 10, 45, "_a_" if s == 0 else "_b_", size=13)
        go(cx - 10, 20, cx - 44, 110, 34); go(cx + 10, 20, cx + 44, 110, -34)

with Fig("columns", 176) as f:
    size, pick = [3, 1, 4, 2, 3], [1, 0, 2, 0, 1]
    X, Y = lambda i: 36 + 42 * i, lambda k: 108 - 26 * k
    assert all(0 <= p < s for p, s in zip(pick, size))
    for i in range(4):
        f.line(X(i), Y(pick[i]), X(i + 1), Y(pick[i + 1]))
    for i, n in enumerate(size):
        for k in range(n):
            f.dot(X(i), Y(k), "a" if k == pick[i] else "c")
        f.dot(X(i), 162, "b")
    f.line(20, 162, 220, 162, "h")
    f.arrow(236, 100, 236, 154); f.text(236, 78, "_E_"); f.text(236, 172, "_I_"); f.text(248, 130, "_p_")

with Fig("table", 164) as f:
    X, Y = lambda b: 78 + 40 * b, lambda a: 52 + 30 * a
    f.box(X(0) - 18, Y(2) - 19, 156, 27, r=13)
    for b in range(4):
        f.text(X(b), 22, str(b), size=13)
    for a in range(4):
        f.text(38, Y(a), str(a), size=13)
        for b in range(4):
            f.text(X(b), Y(a), str(a * b))
    f.line(54, 10, 54, 156, "h"); f.line(24, 31, 222, 31, "h")
    f.text(30, 24, "_a_", size=13); f.text(46, 14, "_b_", size=13)


# ------------------------------------------------- what does a choice function give?
into("dev.set.maps.choice.hats-in-a-line")


def hat(f, x, y, black):
    f.path(f"M{n1(x - 8)} {n1(y)}H{n1(x + 8)}M{n1(x - 5)} {n1(y)}V{n1(y - 9)}H{n1(x + 5)}V{n1(y)}")
    if black:
        f.out.append(f'<rect class="a" x="{n1(x - 5)}" y="{n1(y - 9)}" width="10" height="9"/>')


with Fig("line", 118) as f:
    X = lambda n: 24 + 34 * n
    hats = [1, 0, 0, 1, 1, 0]
    for n, h in enumerate(hats):
        hat(f, X(n), 52, h); f.dot(X(n), 64, "b", 7); f.text(X(n), 94, str(n), size=13)
    f.text(X(6) + 4, 68, "…")
    f.arrow(X(2), 32, X(6) + 8, 32, -22, cut=(0, 0))
    f.text(X(4) + 4, 12, "sees", size=13)

with Fig("one", 164) as f:
    size, pick = [2, 4, 1, 3, 3], [1, 2, 0, 0, 1]
    X, Y = lambda i: 44 + 42 * i, lambda k: 104 - 25 * k
    assert all(0 <= p < s for p, s in zip(pick, size))
    for i, n in enumerate(size):
        f.box(X(i) - 12, Y(n - 1) - 12, 24, 25 * (n - 1) + 24, r=12)
    for i, n in enumerate(size):
        for k in range(n):
            f.dot(X(i), Y(k), "a" if k == pick[i] else "c")
        f.arrow(X(i), 118, X(i), 146, cut=(0, 5), head=3.6); f.dot(X(i), 150, "b")
    f.line(28, 150, 228, 150, "h")

with Fig("plan", 104) as f:
    u, t = [1, 0, 0, 1, 1, 0, 1, 0], [0, 0, 1, 1, 1, 0, 1, 0]
    X = lambda n: 36 + 26 * n
    differ = [n for n in range(8) if u[n] != t[n]]; assert differ == [0, 2]
    for n in differ:
        f.box(X(n) - 12, 10, 24, 84, r=12)
    for n in range(8):
        hat(f, X(n), 40, u[n]); f.text(X(n), 82, str(t[n]))
    f.text(8, 38, "_u_"); f.text(8, 82, "_t_"); f.text(248, 38, "…"); f.text(248, 82, "…")


# ------------------------------------------------- what do "and", "or", "if" and "not" mean?
into("dev.logic.sentences.values.four-cards")

with Fig("cards", 92) as f:
    for i, s in enumerate("EK47"):
        f.box(14 + 60 * i, 10, 46, 66, r=8); f.box(14 + 60 * i, 10, 46, 66, "l", 8)
        f.text(37 + 60 * i, 49, s, size=19)

with Fig("square", 186) as f:
    allowed = {(p, q): not p or bool(q) for p in (1, 0) for q in (1, 0)}
    assert [k for k, v in allowed.items() if not v] == [(1, 0)]
    X, Y = lambda q: 92 + 66 * (1 - q), lambda p: 40 + 66 * (1 - p)
    for (p, q), ok in allowed.items():
        if ok:
            f.box(X(q), Y(p), 60, 60, r=8)
        f.box(X(q), Y(p), 60, 60, "l", 8)
    f.text(X(1) + 30, 14, "even", size=13); f.text(X(0) + 30, 14, "odd", size=13)
    f.text(X(1) + 30, 32, "4"); f.text(X(0) + 30, 32, "7")
    f.text(40, Y(1) + 35, "vowel", size=13); f.text(40, Y(0) + 35, "no vowel", size=13)
    f.text(78, Y(1) + 35, "E"); f.text(78, Y(0) + 35, "K")
    f.text(X(0) + 30, Y(1) + 35, "no", size=13)

with Fig("inside", 170) as f:
    f.box(14, 10, 228, 104, "h", 40); f.box(26, 22, 128, 80, "wash", 34)
    f.text(38, 88, "_P_", size=13); f.text(226, 100, "_Q_", size=13)
    inner, middle = [4, 8, 12], [2, 6, 10]
    assert inner == [n for n in range(1, 13) if n % 4 == 0] and middle == [n for n in range(1, 13) if n % 2 == 0 and n % 4]
    for n, (x, y) in zip(inner, [(58, 58), (92, 82), (124, 54)]):
        f.text(x, y, str(n))
    for n, (x, y) in zip(middle, [(180, 44), (214, 66), (180, 92)]):
        f.text(x, y, str(n))
    for i, n in enumerate(n for n in range(1, 13) if n % 2):
        f.text(30 + 39 * i, 150, str(n))

with Fig("sixteen", 236) as f:
    tables = sorted(range(16), key=lambda t: (bin(t).count("1"), -t))
    assert len(tables) == 16
    rows = [[t for t in tables if bin(t).count("1") == k] for k in range(5)]
    assert [len(r) for r in rows] == [1, 4, 6, 4, 1]
    for k, row in enumerate(rows):
        for i, t in enumerate(row):
            x0, y0 = 128 + 40 * (i - (len(row) - 1) / 2) - 13, 8 + 46 * k
            for j, (p, q) in enumerate(((1, 1), (1, 0), (0, 1), (0, 0))):
                x, y = x0 + 13 * (1 - q), y0 + 13 * (1 - p)
                if t >> (3 - j) & 1:
                    f.raw(f'<rect class="a" x="{n1(x)}" y="{n1(y)}" width="13" height="13"/>')
                f.raw(f'<rect class="l" x="{n1(x)}" y="{n1(y)}" width="13" height="13"/>')


# ------------------------------------------------- what are the natural numbers, if all we know is what comes next?
into("dev.set.numbers.recursion.postman")


def closure(start, sign):
    seen = [start]
    while sign[seen[-1]] not in seen:
        seen.append(sign[seen[-1]])
    return seen


def house(f, x, y, k="b"):
    f.path(f"M{n1(x - 9)} {n1(y - 1)}L{n1(x)} {n1(y - 10)}L{n1(x + 9)} {n1(y - 1)}")
    f.raw(f'<rect class="{k}" x="{n1(x - 7)}" y="{n1(y - 1)}" width="14" height="12"/>')


with Fig("street", 84) as f:
    X = lambda n: 20 + 45 * n
    for n in range(5):
        house(f, X(n), 32, "a" if n == 0 else "b"); f.text(X(n), 70, str(2 ** n))
        f.arrow(X(n) + 4, 32, X(n + 1) - 4, 32)
    f.text(X(5) - 4, 38, "…")

with Fig("faults", 262) as f:
    ring = {0: 1, 1: 2, 2: 0}
    assert 0 in ring.values() and len(set(ring.values())) == 3 and len(closure(0, ring)) == 3
    P = [(60, 40), (128, 40), (196, 40)]
    for k, (x, y) in enumerate(P):
        house(f, x, y, "a" if k == 0 else "b"); f.text(x, y + 30, str(2 ** k), size=13)
    f.arrow(64, 40, 124, 40); f.arrow(132, 40, 192, 40); f.arrow(196, 28, 60, 28, 34, cut=(6, 6))
    rho = {0: 1, 1: 2, 2: 3, 3: 4, 4: 2}
    assert 0 not in rho.values() and len(set(rho.values())) < len(rho) and len(closure(0, rho)) == 5
    P = [(24, 130), (76, 130), (128, 130), (180, 130), (232, 130)]
    for k, (x, y) in enumerate(P):
        house(f, x, y, "a" if k == 0 else "b"); f.text(x, y + 30, str(2 ** k), size=13)
        if k < 4:
            f.arrow(x + 4, y, P[k + 1][0] - 4, y)
    f.arrow(232, 118, 128, 118, 26, cut=(6, 6))
    P = [(24, 226), (76, 226), (128, 226)]
    for k, (x, y) in enumerate(P):
        house(f, x, y, "a" if k == 0 else "b"); f.text(x, y + 30, str(2 ** k), size=13); f.arrow(x + 4, y, x + 48, y)
    f.text(178, 232, "…"); house(f, 226, 226, "c"); f.loop(226, 224)

with Fig("pairs", 208) as f:
    X, Y = lambda n: 62 + 50 * n, lambda y: 172 - 17.5 * y
    R = {(0, 1)}
    while max(n for n, _ in R) < 3:
        R |= {(n + 1, 2 * y) for n, y in R}
    assert R == {(0, 1), (1, 2), (2, 4), (3, 8)}
    for n in range(4):
        for y in range(9):
            f.dot(X(n), Y(y), "a" if (n, y) in R else "c", 4.6 if (n, y) in R else 2.2)
        f.text(X(n), 200, str(n), size=13)
    for n in range(3):
        f.arrow(X(n), Y(2 ** n), X(n + 1), Y(2 ** (n + 1)))
    for y in (1, 2, 4, 8):
        f.text(30, Y(y) + 5, str(y), size=13)

with Fig("follow", 170) as f:
    sign = {0: 1, 1: 2, 2: 3, 3: 4, 4: 2}
    X = lambda n: 14 + 30 * n
    spot = {0: (28, 134), 1: (84, 134), 2: (140, 134), 3: (208, 112), 4: (208, 156)}
    at = 0
    for n in range(8):
        f.line(X(n), 26, *spot[at], "h"); f.dot(X(n), 26, "a" if n == 0 else "b"); f.text(X(n), 12, str(n), size=13)
        if n < 7:
            f.arrow(X(n), 26, X(n + 1), 26, cut=(6, 6), head=3.4)
        at = sign[at]
    f.text(X(7) + 20, 30, "…")
    for a, b in sign.items():
        f.arrow(*spot[a], *spot[b], {3: 0, 4: 0}.get(a, 0))
    for k, p in spot.items():
        f.dot(*p, "a" if k == 0 else "b")


# ------------------------------------------------- why is m + n = n + m?
into("dev.set.numbers.laws.same-step")

with Fig("walk", 132) as f:
    X = lambda n: 16 + 28 * n
    for y, m, n in ((44, 3, 5), (106, 5, 3)):
        for k in range(m, m + n):
            f.arrow(X(k), y, X(k + 1), y, -16, cut=(6, 6), head=3.4)
        assert m + n == 8
        for k in range(9):
            f.dot(X(k), y, "a" if k == m else "b" if k == 8 else "c")
            f.text(X(k), y + 21, str(k), size=13)

with Fig("row", 92) as f:
    m, n = 3, 5
    X = lambda k: 30 + 28 * k
    for k in range(m + n):
        f.dot(X(k), 44, "a" if k < m else "b", 6)
        f.text(X(k), 20, str(k + 1), size=13); f.text(X(k), 78, str(m + n - k), size=13)

with Fig("rect", 118) as f:
    for x0, cut in ((22, None), (150, 2)):
        for i in range(5):
            for j in range(3):
                f.dot(x0 + 20 * i + (12 if cut and i >= cut else 0), 26 + 26 * j, "a" if cut and i < cut else "b", 5.4)
        if not cut:
            f.text(x0 + 40, 108, "3 · 5")
    f.text(160, 108, "3 · 2"); f.text(222, 108, "3 · 3")


# ------------------------------------------------- what can a proof by induction use?
into("dev.set.numbers.least.nobody-in-the-middle")

with Fig("payable", 74) as f:
    can = {3 * a + 5 * b for a in range(6) for b in range(4)}
    assert [n for n in range(15) if n not in can] == [1, 2, 4, 7]
    X = lambda n: 14 + 16.3 * n
    for n in range(15):
        f.dot(X(n), 26, "a" if n in can else "c")
        if n < 9 or n == 14:
            f.text(X(n), 54, str(n), size=13)

with Fig("links", 70) as f:
    X = lambda n: 24 + 38 * (n - 1)
    for n in range(1, 7):
        middle = set(range(1, n + 1)) & set(range(2, n + 2))
        assert bool(middle) == (n >= 2)
        if middle:
            f.arrow(X(n), 28, X(n + 1) if n < 6 else X(6) + 26, 28)
        f.dot(X(n), 28, "a" if n == 1 else "b"); f.text(X(n), 56, str(n), size=13)

with Fig("sweets", 170) as f:
    X, Y = lambda b: 40 + 27 * b, lambda r: 128 - 36 * r
    path = [(3, 1), (2, 5), (2, 4), (1, 6), (1, 5), (0, 7), (0, 6), (0, 5)]
    assert all(v[0] < u[0] or (v[0] == u[0] and v[1] < u[1]) for u, v in zip(path, path[1:]))
    for r in range(4):
        for b in range(8):
            f.dot(X(b), Y(r), "a" if (r, b) == path[0] else "b" if (r, b) in path else "c", 4.6 if (r, b) in path else 2.4)
        f.text(16, Y(r) + 5, str(r), size=13)
    for b in range(8):
        f.text(X(b), 158, str(b), size=13)
    for (r, b), (q, c) in zip(path, path[1:]):
        f.arrow(X(b), Y(r), X(c), Y(q), 0, cut=(6, 6), head=3.6)


# ------------------------------------------------- when is a sentence true?
into("dev.logic.sentences.truth.square-is-two")

with Fig("clock", 196) as f:
    from math import cos, sin, pi
    P = {n: (128 + 74 * sin(2 * pi * n / 7), 100 - 74 * cos(2 * pi * n / 7)) for n in range(7)}
    f.raw('<circle class="h" cx="128" cy="100" r="74"/>')
    square = {n: n * n % 7 for n in range(7)}
    assert [n for n in range(7) if square[n] == 2] == [3, 4]
    for n, m in square.items():
        if n != m:
            bend = 14 if (n, m) in ((2, 4), (4, 2)) else 0
            f.arrow(*P[n], *P[m], bend, cut=(11, 13))
    for n, (x, y) in P.items():
        f.raw(f'<circle class="{"b" if n == 2 else "c"}" cx="{n1(x)}" cy="{n1(y)}" r="10.5"/>')
        f.text(x, y + 4.5, str(n), size=13)

with Fig("tree", 208) as f:
    spots = {"root": (128, 20), "eq": (128, 68), "dot": (72, 118), "plus": (184, 118), "y1": (44, 172), "y2": (100, 172), "o1": (156, 172), "o2": (212, 172)}
    label = {"root": "∃ _y_", "eq": "=", "dot": "·", "plus": "+", "y1": "_y_", "y2": "_y_", "o1": "1", "o2": "1"}
    for u, v in (("root", "eq"), ("eq", "dot"), ("eq", "plus"), ("dot", "y1"), ("dot", "y2"), ("plus", "o1"), ("plus", "o2")):
        (a, b), (c, d) = spots[u], spots[v]
        t = 15 / ((c - a) ** 2 + (d - b) ** 2) ** .5
        f.line(a + (c - a) * t, b + (d - b) * t, c - (c - a) * t, d - (d - b) * t, "h")
    for k, (x, y) in spots.items():
        f.text(x, y + 6, label[k], size=17)


# ------------------------------------------------- every and some
into("dev.logic.sentences.quantifiers.always-awake")
WATCH = {"Ada": "110010", "Ben": "011001", "Cleo": "001100", "Dan": "100011"}
ROTA = ["Ada", "Ben", "Cleo", "Cleo", "Dan", "Ben"]
_rows = list(WATCH.values())
assert all(any(r[h] == "1" for r in _rows) for h in range(6)) and not any("0" not in r for r in _rows)
assert all("1" in r for r in _rows) and not any(all(r[h] == "1" for r in _rows) for h in range(6))
assert all(WATCH[p][h] == "1" for h, p in enumerate(ROTA)) and len(set(ROTA)) > 1
# nobody is awake whenever Ada or Ben is
assert not any(all(r[h] == "1" for h in range(6) if "1" in (WATCH["Ada"][h], WATCH["Ben"][h])) for r in _rows)


def watch(f, chosen=None):
    X, Y = lambda h: 74 + 31 * h, lambda i: 24 + 34 * i
    for i, (p, r) in enumerate(WATCH.items()):
        f.text(28, Y(i) + 5, p, size=14)
        for h in range(6):
            on = r[h] == "1"
            f.dot(X(h), Y(i), "b" if chosen and chosen[h] == p else "a" if on else "c", 6 if on else 5)
    for h in range(6):
        f.text(X(h), 156, str(h + 1), size=13)
    if chosen:
        names = list(WATCH)
        for h in range(5):
            f.line(X(h), Y(names.index(chosen[h])), X(h + 1), Y(names.index(chosen[h + 1])), "h")


with Fig("table", 168) as f:
    watch(f)

with Fig("rota", 168) as f:
    watch(f, ROTA)


# ------------------------------------------------- what can be said
into("dev.logic.sentences.symmetry.which-hand")

with Fig("mirror", 200) as f:
    O, S = (128, 98), 38
    P = lambda a, b: (O[0] + S * a, O[1] - S * b)
    f.line(14, O[1], 242, O[1])
    pairs = [((0, 1), "_i_", "−_i_"), ((2, 1.6), "", ""), ((-2, .7), "", "")]
    for (a, b), up, down in pairs:
        (x, y), (u, v) = P(a, b), P(a, -b)
        f.line(x, y + 7, u, v - 7, "h")
        f.dot(x, y, "b" if up else "a"); f.dot(u, v, "b" if down else "c")
        if up:
            f.text(x + 16, y + 3, up, size=16); f.text(u + 20, v + 8, down, size=16)
    for a, name in ((0, "0"), (1, "1")):
        x, y = P(a, 0); f.dot(x, y, "a", 3); f.text(x + 10, y + 17, name, size=14)

with Fig("street", 150) as f:
    X = lambda k: 32 + 32 * k
    for k in range(7):
        house(f, X(k), 48, "c")
    for k in range(6):
        f.arrow(X(k), 30, X(k + 1), 30, 14, cut=(5, 5))
    f.text(8, 50, "…", size=16); f.text(250, 50, "…", size=16)
    for k in range(7):
        house(f, X(k), 112, "b" if k == 4 else "c"); f.text(X(k), 142, str(k), size=13)
    f.text(250, 114, "…", size=16)


# ------------------------------------------------- pairs as numbers
into("dev.set.numbers.pairs.minus-times-minus")

with Fig("diagonals", 206) as f:
    X, Y = lambda m: 44 + 33 * m, lambda n: 166 - 30 * n
    for d in range(-4, 6):
        on = [(m, m + d) for m in range(6) if 0 <= m + d <= 5]
        if len(on) > 1:
            (a, b), (c, e) = on[0], on[-1]
            f.line(X(a), Y(b), X(c), Y(e), "h")
    for m in range(6):
        for n in range(6):
            assert (m + 1 == n) == (m + 1 == 0 + n)
            f.dot(X(m), Y(n), "b" if m + 1 == n else "a", 5 if m + 1 == n else 3)
        f.text(X(m), 192, str(m), size=13); f.text(18, Y(m) + 5, str(m), size=13)

with Fig("lines", 210) as f:
    X, Y = lambda b: 128 + 28 * b, lambda a: 104 - 28 * a
    for a, b in ((1, 2), (0, 1), (1, 1), (-1, 1), (2, 1), (-1, 2), (-2, 1), (1, 4), (3, 4)):
        t = min(4 / abs(b), 3 / abs(a) if a else 9)
        f.line(X(-b * t), Y(-a * t), X(b * t), Y(a * t), "h")
    for b in range(-4, 5):
        for a in range(-3, 4):
            if b == 0:
                f.dot(X(b), Y(a), "c", 3)
            else:
                f.dot(X(b), Y(a), "b" if 2 * a == b else "a", 5 if 2 * a == b else 2.4)


# ------------------------------------------------- filling the gaps
into("dev.set.numbers.reals.three-dots")

with Fig("zoom", 232) as f:
    X = lambda t: 20 + 21.6 * t
    digits = [4, 1, 4]
    left = "1"
    for row, d in enumerate(digits):
        y = 40 + 74 * row
        f.line(X(0), y, X(10), y)
        for t in range(11):
            f.line(X(t), y - 5, X(t), y + 5)
        for k in range(-2, 3):
            f.line(X(d), y + k, X(d + 1), y + k)
        nxt = left + ("." if row == 0 else "") + str(d)
        f.text(X(d + .5), y - 11, nxt, size=13)
        if row < 2:
            f.line(X(d), y + 8, X(0), y + 66, "h"); f.line(X(d + 1), y + 8, X(10), y + 66, "h")
        left = nxt
    assert 1.414 ** 2 < 2 < 1.415 ** 2

with Fig("band", 190) as f:
    xs = [.1, 1.5, -.35, .75, 1.35, .82, 1.12, .9, 1.06, .95, 1.03, .98]
    N, k, eps = 5, 6, 1.0
    X, Y = lambda n: 24 + 19 * n, lambda v: 140 - 62 * v
    assert all(abs(xs[i] - xs[j]) < eps / 2 for i in range(N, 12) for j in range(N, 12)) and xs[k] >= eps
    f.line(10, Y(0), 246, Y(0)); f.text(4, Y(0) - 6, "0", size=14)
    for v in (xs[k] - eps / 2, xs[k] + eps / 2):
        f.line(X(N) - 8, Y(v), 246, Y(v), "h")
    f.line(X(N) - 8, Y(xs[k] - eps / 2), X(N) - 8, Y(xs[k] + eps / 2), "h")
    for n, v in enumerate(xs):
        f.dot(X(n), Y(v), "b" if n == k else "a", 5 if n == k else 3)
    f.text(X(N), Y(0) + 18, "_N_", size=14)

with Fig("halving", 176) as f:
    X = lambda t: 18 + 220 * t
    s = .64
    for y in range(-3, 4):
        f.line(X(.12), 24 + y, X(s), 24 + y, "h")
    f.text(X(.36), 14, "_S_", size=14)
    a, b = 0.0, 1.0
    for row in range(6):
        y = 52 + 22 * row
        assert a < s <= b
        f.line(X(a), y, X(b), y); f.dot(X(a), y, "a", 3); f.dot(X(b), y, "b", 4)
        m = (a + b) / 2
        a, b = (a, m) if m >= s else (m, b)


# ------------------------------------------------- three books
into("dev.set.numbers.unique.three-books")

with Fig("square", 190) as f:
    s, h, x, y = 122, 26, 40, 172
    f.line(x, y, x + s, y); f.line(x, y, x, y - s); f.line(x, y - s, x + s, y - s); f.line(x + s, y, x + s, y - s)
    f.line(x + s, y, x + s + h, y, "h"); f.line(x + s + h, y, x + s + h, y - s - h, "h")
    f.line(x, y - s, x, y - s - h, "h"); f.line(x, y - s - h, x + s + h, y - s - h, "h")
    f.line(x + s, y - s, x + s + h, y - s, "h"); f.line(x + s, y - s, x + s, y - s - h, "h")
    f.text(x + s / 2, y - s / 2 + 5, "_s_²", size=16)
    f.text(x + s / 2, y - s - 8, "_s_ _h_", size=14); f.text(x + s + h / 2, y - s / 2 + 5, "_s_ _h_", size=12)
    f.text(x + s + h / 2, y - s - 8, "_h_²", size=12)

with Fig("dictionary", 130) as f:
    X = lambda t: 20 + 170 * t
    x = 2 ** .5 / 2
    qs = sorted({a / b for b in range(1, 9) for a in range(0, int(1.25 * b) + 1) if a / b < 1.24})
    qs = [q for i, q in enumerate(qs) if i == 0 or X(q) - X(qs[i - 1]) > 4.5]
    for y, name in ((30, "_K_"), (98, "_L_")):
        f.line(8, y, 236, y); f.text(248, y + 5, name, size=15)
        for q in qs:
            assert q != x
            f.dot(X(q), y, "a" if q < x else "c", 2.4)
        f.dot(X(x), y, "b", 5)
    f.arrow(X(x), 30, X(x), 98, 0, cut=(9, 9))
    f.text(X(x), 17, "_x_", size=15); f.text(X(x), 121, "_φ_(_x_)", size=15)

with Fig("orders", 262) as f:
    r = 2 ** .5
    for cy, sg in ((62, 1), (198, -1)):
        X, Y = lambda a: 128 + 24 * a, lambda b: cy - 16 * b
        # border: a + sg b sqrt 2 = 0
        b = 3.1
        f.line(X(-sg * b * r), Y(b), X(sg * b * r), Y(-b), "h")
        for a in range(-4, 5):
            for c in range(-3, 4):
                v = a + sg * c * r
                if (a, c) == (0, 0):
                    f.text(X(0) - 9, Y(0) + 4, "0", size=11)
                f.dot(X(a), Y(c), "a" if v > 0 else "c", 3)
        f.text(X(0) + 10, Y(1) - 5, "√2", size=13)
    f.line(10, 130, 246, 130, "h")


# ------------------------------------------------- proofs as objects
into("dev.logic.objects.evidence.name-the-numbers")

with Fig("open", 110) as f:
    for y, name, a, b in ((34, "_U_", 128, 236), (82, "¬_U_", 20, 128)):
        f.line(12, y, 244, y, "h")
        for k in (-1, 0, 1):
            f.line(a, y + k, b, y + k)
        e, d = (236, 1) if a == 128 else (20, -1)
        f.line(e + 7 * d, y, e, y - 5); f.line(e + 7 * d, y, e, y + 5)
        f.dot(128, y, "c", 5); f.text(128, y + 21, "0", size=13)
        f.text((a + b) / 2, y - 10, name, size=15)


# ------------------------------------------------- each its own
into("dev.logic.objects.dependent.each-its-own")

with Fig("tape", 104) as f:
    n, w = 11, 22
    X = lambda k: 8 + w * k
    y0, y1 = 18, 42
    f.line(X(0), y0, 252, y0); f.line(X(0), y1, 252, y1)
    for k in range(n + 1):
        f.line(X(k), y0, X(k), y1)
    for k in range(6):
        for d in range(1, 4):
            f.line(X(k) + 2, y1 + 1 + d, X(k + 1) - 2, y1 + 1 + d)
    for k in range(n):
        f.text(X(k) + w / 2, y0 + 17, "0" if k < 6 else "?", size=14)
    f.arrow(X(5) + w / 2, y1 + 6, X(5) + w / 2, y1 + 30, 0, cut=(2, 2))
    f.text(X(5) + w / 2, y1 + 48, "“noughts only”", size=14)


# ------------------------------------------------- the finger on the corner
into("dev.logic.objects.identity.finger-on-the-corner")

with Fig("path", 196) as f:
    a, b, c = (34, 64), (128, 34), (226, 66)
    f.arrow(*a, *b, 16, cut=(6, 6)); f.arrow(*b, *c, 16, cut=(6, 6))
    for (x, y), n, dy in ((a, "_a_", 20), (b, "_b_", 20), (c, "_c_", 20)):
        f.dot(x, y, "a", 4); f.text(x, y + dy, n, size=15)
    f.text(74, 28, "_p_", size=15); f.text(186, 28, "_q_", size=15)
    for (x, y), n in ((a, "_B_(_a_)"), (b, "_B_(_b_)")):
        f.line(x, 106, x, 160)
        for k in range(3):
            f.dot(x, 112 + 21 * k, "b" if (x == a[0]) == (k == 0) and k < 2 and (x == a[0] or k == 1) else "c", 4)
        f.text(x, 184, n, size=14)
    f.arrow(a[0], 112, b[0], 133, 8, cut=(7, 7))
    f.text(84, 104, "_p_", size=14); f.text(92, 110, "∗", size=10)

with Fig("string", 128) as f:
    import math
    n1, n2 = (22, 74), (150, 84)
    pts = [(n1[0] + 9 * t, n1[1] + 12 * math.sin(t * .9) * (1 - t / 14)) for t in [i / 4 for i in range(0, 41)]]
    for (x, y), (u, v) in zip(pts, pts[1:]):
        f.line(x, y, u, v)
    f.arrow(100, 104, 50, 104, 0, cut=(0, 0))
    f.dot(*n1, "a", 5)
    loop = []
    for i in range(61):
        s = i / 60 * 2 * math.pi
        r = 38 * (1 - math.cos(s))
        loop.append((n2[0] + 1.12 * r * abs(math.sin(s / 2)), n2[1] - 14 * math.sin(s) * 2.4 * abs(math.sin(s / 2)) - 14 * (1 - math.cos(s)) / 2))
    for (x, y), (u, v) in zip(loop, loop[1:]):
        f.line(x, y, u, v)
    f.dot(200, 72, "b", 8); f.dot(*n2, "a", 5)

with Fig("square", 150) as f:
    x, y, x2, y2 = (52, 34), (52, 116), (204, 34), (204, 116)
    for p, q in ((x, y), (x2, y2), (x, x2), (y, y2)):
        f.arrow(*p, *q, 0, cut=(14, 14))
    for (u, v), n in ((x, "_x_"), (y, "_y_"), (x2, "_x_′"), (y2, "_y_′")):
        f.text(u, v + 5, n, size=16)
    f.text(38, 80, "_q_", size=15); f.text(222, 80, "_q_′", size=15)
    f.text(128, 24, "_u_", size=15); f.text(128, 134, "_v_", size=15)

with Fig("corners", 130) as f:
    s = 60
    for x0, hot in ((30, 2), (166, 3)):
        y0 = 34
        P = [(x0, y0), (x0 + s, y0), (x0 + s, y0 + s), (x0, y0 + s)]
        for i in range(4):
            f.line(*P[i], *P[(i + 1) % 4])
        for i in range(4):
            f.dot(*P[(i + 1) % 4], "b" if (i + 1) % 4 == hot % 4 else "c", 6 if (i + 1) % 4 == hot % 4 else 4)
    f.arrow(104, 64, 152, 64, 0, cut=(0, 0)); f.text(128, 54, "¼", size=15)


# ------------------------------------------------- a world of points
into("dev.logic.objects.constructors.a-world-of-points")

with Fig("carry", 168) as f:
    for x, n in ((62, "0"), (194, "1")):
        f.line(x - 30, 24, x + 30, 24); f.line(x - 30, 92, x + 30, 92)
        f.line(x - 30, 24, x - 30, 92); f.line(x + 30, 24, x + 30, 92)
        f.dot(x, 134, "a", 4); f.text(x, 158, n, size=16); f.text(x, 16, f"_F_({n})", size=14)
    f.dot(62, 58, "b", 6); f.arrow(62, 58, 194, 58, 0, cut=(10, 8)); f.text(128, 48, "_p_", size=15); f.text(136, 53, "∗", size=10)
    f.arrow(62, 134, 194, 134, 0, cut=(8, 8)); f.text(128, 126, "_p_", size=15)

with Fig("tree", 158) as f:
    P = {"r": (128, 130), "l": (78, 82), "m": (178, 82), "a": (48, 34), "b": (108, 34)}
    for u, v in (("r", "l"), ("r", "m"), ("l", "a"), ("l", "b")):
        f.line(*P[u], *P[v])
    for k, (x, y) in P.items():
        f.dot(x, y, "b" if k in "mab" else "a", 6)
    f.text(152, 140, "fork", size=14); f.text(52, 90, "fork", size=14); f.text(202, 87, "leaf", size=14); f.text(48, 20, "leaf", size=14); f.text(108, 20, "leaf", size=14)


# ------------------------------------------------- bound into itself
into("dev.logic.objects.universes.bound-into-itself")

with Fig("book", 150) as f:
    P = {"r": (128, 130), "a": (52, 84), "b": (128, 84), "c": (204, 84), "d": (128, 38), "e": (180, 38), "g": (228, 38)}
    for u, v in (("r", "a"), ("r", "b"), ("r", "c"), ("b", "d"), ("c", "e"), ("c", "g")):
        f.line(*P[u], *P[v])
    for k, (x, y) in P.items():
        f.dot(x, y, "a" if k == "r" else "b" if k in "abc" else "c", 6)


# ------------------------------------------------- and becomes or
into("dev.logic.objects.univalence.strokes-and-digits")

with Fig("swap", 140) as f:
    for x0, green in ((40, {(0, 0)}), (170, {(0, 0), (0, 1), (1, 0)})):
        for i in range(3):
            f.line(x0 + 34 * i, 40, x0 + 34 * i, 108); f.line(x0, 40 + 34 * i, x0 + 68, 40 + 34 * i)
        for i, n in enumerate(("tt", "ff")):
            f.text(x0 + 17 + 34 * i, 32, n, size=14); f.text(x0 - 14, 62 + 34 * i, n, size=14)
        for i in range(2):
            for j in range(2):
                f.dot(x0 + 17 + 34 * i, 57 + 34 * j, "b" if (i, j) in green else "c", 6)
    f.text(74, 130, "and", size=15); f.text(204, 130, "or", size=15)
