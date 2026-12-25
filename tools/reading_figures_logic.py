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
