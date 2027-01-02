"""Draw the figures of the readings that the lane "sets" raised. What a figure asserts is computed from the maps themselves.

    python3 tools/reading_figures_raise_sets.py
"""
import math

import drill_figures as df

READINGS = df.HERE.parents[2] / "library/developments"
Fig, n1 = df.Fig, df.n1


def into(reading):
    df.HERE = READINGS / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


def reached(first, sign, steps):
    """The first places of a walk, each once."""
    way = [first]
    while len(way) <= steps and sign(way[-1]) not in way:
        way.append(sign(way[-1]))
    return way


def house(f, x, y, k="b"):
    f.path(f"M{n1(x - 9)} {n1(y - 1)}L{n1(x)} {n1(y - 10)}L{n1(x + 9)} {n1(y - 1)}")
    f.raw(f'<rect class="{k}" x="{n1(x - 7)}" y="{n1(y - 1)}" width="14" height="12"/>')


def cross(f, x, y, r=4):
    f.path(f"M{n1(x - r)} {n1(y - r)}L{n1(x + r)} {n1(y + r)}M{n1(x - r)} {n1(y + r)}L{n1(x + r)} {n1(y - r)}", "x")


# ------------------------------------------------- what are the natural numbers, if all we know is what comes next?
into("dev.set.numbers.recursion.postman")

with Fig("digits", 262) as f:
    at = lambda n, r: (128 + r * math.sin(math.tau * n / 10), 138 - r * math.cos(math.tau * n / 10))
    value = [1]
    while len(value) < 11:
        value.append(2 * value[-1] % 10)
    assert value[10] != value[0]
    for n in range(10):
        x, y = at(n, 64)
        f.text(x, y + 5, str(n), size=15)
        f.arrow(*at(n, 64), *at(n + 1, 64), -4, cut=(11, 11))
        x, y = at(n, 100)
        f.raw(f'<circle class="c" cx="{n1(x)}" cy="{n1(y)}" r="13"/>')
        f.text(x, y + 5, str(value[n]), size=14)
    x, y = at(0, 100)
    f.text(x - 42, y - 8, f"{value[10]}?", size=14)
    f.arrow(x - 36, y - 8, x, y, -6, "x", (6, 14))

with Fig("misfits", 282) as f:
    def row(y, sign, xs, bend):
        """Each house with its origins below. A second origin is marked."""
        origins = {n: (["–"] if n == 0 else []) + [str(m) for m in sign if sign[m] == n] for n in sign}
        for n, x in enumerate(xs):
            house(f, x, y, "a" if n == 0 else "b")
            f.text(x, y + 29, " | ".join(origins[n]), size=13)
            if sign[n] == n + 1:
                f.arrow(x + 4, y, xs[n + 1] - 4, y)
            else:
                f.arrow(x, y - 12, xs[sign[n]], y - 12, bend, "x", cut=(6, 6))
        return sorted(len(o) for o in origins.values())
    assert row(44, {0: 1, 1: 2, 2: 0}, [60, 128, 196], 34) == [1, 1, 2]
    assert row(146, {0: 1, 1: 2, 2: 3, 3: 4, 4: 2}, [24, 76, 128, 180, 232], 30) == [1, 1, 1, 1, 2]
    for n, x in enumerate((24, 76, 128)):
        house(f, x, 242, "a" if n == 0 else "b"); f.arrow(x + 4, 242, x + 48, 242)
        f.text(x, 271, "–" if n == 0 else str(n - 1), size=13)
    f.text(180, 247, "…"); house(f, 226, 242, "c"); f.loop(226, 240); f.text(226, 271, "itself", size=13)

with Fig("columns", 300, 440) as f:
    Y = lambda y: 250 - 40 * math.log2(y)
    for left, width, sign, count in ((54, 3, lambda n: (n + 1) % 3, 6), (252, 5, lambda n: n + 1, 5)):
        X = lambda n: left + (48 if width == 3 else 36) * n
        way = reached((0, 1), lambda p: (sign(p[0]), 2 * p[1]), count - 1)[:count]
        per = [sum(n == m for m, _ in way) for n in range(width)]
        assert per == ([2, 2, 2] if width == 3 else [1] * 5)
        for n in range(width):
            f.line(X(n), 262, X(n), 30, "h")
            f.text(X(n), 284, str(n), size=15)
            for k in range(6):
                if (n, 2 ** k) not in way:
                    f.dot(X(n), Y(2 ** k), "c", 3)
        for p, q in zip(way, way[1:]):
            f.arrow(X(p[0]), Y(p[1]), X(q[0]), Y(q[1]), cut=(9, 9), head=5)
        x, y = way[-1]
        u, v = sign(x), 2 * y
        p, q, a, b = X(x), Y(y), X(u) - X(x), Y(v) - Y(y)
        one = math.hypot(a, b)
        f.path(f"M{n1(p + 8 * a / one)} {n1(q + 8 * b / one)}L{n1(p + 34 * a / one)} {n1(q + 34 * b / one)}", more=' stroke-dasharray="3 4"')
        for n, y in way:
            f.dot(X(n), Y(y), "a", 6.5)
        for k in range(6):
            f.text(left - 20, Y(2 ** k) + 5, str(2 ** k), "end", size=15)
        if width == 5:
            f.text(X(5) - 6, 284, "…", size=15)

with Fig("both", 200) as f:
    X, Y = lambda n: 76 + 46 * n, lambda k: 156 - 40 * k
    way = reached((0, 1), lambda p: (p[0] + 1, 2 * p[1]), 3)[:4]
    assert len({n for n, _ in way}) == len({m for _, m in way}) == 4
    for k in range(4):
        f.line(X(k), 170, X(k), 22, "h"); f.line(56, Y(k), 228, Y(k), "h")
        f.text(X(k), 192, str(k), size=14); f.text(40, Y(k) + 5, str(2 ** k), size=14)
    for k, (n, m) in enumerate(way):
        assert (n, m) == (k, 2 ** k)
        if k < 3:
            f.arrow(X(k), Y(k), X(k + 1), Y(k + 1))
        f.dot(X(k), Y(k), "a", 5.6)

with Fig("many", 232) as f:
    first, sign = "c", {"c": "c"}
    for k in range(4):
        way = reached(first, lambda x: sign[x], 9)
        assert len(way) == k + 1 and sign[way[-1]] == way[-1]
        y = 40 + 56 * k
        for i, _ in enumerate(way):
            x = 40 + 52 * i
            house(f, x, y, "a" if i == 0 else "b")
            if i < k:
                f.arrow(x + 4, y, x + 48, y)
            else:
                f.loop(x, y - 2)
        # each house with the one from which one comes
        new = {(first, None): (sign[first], first)}
        new |= {(sign[x], x): (sign[sign[x]], sign[x]) for x in sign}
        first, sign = (first, None), new
