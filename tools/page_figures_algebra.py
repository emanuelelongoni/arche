"""Draw the figures of the pages on rings, fields, categories and logic. Positions are computed.

    python3 tools/page_figures_algebra.py
"""
from drill_figures import Fig, KIND

# A square whose side grows from 1 to 1 + e: two strips of area e and a corner of area e * e.
with Fig("corner", 176) as f:
    one, eps, x, y = 104, 26, 62, 26
    assert (one + eps) ** 2 == one ** 2 + 2 * one * eps + eps ** 2
    f.box(x, y + eps, one, one, "wash", 3)
    f.box(x, y, one, eps, "l", 2)
    f.box(x + one, y + eps, eps, one, "l", 2)
    f.box(x + one, y, eps, eps, "h", 2)
    f.text(x + one / 2, y + eps + one / 2 + 5, "1")
    f.text(x + one / 2, y + eps / 2 + 5, "_ε_")
    f.text(x + one + eps / 2, y + eps + one / 2 + 5, "_ε_")
    f.text(x + one + eps / 2, y + eps / 2 + 4, "_ε_²", size=11)
    f.text(x - 9, y + eps + one / 2 + 5, "1", "end"); f.text(x - 9, y + eps / 2 + 5, "_ε_", "end")
    f.text(x + one / 2, y + one + eps + 17, "1"); f.text(x + one + eps / 2, y + one + eps + 17, "_ε_")

# x -> x^3 in Z/7: only three of the seven numbers are reached, and 2 is not.
with Fig("cubes-seven", 150) as f:
    xs = [26 + 34 * i for i in range(7)]
    hit = {i ** 3 % 7 for i in range(7)}
    assert hit == {0, 1, 6}
    for i in range(7):
        f.arrow(xs[i], 34, xs[i ** 3 % 7], 116, 0, cut=(7, 8))
    for i in range(7):
        f.dot(xs[i], 34, "a"); f.dot(xs[i], 116, "a" if i in hit else "c")
        f.text(xs[i], 20, str(i)); f.text(xs[i], 138, str(i))

# A list turned round and translated, in both orders.
with Fig("twoways", 200) as f:
    words = [("milk", "latte"), ("bread", "pane"), ("apples", "mele")]
    for col, x in enumerate((58, 198)):
        for row, (y, order) in enumerate(((8, words), (124, words[::-1]))):
            f.box(x - 42, y, 84, 68, "wash", 8)
            for i, w in enumerate(order):
                f.text(x, y + 20 + 18 * i, w[col])
    f.arrow(100, 42, 156, 42, 0, cut=(4, 4)); f.arrow(100, 158, 156, 158, 0, cut=(4, 4))
    f.arrow(58, 76, 58, 124, 0, cut=(4, 4)); f.arrow(198, 76, 198, 124, 0, cut=(4, 4))
    f.text(128, 104, "translate →", size=11); f.text(128, 90, "turn round ↓", size=11)

# The answer (3, 3, 1, 2) of a rule for the list (1, 2, 3): where each new place takes its item.
with Fig("places", 158) as f:
    sigma, old, new = (3, 3, 1, 2), (68, 128, 188), (44, 100, 156, 212)
    for j, s in enumerate(sigma):
        f.arrow(old[s - 1], 36, new[j], 118, 0, cut=(8, 9))
    for i, x in enumerate(old):
        f.dot(x, 36, KIND[i], 5.4); f.text(x, 20, str(i + 1))
    for j, s in enumerate(sigma):
        f.dot(new[j], 118, KIND[s - 1], 5.4); f.text(new[j], 142, str(s))

# Exchanging 1 and 2 leaves the permutation that moves nothing, and exchanges the two orders.
with Fig("rename-two", 150) as f:
    f.box(14, 20, 100, 92, "wash", 12); f.box(142, 20, 100, 92, "wash", 12)
    f.dot(40, 46, "a"); f.loop(40, 46); f.dot(40, 90, "b"); f.loop(40, 90)
    f.dot(192, 46, "a"); f.dot(192, 90, "b")
    f.arrow(192, 46, 192, 90, -16); f.arrow(192, 90, 192, 46, -16)
    f.text(54, 50, "identity", "start", 11); f.text(54, 94, "exchange", "start", 11)
    f.text(180, 50, "1, 2", "end", 11); f.text(180, 94, "2, 1", "end", 11)
    f.text(64, 134, "permutations"); f.text(192, 134, "orders")

# Three keys, four doors: which key opens which door. Every column has a full dot, no row is full.
with Fig("keys", 150) as f:
    opens = [{1, 2}, {2, 3}, {3, 4}]
    assert set.union(*opens) == {1, 2, 3, 4} and all(len(o) < 4 for o in opens)
    assert opens[0] | opens[2] == {1, 2, 3, 4}
    for d in range(1, 5):
        f.text(66 + 40 * (d - 1), 20, str(d))
    f.text(24, 20, "doors", size=11)
    for k, o in enumerate(opens):
        y = 48 + 36 * k
        f.box(46, y - 15, 160, 30, "wash", 15)
        f.text(24, y + 4, ("first", "second", "third")[k], size=11)
        for d in range(1, 5):
            f.dot(66 + 40 * (d - 1), y, "a" if d in o else "c", 5 if d in o else 4)

# The four maps from two doors to two keys. The first and the last are constant.
with Fig("four-maps", 104) as f:
    for i, g in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
        x0 = 12 + 62 * i
        constant = g[0] == g[1]
        f.box(x0, 10, 48, 62, "wash" if constant else "l", 9)
        for d in (0, 1):
            f.line(x0 + 13 + 22 * d, 26, x0 + 13 + 22 * g[d], 56)
        for d in (0, 1):
            f.dot(x0 + 13 + 22 * d, 26, "c", 4); f.dot(x0 + 13 + 22 * d, 56, "a" if d in g else "c", 4)
        f.text(x0 + 24, 90, " ".join(f"_{'pq'[g[d]]}_{'₁₂'[d]}" for d in (0, 1)), size=12)

# The six products of 1, s, s^2 (s = cube root of 2) with 1, r (r = square root of 2).
with Fig("six-products", 136) as f:
    names = [["1", "∛2", "∛4"], ["√2", "√2 ∛2", "√2 ∛4"]]
    for j, row in enumerate(names):
        f.box(10, 14 + 56 * j, 236, 44, "wash", 14)
        for i, s in enumerate(row):
            f.dot(50 + 78 * i, 28 + 56 * j, KIND[j], 4.6); f.text(50 + 78 * i, 49 + 56 * j, s)
    f.text(128, 130, "2 · 3 = 6", size=12)

# The real roots of X^3 - 2X^2 + 1 = (X - 1)(X^2 - X - 1): 1 alone, the golden ratio with its partner.
with Fig("three-roots", 112) as f:
    roots = [(1 - 5 ** 0.5) / 2, 1.0, (1 + 5 ** 0.5) / 2]
    assert all(abs(r ** 3 - 2 * r ** 2 + 1) < 1e-12 for r in roots)
    at = lambda r: 98 + 76 * r
    f.line(14, 62, 242, 62)
    for t in (-1, 0, 1, 2):
        f.line(at(t), 58, at(t), 66); f.text(at(t), 82, str(t).replace("-", "−"), size=11)
    f.arrow(at(roots[0]), 56, at(roots[2]), 56, -44); f.arrow(at(roots[2]), 56, at(roots[0]), 56, 44)
    f.dot(at(roots[0]), 62, "a"); f.dot(at(roots[2]), 62, "a"); f.dot(at(1), 62, "c", 5)
    f.text(at(roots[0]), 102, "−0.618…", size=11); f.text(at(roots[2]), 102, "1.618…", size=11)

# Two ways to count: the first goes to the first, the next to the next.
with Fig("two-counts", 132) as f:
    for i, (a, b) in enumerate([("zero", "zero"), ("one", "uno"), ("two", "due"), ("three", "tre")]):
        x = 28 + 58 * i
        f.text(x, 18, a, size=12); f.text(x, 124, b, size=12)
        f.dot(x, 34, "a"); f.dot(x, 102, "b"); f.arrow(x, 42, x, 94)
        f.arrow(x + 8, 34, x + (50 if i < 3 else 26), 34); f.arrow(x + 8, 102, x + (50 if i < 3 else 26), 102)

# u from P to Q, v back, and the arrow that changes nothing at P.
with Fig("there-and-back", 112) as f:
    f.dot(92, 66, "a"); f.dot(200, 66, "b")
    f.text(92, 92, "_P_"); f.text(200, 92, "_Q_")
    f.arrow(100, 60, 192, 60, -26); f.arrow(192, 72, 100, 72, -26)
    f.text(146, 30, "_u_"); f.text(146, 106, "_v_")
    f.loop(92, 66); f.text(72, 50, "1_P_", size=12)

# The numbers 0, ..., 14 by their remainders modulo 3 (rows) and modulo 5 (columns).
with Fig("fifteen", 128) as f:
    place = {(x % 3, x % 5): x for x in range(15)}
    assert len(place) == 15 and place[1, 0] == 10 and place[0, 1] == 6
    for s in range(5):
        f.text(64 + 40 * s, 16, str(s), size=11)
    for r in range(3):
        f.text(20, 44 + 34 * r, str(r), size=11)
        for s in range(5):
            f.box(46 + 40 * s, 26 + 34 * r, 36, 28, "wash" if place[r, s] in (6, 10) else "l", 7)
            f.text(64 + 40 * s, 45 + 34 * r, str(place[r, s]))

# The three complex cube roots of 2, on a circle, with the real line.
with Fig("three-places", 150) as f:
    import cmath
    cube = [2 ** (1 / 3) * cmath.exp(2j * cmath.pi * k / 3) for k in range(3)]
    assert all(abs(z ** 3 - 2) < 1e-12 for z in cube)
    x0, y0, u = 118, 76, 42
    r = u * 2 ** (1 / 3)
    f.path(f"M{x0 - r:.1f} {y0}A{r:.1f} {r:.1f} 0 1 1 {x0 + r:.1f} {y0}A{r:.1f} {r:.1f} 0 1 1 {x0 - r:.1f} {y0}", "l")
    f.line(34, y0, 236, y0)
    for z, kind in zip(cube, "abb"):
        f.dot(x0 + u * z.real, y0 - u * z.imag, kind)
    f.text(x0 + r + 8, y0 - 10, "∛2", "start"); f.text(x0 - 36, y0 - r - 2, "_ω_ ∛2", "end"); f.text(x0 - 36, y0 + r + 10, "_ω_² ∛2", "end")

# The keys of a piano from a G to the next G. The C between them is 5 keys above the one and 7 below the other.
with Fig("keys-c-g", 172) as f:
    white, black = [-5, -3, -1, 0, 2, 4, 5, 7], [-4, -2, 1, 3, 6]
    assert sorted(white + black) == list(range(-5, 8)) and (7 - -5) % 12 == 0
    names, x0, u = "GABCDEFG", 16, 28
    mid = {k: x0 + u * i + u / 2 for i, k in enumerate(white)}
    for i, k in enumerate(white):
        f.box(x0 + u * i, 62, u, 90, "wash" if names[i] in "CG" else "l", 3)
        f.text(mid[k], 144, names[i], size=12)
    for k in black:
        x = (mid[k - 1] + mid[k + 1]) / 2
        f.raw(f'<rect x="{x - 8:.1f}" y="62" width="16" height="52" rx="2" fill="currentColor"/>')
    f.arrow(mid[0], 60, mid[7], 60, -34, cut=(2, 3)); f.arrow(mid[0], 60, mid[-5], 60, 30, cut=(2, 3))
    f.text((mid[0] + mid[7]) / 2, 32, "7 up", size=12); f.text((mid[0] + mid[-5]) / 2, 34, "5 down", size=12)

# Products of the classes other than 0 modulo 5 and modulo 6: full where 1, ring where 0.
with Fig("ones-and-zeros", 172) as f:
    for n, x0, u in ((5, 22, 21), (6, 136, 21)):
        for i in range(1, n):
            f.text(x0 + u * i, 26, str(i), size=11); f.text(x0 - 1, 26 + u * i + 4, str(i), size=11)
            for j in range(1, n):
                x, y, p = x0 + u * j, 26 + u * i, i * j % n
                f.box(x - 9, y - 9, 18, 18, "wash" if p in (0, 1) else "l", 4)
                if p < 2:
                    f.text(x, y + 4, str(p), size=11)
        ones = [i for i in range(1, n) if any(i * j % n == 1 for j in range(1, n))]
        assert ones == ([1, 2, 3, 4] if n == 5 else [1, 5])
        f.text(x0 + u * n / 2, 163, f"modulo {n}", size=11)
