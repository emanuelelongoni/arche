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
    f.dot(64, 46, "a"); f.loop(64, 46); f.dot(64, 90, "b"); f.loop(64, 90)
    f.dot(192, 46, "a"); f.dot(192, 90, "b")
    f.arrow(192, 46, 192, 90, -16); f.arrow(192, 90, 192, 46, -16)
    f.text(76, 50, "identity", "start", 11); f.text(76, 94, "(1 2)", "start", 11)
    f.text(180, 50, "1, 2", "end", 11); f.text(180, 94, "2, 1", "end", 11)
    f.text(64, 134, "permutations"); f.text(192, 134, "orders")
