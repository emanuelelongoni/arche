"""Draw the figures of the readings on combinatorics. Positions that state something are computed.

    python3 tools/reading_figures_combinatorics.py
"""
import itertools as it

import drill_figures as df

ROOT = df.HERE.parents[2] / "library/developments"
Fig, n1, KIND = df.Fig, df.n1, df.KIND


def page(reading):
    """The figures drawn after this belong to this reading."""
    df.HERE = ROOT / reading / "figures"
    df.HERE.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------- when have two collections the same number of elements
page("dev.comb.tally.rules.same-number")

# A tournament with six players. Every game (a joint) carries the number of its loser.
GAMES = [(1, 2, 2), (3, 4, 3), (5, 6, 6), (1, 4, 1), (4, 5, 5)]
with Fig("bracket", 176) as f:
    at = {p: (24 + 41.6 * (p - 1), 146) for p in range(1, 7)}
    for p, (x, y) in at.items():
        f.text(x, y + 19, str(p))
    level = {0: 108, 1: 108, 2: 108, 3: 66, 4: 24}
    joints, out = [], set()
    for i, (p, q, loser) in enumerate(GAMES):
        assert not {p, q} & out
        out.add(loser)
        (x, y), (u, v), h = at[p], at[q], level[i]
        f.path(f"M{n1(x)} {n1(y)}V{h}H{n1(u)}V{n1(v)}")
        joints.append(((x + u) / 2, h, loser))
        at[p] = at[q] = ((x + u) / 2, h)
    assert len(out) == len(GAMES) == 5
    for x, y, loser in joints:
        f.dot(x, y, "c", 11); f.text(x, y + 5, str(loser))

# Two counts of three things.
with Fig("counts", 152) as f:
    xs = (56, 128, 200)
    other = (3, 1, 2)
    for i, x in enumerate(xs):
        f.text(x, 16, str(i + 1)); f.text(x, 148, str(i + 1))
        f.arrow(x, 22, x, 76, cut=(2, 11))
        f.arrow(x, 132, xs[other[i] - 1], 76, cut=(3, 11))
    for i, x in enumerate(xs):
        f.dot(x, 76, KIND[i], 6)

# The whole numbers and the numbers from 1 on, matched twice.
with Fig("shift", 196) as f:
    X = lambda n: 22 + 40 * n
    for top, step in ((26, 0), (124, 1)):
        low = top + 44
        for n in range(6):
            f.dot(X(n), top, "c" if step == 0 and n == 0 else "a"); f.text(X(n), top - 11, str(n), size=12)
            if n:
                f.dot(X(n), low, "b"); f.text(X(n), low + 20, str(n), size=12)
            if (n or step) and n + step < 6:
                f.arrow(X(n), top, X(n + step), low)
        f.text(246, top + 4, "…"); f.text(246, low + 4, "…")

# One step of the proof: exchange, then take away.
with Fig("exchange", 222) as f:
    X = lambda n: 60 + 45 * (n - 1)
    first = {1: 2, 2: 1, 3: 3}
    t = {3: 4, 4: 3}
    second = {i: t.get(p, p) for i, p in first.items()}
    third = {i: p for i, p in second.items() if i < 3}
    for k, (g, m, n) in enumerate(((first, 3, 4), (second, 3, 4), (third, 2, 3))):
        top, low = 20 + 76 * k, 58 + 76 * k
        assert len(set(g.values())) == m and all(1 <= p <= n for p in g.values())
        for p in range(1, n + 1):
            f.box(X(p) - 11, low - 9, 22, 18, "wash", r=6); f.text(X(p), low + 5, str(p), size=12)
        for i, p in g.items():
            f.arrow(X(i), top, X(p), low - 8, cut=(9, 3)); f.dot(X(i), top, "a"); f.text(X(i) - 12, top + 1, str(i), size=12)

# The fibres of a map from six things to four values.
with Fig("fibres", 134) as f:
    for i, size in enumerate((3, 1, 0, 2)):
        x = 38 + 60 * i
        f.box(x - 17, 6, 34, 80, "wash", r=16)
        for j in range(size):
            f.dot(x, 72 - 25 * j, "a", 5)
        f.dot(x, 110, "b", 5); f.text(x, 131, f"_{'pqrs'[i]}_")
    f.path("M14 110H242", "h")

# The numbers from 0 to 35, each at its remainders by 4 (rows) and by 9 (columns).
with Fig("thirtysix", 142) as f:
    w, h, x0, y0 = 24, 24, 38, 38
    f.text(x0 + 4.5 * w, 12, "remainder by 9", size=11.5); f.text(12, y0 + 2 * h + 4, "by 4", size=11.5)
    seen = {(n % 4, n % 9): n for n in range(36)}
    assert len(seen) == 36
    for c in range(9):
        f.text(x0 + (c + .5) * w, 30, str(c), size=11)
    for r in range(4):
        f.text(31, y0 + (r + .5) * h + 4, str(r), size=11)
    f.box(x0, y0, 9 * w, 4 * h, "wash", r=6)
    for (r, c), n in seen.items():
        f.text(x0 + (c + .5) * w, y0 + (r + .5) * h + 5, str(n), size=13)

# ---------------------------------------------------------------- in how many ways can one choose
page("dev.comb.tally.multinomial.how-many-choices")

# The four kinds of choice for two letters: words on the left, selections on the right.
with Fig("four", 214) as f:
    words = ["aa", "ab", "ba", "bb"]
    sel = {frozenset("a"): "2 × _a_", frozenset("ab"): "_a_ and _b_", frozenset("b"): "2 × _b_"}
    f.text(62, 14, "ordered", size=12); f.text(196, 14, "forgotten", size=12)
    f.text(128, 40, "with repetition", size=11.5)
    Y = {w: 62 + 24 * i for i, w in enumerate(words)}
    Z = {s: 62 + 36 * i for i, s in enumerate(sel)}
    for w in words:
        f.text(62, Y[w] + 5, f"_{w}_"); f.line(78, Y[w], 158, Z[frozenset(w)], "l")
    for s, name in sel.items():
        f.text(196, Z[s] + 5, name)
    f.line(14, 154, 242, 154, "h")
    f.text(128, 172, "without", size=11.5)
    for i, w in enumerate([w for w in words if len(set(w)) == 2]):
        f.text(62, 186 + 24 * i, f"_{w}_"); f.line(78, 181 + 24 * i, 158, 193, "l")
    f.text(196, 198, "{_a_, _b_}")

# The subsets of {a, b, c} as words of zeros and ones.
with Fig("bits", 150) as f:
    for i, w in enumerate(it.product((0, 1), repeat=3)):
        x, y = 20 + 128 * (i // 4), 16 + 36 * (i % 4)
        f.text(x + 14, y + 5, "".join(map(str, w)))
        for j, b in enumerate(w):
            f.dot(x + 48 + 19 * j, y, "a" if b else "c", 5)

# Forgetting in steps, for three letters A, two letters P and one Y.
named = [p for p in set(it.permutations(["A1", "A2", "A3", "P1", "P2", "Y1"]))]
word = {p: "".join(s[0] for s in p) for p in named}
places = {w: tuple(i for i, s in enumerate(w) if s == "A") for w in word.values()}
fibre = lambda values: {list(values).count(v) for v in set(values)}
assert len(named) == 720 and len(places) == 60 and len(set(places.values())) == 20
assert fibre(word.values()) == {12} and fibre(places.values()) == {3}
with Fig("tower", 228) as f:
    floors = [(720, "with names", "P₂A₁P₁A₃YA₂"), (60, "words", "PAPAYA"), (20, "places of A", "− A − A − A")]
    steps = [(12, "forget names"), (3, "forget P and Y")]
    for i, (n, name, example) in enumerate(floors):
        y = 24 + 86 * i
        f.box(92, y - 18, 150, 40, "wash", r=12)
        f.text(167, y + 7, example, size=15); f.text(48, y, str(n), size=17); f.text(48, y + 17, name, size=11.5)
        if i:
            m, what = steps[i - 1]
            assert floors[i - 1][0] == m * n
            f.arrow(167, y - 62, 167, y - 18, cut=(3, 3))
            f.text(176, y - 36, what, "start", 11.5); f.text(156, y - 36, f"{m} : 1", "end", 12)

# The three selections of two from two, as rows of two stars and one bar.
with Fig("bars", 104) as f:
    for i in range(3):
        y = 18 + 34 * i
        for j in range(3):
            x = 34 + 30 * j
            if j == i:
                f.line(x, y - 11, x, y + 11)
            else:
                f.dot(x, y, "a" if j < i else "b", 5.5)
        f.text(140, y + 5, ("0 × _a_, 2 × _b_", "1 × _a_, 1 × _b_", "2 × _a_, 0 × _b_")[i], "start")
