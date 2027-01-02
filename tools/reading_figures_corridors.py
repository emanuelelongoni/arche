"""Draw the figures of the reading on the walk to a second round trip. The ways through the piece are found by trying.

    python3 tools/reading_figures_corridors.py
"""
import itertools
import math

import drill_figures as df

ROOT = df.HERE.parents[2]
df.HERE = ROOT / "library/developments/dev.comb.corridors.long.the-second-round/figures"
df.HERE.mkdir(parents=True, exist_ok=True)
Fig = df.Fig
WIDE = ' style="stroke-width:4"'
DASH = ' style="stroke-dasharray:4 5"'

# A path with the end w, bent at x.
with Fig("bend", 176) as f:
    X = [20 + 36 * i for i in range(7)]
    for base, bent in ((40, False), (124, True)):
        if bent:
            f.line(X[0], base, X[3], base, "l")
            f.line(X[4], base, X[6], base, "l")
            f.line(X[3], base, X[4], base, "h")
            f.path(f"M{X[3]} {base}Q{(X[3] + X[6]) / 2} {base - 46} {X[6]} {base}", "l")
        else:
            f.line(X[0], base, X[6], base, "l")
            f.path(f"M{X[3]} {base}Q{(X[3] + X[6]) / 2} {base - 46} {X[6]} {base}", "h", DASH)
        end = 4 if bent else 6
        for i, x in enumerate(X):
            f.dot(x, base, "b" if i == end else "a")
        for i, name in ((0, "u"), (1, "v"), (3, "x"), (6, "w")):
            f.text(X[i], base + 24, f"_{name}_")
        if bent:
            f.text(X[4], base + 24, "end", size=13)

EDGES = ["AB", "AD", "BE", "CD", "CF", "EF", "Dk", "Ek", "Fk"]
JOINED = {frozenset(e) for e in EDGES}


def places(x, y, r, inner):
    out = {"k": (x, y)}
    for ring, names in ((r, "ABC"), (inner, "DEF")):
        for i, name in enumerate(names):
            a = 2 * math.pi * i / 3
            out[name] = (x + ring * math.sin(a), y - ring * math.cos(a))
    return out


with Fig("piece", 210) as f:
    at = places(128, 128, 84, 40)
    for name in "ABC":
        x, y = at[name]
        f.line(x, y, x + (x - 128) * 0.28, y + (y - 128) * 0.28, "h")
    for e in EDGES:
        f.line(*at[e[0]], *at[e[1]], "l")
    for name, (x, y) in at.items():
        f.dot(x, y)
        dx, dy = {"A": (14, 2), "B": (0, 20), "C": (0, 20), "D": (12, -2), "E": (2, 18), "F": (-2, 18), "k": (12, -4)}[name]
        f.text(x + dx, y + dy, f"_{name}_")

with Fig("crossings", 96) as f:
    for i, (a, b) in enumerate(("AB", "AC", "BC")):
        at = places(44 + 84 * i, 58, 40, 19)
        rest = [v for v in at if v not in (a, b)]
        ways = [(a, *p, b) for p in itertools.permutations(rest) if all(frozenset(e) in JOINED for e in itertools.pairwise((a, *p, b)))]
        assert len(ways) == 1, ways
        for e in EDGES:
            f.line(*at[e[0]], *at[e[1]], "h")
        f.path("M" + "L".join(f"{df.n1(at[v][0])} {df.n1(at[v][1])}" for v in ways[0]), "l", WIDE)
        for v in (a, b):
            f.dot(*at[v], "b")


def bent(path, x):
    i = path.index(x)
    return path[:i + 1] + path[:i:-1]


# The piece in the place of one of four towns: u is joined to A, w to B, z to C. The ten doors between the two round trips over uA.
NET = JOINED | {frozenset(e) for e in ("uA", "wB", "zC", "uw", "uz", "wz")}
rooms, came = ["uADCFkEBwz"], [None]
while True:
    now = rooms[-1]
    on = [x for x in "ABCDEFkwz" if frozenset((x, now[-1])) in NET and x not in (now[-2], came[-1] and came[-1][1])]
    if not on:
        break
    assert len(on) == 1
    rooms.append(bent(now, on[0]))
    came.append(now[-1] + on[0])
assert len(rooms) == 11 and rooms[-1] == "uABEFkDCzw"
# Over a road to k: the second and the third time the end jumps to k, and in between, before it, it stays there.
assert [i for i, e in enumerate(came) if e and e[1] == "k"] == [5, 9] and [i for i, r in enumerate(rooms) if r[-1] == "k"] == [2]
assert all(rooms[i - 1][rooms[i - 1].index("k") - 1] == "D" for i in (5, 9))

with Fig("ten", 560, 720) as f:
    stub = {"A": "u", "B": "w", "C": "z"}
    for i, room in enumerate(rooms):
        cx, cy = 90 + 180 * (i % 4), 88 + 186 * (i // 4)
        at = places(cx, cy, 52, 25)
        for p, o in stub.items():
            x, y = at[p]
            at[o] = (x + (x - cx) * 0.34, y + (y - cy) * 0.34)
        if came[i] and came[i][1] == "k" or room[-1] == "k":
            f.raw(f'<circle class="wash" cx="{cx}" cy="{cy}" r="17"/>')
        drawn = [*EDGES, "uA", "wB", "zC"]
        for e in drawn:
            f.line(*at[e[0]], *at[e[1]], "h")
        used = {frozenset(e) for e in itertools.pairwise(room)}
        for e in drawn:
            if frozenset(e) in used and not (came[i] and frozenset(e) == frozenset(came[i])):
                f.path(f"M{df.n1(at[e[0]][0])} {df.n1(at[e[0]][1])}L{df.n1(at[e[1]][0])} {df.n1(at[e[1]][1])}", "l", WIDE)
        if came[i]:
            e = came[i]
            f.path(f"M{df.n1(at[e[0]][0])} {df.n1(at[e[0]][1])}L{df.n1(at[e[1]][0])} {df.n1(at[e[1]][1])}", "x", WIDE)
        for v in "ABCDEFk":
            f.dot(*at[v], r=3)
        if room[-1] in "ABCDEFk":
            f.dot(*at[room[-1]], "b", r=6.5)
        f.text(cx, cy + 78, f"door {i}" if i else "start", size=23)
