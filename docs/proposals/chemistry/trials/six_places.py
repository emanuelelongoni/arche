"""What counting can and cannot say about six places round a centre. Standard library only.

Run: python3 docs/proposals/chemistry/trials/six_places.py
"""
from itertools import combinations, permutations
from math import cos, pi, sin

turn = lambda k, z=0.0: (cos(k), sin(k), z)
SHAPES = {
    "hexagon": [turn(k * pi / 3) for k in range(6)],
    "prism": [turn(2 * k * pi / 3, z) for z in (-0.8, 0.8) for k in range(3)],
    "octahedron": [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)],
    "tetrahedron": [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)],
    "square": [(1, 1, 0), (1, -1, 0), (-1, -1, 0), (-1, 1, 0)],
}


def distance(p, i, j):
    return round(sum((a - b) ** 2 for a, b in zip(p[i], p[j])) ** 0.5, 6)


def volume(p, i, j, k):
    """Volume spanned by three places seen from the centre; its sign is their handedness."""
    (a, b, c), (d, e, f), (g, h, l) = p[i], p[j], p[k]
    return a * (e * l - f * h) - b * (d * l - f * g) + c * (d * h - e * g)


def symmetries(p):
    """All permutations that keep distances, and those among them that a turn in space can do."""
    n = len(p)
    full = [q for q in permutations(range(n))
            if all(distance(p, i, j) == distance(p, q[i], q[j]) for i, j in combinations(range(n), 2))]
    triple = next((t for t in combinations(range(n), 3) if abs(volume(p, *t)) > 1e-6), None)
    if triple is None:  # flat: a turn through the plane does what a mirror does
        return full, full
    return full, [q for q in full if volume(p, *triple) * volume(p, *(q[i] for i in triple)) > 0]


def patterns(group, labels):
    seen, count = set(), 0
    for c in set(permutations(labels)):
        if c not in seen:
            count += 1
            seen |= {tuple(c[i] for i in g) for g in group}
    return count


def third(group):
    """For each kind of pair: how many pairs, and how many kinds of triple contain one of them."""
    out = {}
    for pair in combinations(range(6), 2):
        orbit = frozenset(frozenset(g[i] for i in pair) for g in group)
        triples = {frozenset(frozenset(g[i] for i in pair + (k,)) for g in group) for k in range(6) if k not in pair}
        out[orbit] = (len(orbit), len(triples))
    return sorted(out.values())


def clamps(p, group):
    """Three equal clamps, none across the longest distance, up to the group."""
    longest = max(distance(p, i, j) for i, j in combinations(range(6), 2))
    ways = {frozenset(frozenset(q[i:i + 2]) for i in (0, 2, 4)) for q in permutations(range(6))}
    ways = [w for w in ways if all(distance(p, *e) < longest for e in w)]
    return len({frozenset(frozenset(frozenset(g[i] for i in e) for e in w) for g in group) for w in ways})


if __name__ == "__main__":
    for name, p in SHAPES.items():
        full, turns = symmetries(p)
        kinds = ["AAAAAB", "AAAABB", "AAABBB", "AAAABC", "AAABBC", "AABBCC", "ABCDEF"] if len(p) == 6 else ["AAAB", "AABB", "AABC", "ABCD"]
        print(f"{name}: {len(turns)} turns, {len(full)} with mirrors")
        print("  mirror images counted once:", {k: patterns(full, k) for k in kinds})
        print("  counted apart:             ", {k: patterns(turns, k) for k in kinds})
        if len(p) == 6:
            print("  pairs, and what a third equal group gives:", third(full))
            print("  three clamps: apart", clamps(p, turns), "once", clamps(p, full))
    hexagon, prism = (set(symmetries(SHAPES[s])[0]) for s in ("hexagon", "prism"))
    same = [r for r in permutations(range(6))
            if {tuple(r[g[r.index(i)]] for i in range(6)) for g in hexagon} == prism]
    print("renamings of the places that turn the symmetries of the hexagon into those of the prism:", len(same))
