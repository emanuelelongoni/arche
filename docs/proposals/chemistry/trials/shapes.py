"""Every count that the inquiry `count-isomers` uses, worked out from coordinates. Standard library only.

The symmetries of each set of places are not looked up. They are found by trying all permutations and keeping those
that preserve every distance; a symmetry counts as a turn if some rotation of space carries it out.

Run: python3 docs/proposals/chemistry/trials/shapes.py
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import cos, dist, isclose, pi, sin, sqrt


def ring(n, r=1.0, z=0.0, first=0.0):
    return [(r * cos(first + 2 * pi * k / n), r * sin(first + 2 * pi * k / n), z) for k in range(n)]


def two_planes(t):
    """Six places over and under the corners of a hexagon, by turns, at the height t."""
    return [(x, y, t if i % 2 == 0 else -t) for i, (x, y, _) in enumerate(ring(6))]


def prism(h):
    """Numbered as Ladenburg did: 1, 3, 5 above and 4, 6, 2 under them."""
    top = ring(3)
    p = [None] * 6
    for k, (x, y, _) in enumerate(top):
        p[2 * k], p[(2 * k + 3) % 6] = (x, y, h / 2), (x, y, -h / 2)
    return p


SHAPES = {
    "hexagon": ring(6),
    "prism": prism(1.3),
    "prism, all edges equal": prism(sqrt(3)),
    "two planes": two_planes(0.3),
    "two planes, far apart": two_planes(1.4),
    "octahedron": two_planes(sqrt(0.5)),
    "square": ring(4),
    "tetrahedron": [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)],
}


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))


def symmetries(p):
    """(all, turns): permutations g, where the place i goes to g[i]. The centre of each set is the origin."""
    n, everything, turns = len(p), [], []
    frame = next((f for f in combinations(range(n), 3) if abs(det(*(p[i] for i in f))) > 1e-6), None)
    for g in permutations(range(n)):
        if all(isclose(dist(p[i], p[j]), dist(p[g[i]], p[g[j]]), abs_tol=1e-9) for i, j in combinations(range(n), 2)):
            everything.append(g)
            # In a plane through the origin a mirror can be replaced by a turn over.
            if frame is None or det(*(p[i] for i in frame)) * det(*(p[g[i]] for i in frame)) > 0:
                turns.append(g)
    return everything, turns


def forms(things, group, move):
    """The orbits of a list of things."""
    left, out = set(things), []
    while left:
        x = min(left)
        orbit = {move(g, x) for g in group}
        out.append(orbit)
        left -= orbit
    return out


def move_word(g, w):
    new = [None] * len(w)
    for i, letter in enumerate(w):
        new[g[i]] = letter
    return "".join(new)


def words(letters):
    return sorted(set("".join(q) for q in permutations(letters)))


def matchings(places):
    if not places:
        return [()]
    a, rest = places[0], places[1:]
    return [((a, b),) + m for b in rest for m in matchings(tuple(x for x in rest if x != b))]


def move_pairs(g, m):
    return tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in m))


if __name__ == "__main__":
    group = {name: symmetries(p) for name, p in SHAPES.items()}
    six = [n for n in SHAPES if len(SHAPES[n]) == 6]
    print("symmetries, and turns among them:", {n: tuple(map(len, g)) for n, g in group.items()})
    flat = ["hexagon", "prism", "prism, all edges equal", "two planes", "two planes, far apart"]
    assert all(set(group[n][0]) == set(group["hexagon"][0]) for n in flat)
    assert all(set(group[n][1]) == set(group["prism"][1]) for n in flat[1:])
    assert all(set(group["hexagon"][0]) < set(group["octahedron"][0]) for _ in [0])
    print("hexagon, prism and two planes move the six places alike; prism and two planes also in their turns\n")

    print("forms counted with turns / with mirror images taken together")
    for letters in ("xhhhhh", "xxhhhh", "xxxhhh", "xyhhhh", "xxyhhh", "xxxyhh", "abcdef"):
        print(f"  {letters}", {n: tuple(len(forms(words(letters), g, move_word)) for g in reversed(group[n])) for n in six if "," not in n})
    for letters in ("aabb", "abcd"):
        print(f"  {letters}  ", {n: tuple(len(forms(words(letters), g, move_word)) for g in reversed(group[n])) for n in ("square", "tetrahedron")})

    print("\na third change after two (hexagon):")
    full = group["hexagon"][0]
    for a, b in ((0, 1), (0, 2), (0, 3)):
        for third in "xy":
            found = Counter()
            for k in set(range(6)) - {a, b}:
                w = "".join("x" if i in (a, b) else third if i == k else "h" for i in range(6))
                found[min(move_word(g, w) for g in full)] += 1
            print(f"  places {a + 1},{b + 1} and then {third}: {len(found)} products, places leading to each {sorted(found.values())}")

    print("\nwhat was found decides exactly if the numbers are 3 and at least 2:")
    true = (2, 3, 1)
    for seen in product((1, 2, 3), repeat=3):
        fits = [q for q in permutations(true) if all(s <= t for s, t in zip(seen, q))]
        if fits:
            assert (len(fits) == 1) == (sorted(seen)[2] == 3 and sorted(seen)[1] == 2)

    print("\nthree clamps, each over a pair that is not the farthest apart; turns / mirror images together")
    for n in six:
        p = SHAPES[n]
        far = max(dist(a, b) for a, b in combinations(p, 2))
        ok = [m for m in matchings(tuple(range(6))) if all(dist(p[a], p[b]) < far - 1e-9 for a, b in m)]
        print(f"  {n}: {len(ok)} ways,", tuple(len(forms(ok, g, move_pairs)) for g in reversed(group[n])))

    print("\ntwo clamps and two different groups; turns / mirror images together")
    for n in ("hexagon", "prism", "octahedron"):
        p = SHAPES[n]
        far = max(dist(a, b) for a, b in combinations(p, 2))
        things = [((a, b), m) for a, b in permutations(range(6), 2) for m in matchings(tuple(set(range(6)) - {a, b}))
                  if all(dist(p[i], p[j]) < far - 1e-9 for i, j in m)]
        act = lambda g, x: ((g[x[0][0]], g[x[0][1]]), move_pairs(g, x[1]))
        print(f"  {n}:", tuple(len(forms(things, g, act)) for g in reversed(group[n])))
