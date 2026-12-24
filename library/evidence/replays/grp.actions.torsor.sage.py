"""Replay the product-fibre, choice-of-origin, and transporter claims."""
from itertools import permutations, product

from sage.all import AlternatingGroup, DihedralGroup, QuaternionGroup, SymmetricGroup


def move(x, pair):
    h, k = pair
    return h * ~x, x * k


def check_fibres(name, group):
    subgroups = [set(subgroup) for subgroup in group.subgroups()]
    fibre_count = 0
    for H, K in product(subgroups, repeat=2):
        intersection = H & K
        fibres = {}
        for h, k in product(H, K):
            fibres.setdefault(h * k, set()).add((h, k))
        for fibre in fibres.values():
            for pair in fibre:
                assert move(group.one(), pair) == pair
                orbit = {move(x, pair) for x in intersection}
                assert orbit == fibre and len(orbit) == len(intersection)
                h, k = pair
                for x in intersection:
                    inverse_parameter = ~x
                    assert move(x, pair) == (h * inverse_parameter, ~inverse_parameter * k)
                    assert ~h * move(x, pair)[0] == ~x
                    for y in intersection:
                        assert move(y, move(x, pair)) == move(y * x, pair)
            fibre_count += 1
    print(f"{name}: {len(subgroups)**2} subgroup pairs, {fibre_count} product fibres checked")


def cycle(*cycles):
    images = list(range(1, 5))
    for entries in cycles:
        for i, point in enumerate(entries):
            images[point - 1] = entries[(i + 1) % len(entries)]
    return tuple(images)


def compose(p, q):
    return tuple(p[i - 1] for i in q)


def check_printed_example():
    e = cycle()
    r, r_inv = cycle((1, 2, 3, 4)), cycle((1, 4, 3, 2))
    t = cycle((1, 3), (2, 4))
    H = {e, r, compose(r, r), r_inv}
    K = {e, cycle((1, 2), (3, 4)), t, cycle((1, 4), (2, 3))}
    printed = {(r, cycle((1, 2), (3, 4))), (r_inv, cycle((1, 4), (2, 3)))}
    assert H & K == {e, t} and compose(t, t) == e
    assert {pair for pair in product(H, K) if compose(*pair) == cycle((1, 3))} == printed
    left, right = tuple(printed)
    for (h, k), other in [(left, right), (right, left)]:
        assert (compose(h, t), compose(t, k)) == other
        assert h != e and k != e
    print("S_4: both printed expressions of (1 3) and their exchange checked")


def check_origin(group, points, act, label):
    elements = list(group)
    p_index = {p: i for i, p in enumerate(points)}
    equivariant = {
        images for images in permutations(points)
        if all(images[p_index[act(g, p)]] == act(g, images[p_index[p]])
               for g, p in product(elements, points))
    }

    def theta(base, b):
        coordinates = {act(g, base): g for g in elements}
        return tuple(act(coordinates[p] * ~b, base) for p in points)

    for base in points:
        assert act(group.one(), base) == base
        values = {theta(base, b) for b in elements}
        assert values == equivariant and len(values) == len(elements)
        for a, b in product(elements, repeat=2):
            assert act(b, act(a, base)) == act(b * a, base)
            assert theta(act(a, base), b) == theta(base, ~a * b * a)
            first, second = theta(base, a), theta(base, b)
            assert tuple(first[p_index[p]] for p in second) == theta(base, a * b)
    print(f"S_3 {label}: choice of origin checked at all {len(points)} points")


def check_transporters(group):
    points = range(1, 5)
    elements = list(group)
    for x, y in product(points, repeat=2):
        transporter = {g for g in elements if g(x) == y}
        assert transporter
        for point, multiply in [
            (y, left_move), (x, right_move),
        ]:
            # Sage multiplies permutations in application order.
            stabiliser = {s for s in elements if s(point) == point}
            for g in transporter:
                assert multiply(g, group.one()) == g
                orbit = {multiply(g, s) for s in stabiliser}
                assert orbit == transporter and len(orbit) == len(stabiliser)
            for g, s, t in product(transporter, stabiliser, stabiliser):
                if multiply is left_move:
                    assert multiply(multiply(g, s), t) == multiply(g, s * t)
                else:
                    assert multiply(multiply(g, s), t) == multiply(g, t * s)
    print("S_4: both transporter actions checked for all 16 ordered point pairs")


def left_move(g, s):
    return g * s


def right_move(g, s):
    return s * g


if __name__ == "__main__":
    for name, group in [
        ("S_3", SymmetricGroup(3)), ("D_4", DihedralGroup(4)),
        ("Q_8", QuaternionGroup()), ("A_4", AlternatingGroup(4)),
    ]:
        check_fibres(name, group)
    check_printed_example()
    group = SymmetricGroup(3)
    check_origin(group, list(group), lambda g, p: g * p, "regular set")
    labels = dict(enumerate(group))
    points = {g: i for i, g in labels.items()}
    check_origin(group, list(labels), lambda g, i: points[g * labels[i]], "relabelled set")
    check_transporters(SymmetricGroup(4))
