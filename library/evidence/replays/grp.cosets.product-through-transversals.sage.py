"""Finite replay for the orbit, comparison and transversal product formula."""
from itertools import product
from random import Random

from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap


def transversals(subgroup, overlap, table, rng, left):
    """Choose one element per coset, in fixed order or with a seeded RNG."""
    remaining = set(subgroup)
    while remaining:
        g = min(remaining)
        coset = sorted({table[g][x] if left else table[x][g] for x in overlap})
        remaining.difference_update(coset)
        yield coset[0] if rng is None else rng.choice(coset)


def check_group(group, order, rng):
    elements = libgap.Elements(group)
    gap_table = libgap.eval("elts -> List(elts, a -> List(elts, b -> Position(elts,a*b)-1))")
    table = gap_table(elements).sage()
    identity = int(libgap.Position(elements, libgap.One(group))) - 1
    universe = tuple(range(order))
    inv = [row.index(identity) for row in table]
    subgroups = [
        tuple(sorted(int(libgap.Position(elements, x)) - 1 for x in libgap.Elements(sub)))
        for sub in libgap.AllSubgroups(group)
    ]
    mul = lambda a, b: (table[a[0]][b[0]], table[a[1]][b[1]])
    action = {
        (h, k): tuple(table[table[h][g]][inv[k]] for g in universe)
        for h, k in product(universe, repeat=2)
    }
    # The full acting group includes all restrictions to H × K.
    assert action[identity, identity] == universe
    for a, first in action.items():
        for b, second in action.items():
            assert action[mul(a, b)] == tuple(first[g] for g in second)

    for H, K in product(subgroups, repeat=2):
        pairs = tuple(product(H, K))
        overlap = set(H) & set(K)
        delta = {(x, x) for x in overlap}
        fibres = {}
        J = lambda a: (a[0], inv[a[1]])
        for h, k in pairs:
            value = table[h][k]
            fibres.setdefault(value, set()).add((h, k))
            assert action[J((h, k))][identity] == value
        assert {action[a][identity] for a in pairs} == fibres.keys()
        assert {a for a in pairs if action[a][identity] == identity} == delta
        assert len(fibres) * len(overlap) == len(pairs)
        for h, k in pairs:
            assert {J(a) for a in fibres[table[h][k]]} == {
                mul(J((h, k)), d) for d in delta
            }
        unit_fibre = fibres[identity]
        assert all(mul(a, b) in unit_fibre for a, b in product(unit_fibre, repeat=2)) == all(
            table[x][y] == table[y][x] for x, y in product(overlap, repeat=2)
        )
        assert all(J(mul(a, b)) == mul(J(a), J(b)) for a, b in product(pairs, repeat=2)) == all(
            table[x][y] == table[y][x] for x, y in product(K, repeat=2)
        )
        S = tuple(transversals(K, overlap, table, rng, left=False))
        fixed = tuple(transversals(H, overlap, table, None, left=True))
        random = tuple(transversals(H, overlap, table, rng, left=True))
        # A second distinct transversal exists exactly when the overlap is nontrivial.
        while len(overlap) > 1 and random == fixed:
            random = tuple(transversals(H, overlap, table, rng, left=True))
        for T in (fixed, random):
            assert len(T) * len(overlap) == len(H)
            values = [table[t][k] for t, k in product(T, K)]
            triples = [table[table[t][x]][s] for t, x, s in product(T, overlap, S)]
            assert len(values) == len(set(values)) and set(values) == fibres.keys()
            assert len(triples) == len(set(triples)) and set(triples) == fibres.keys()
    return len(subgroups) ** 2


def check_witness():
    # Right-to-left function composition, with labels 1, 2, 3.
    compose = lambda a, b: tuple(a[i - 1] for i in b)
    e, swap12, swap13, cycle132 = (1, 2, 3), (2, 1, 3), (3, 2, 1), (3, 1, 2)
    H = (e, swap12)
    S = (e, swap13, cycle132)
    assert len({compose(s, x) for s, x in product(S, H)}) == 6
    assert len({compose(x, s) for x, s in product(H, S)}) == 4
    print("S3 witness: six products sx and four products xs", flush=True)


def main():
    print(f"SageMath {SAGE_VERSION}; GAP {libgap.eval('GAPInfo.Version').sage()}", flush=True)
    check_witness()
    rng = Random(20261220)
    for order in range(1, 25):
        count = int(libgap.NumberSmallGroups(order))
        pairs = sum(check_group(libgap.SmallGroup(order, i), order, rng)
                    for i in range(1, count + 1))
        print(f"order {order}: {count} groups, {pairs} ordered subgroup pairs", flush=True)


if __name__ == "__main__":
    main()
