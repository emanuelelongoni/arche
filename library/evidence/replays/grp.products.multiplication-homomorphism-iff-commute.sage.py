"""Exhaustive ordered subgroup-pair checks in the GAP Small Groups library."""
from itertools import product

from sage.all import PermutationGroup, libgap
from sage.version import version

# Index elements by their positions in one immutable enumeration per group.
group_data = libgap.eval("""
function(G)
    local elements;
    elements := Elements(G);
    return [
        Position(elements, One(G)),
        List(elements, x -> Position(elements, x^-1)),
        List(elements, x -> List(elements, y -> Position(elements, x*y))),
        List(AllSubgroups(G), H -> List(Elements(H), x -> Position(elements, x)))
    ];
end
""")


def check_group(group):
    identity, inverse_data, table_data, subgroup_data = group_data(group).sage()
    inverse = [None] + inverse_data
    table = [None] + [[None] + row for row in table_data]
    pairs = commuting = normalising = extra = 0
    for H, K in product(map(set, subgroup_data), repeat=2):
        pairs += 1
        direct = {(h, k): table[h][k] for h, k in product(H, K)}
        preserves = all(
            direct[table[h][j], table[k][l]] == table[hk][jl]
            for (h, k), hk in direct.items()
            for (j, l), jl in direct.items()
        )
        commute = all(hk == table[k][h] for (h, k), hk in direct.items())
        assert preserves == commute
        overlap = H & K
        HK = set(direct.values())
        if preserves:
            commuting += 1
            assert HK == {table[h][k] for h in H for k in K}
            assert all(table[x][y] in HK for x, y in product(HK, repeat=2))
            assert {pair for pair, image in direct.items() if image == identity} == {
                (x, inverse[x]) for x in overlap
            }
        conjugate = {(h, k): table[table[h][k]][inverse[h]] for h, k in direct}
        if all(value in K for value in conjugate.values()):
            normalising += 1
            extra += not commute
            twisted = {(k, h): table[k][h] for h, k in direct}
            KH = set(twisted.values())
            assert all(
                twisted[table[k][conjugate[h, l]], table[h][j]] == table[kh][lj]
                for (k, h), kh in twisted.items()
                for (l, j), lj in twisted.items()
            )
            assert KH == HK
            assert {pair for pair, image in twisted.items() if image == identity} == {
                (inverse[x], x) for x in overlap
            }
            assert len(KH) * len(overlap) == len(H) * len(K)
    return pairs, commuting, normalising, extra


def check_witness():
    group = PermutationGroup(["(1,2)", "(1,3)"])
    h, k = group("(1,2)"), group("(1,3)")
    # Sage permutations act on the right, so a*b below means b after a.
    forward, reverse = k * h, h * k
    assert forward == group("(1,3,2)")
    assert reverse == group("(1,2,3)")
    assert forward != reverse
    HK = {b * a for a, b in product((group.one(), h), (group.one(), k))}
    assert HK == {group.one(), h, k, forward}
    assert len(HK) == 4 and reverse not in HK
    print("S3: (12)(13)=(132), (13)(12)=(123); HK has size 4 and misses (13)(12).")


def main():
    print(f"Sage {version}, GAP {libgap.eval('GAPInfo.Version').sage()}")
    totals = [0] * 5
    for order in range(1, 25):
        count = int(libgap.NumberSmallGroups(order))
        counts = [0] * 4
        for index in range(1, count + 1):
            counts = [a + b for a, b in zip(counts, check_group(libgap.SmallGroup(order, index)))]
        row = [count, *counts]
        totals = [a + b for a, b in zip(totals, row)]
        print(f"Order {order}: {row} (groups, ordered pairs, commuting, normalising, normalising only)")
    assert totals[4] > 0
    print(f"Totals: {totals} (same columns)")
    check_witness()


if __name__ == "__main__":
    main()
