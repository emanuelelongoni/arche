"""Finite replay for grp.permutations.average-number-of-cycles and companions."""
from collections import Counter

from sage.all import QQ, SymmetricGroup, factorial
from sage.version import version


def harmonic(n):
    return sum(QQ(1) / k for k in range(1, n + 1))


print(f"Sage {version}")
assert harmonic(4) == QQ(25) / 12
assert harmonic(10) == QQ(7381) / 2520 < 3
print("H4 = 25/12, H10 = 7381/2520 < 3")

for n in range(1, 9):
    lengths = range(1, n + 1)
    totals = Counter()
    table = Counter()
    cycles = Counter()
    fixed = Counter()
    through = Counter()
    even = Counter()
    even_types = Counter()
    odd = Counter()
    for permutation in SymmetricGroup(n):
        parts = permutation.cycle_tuples(singletons=True)
        shape = tuple(sorted(map(len, parts)))
        c = len(parts)
        sign = permutation.sign()
        if sign == 1:
            even.update(shape)
            even_types[shape] += 1
        else:
            odd[c] += 1
        if n <= 7:
            assert sign == (-1) ** (n - c)
            totals.update(shape)
            cycles[c] += 1
            fixed[shape.count(1)] += 1
            if n == 4:
                table[shape, tuple(shape.count(k) for k in lengths), c] += 1
                for part in parts:
                    for x in part:
                        through[x, len(part)] += 1

    size = factorial(n)
    if n <= 7:
        assert sum(cycles.values()) == size
        for k in lengths:
            assert totals[k] == size / k
        assert totals[1] == size
        total = sum(totals.values())
        assert total == size * harmonic(n)
        assert fixed[n - 1] == 0
        if n <= 3:
            assert total == (1, 3, 11)[n - 1]
            assert cycles == ({1: 1}, {2: 1, 1: 1}, {3: 1, 2: 3, 1: 2})[n - 1]
        print(f"S{n}: totals {[totals[k] for k in lengths]}, sum {total}, sign and fixed points OK")

    if n == 4:
        assert table == {
            ((1, 1, 1, 1), (4, 0, 0, 0), 4): 1,
            ((1, 1, 2), (2, 1, 0, 0), 3): 6,
            ((2, 2), (0, 2, 0, 0), 2): 3,
            ((1, 3), (1, 0, 1, 0), 2): 8,
            ((4,), (0, 0, 0, 1), 1): 6,
        }
        assert [totals[k] for k in lengths] + [total] == [24, 12, 8, 6, 50]
        assert [cycles[k] for k in reversed(lengths)] == [1, 6, 11, 6]
        assert [fixed[j] for j in range(5)] == [9, 8, 6, 0, 1]
        assert all(through[x, k] == 6 for x in lengths for k in lengths)
        assert total / size == QQ(25) / 12
        print("S4: five rows, columns, both distributions and all four points OK")

    count = sum(even_types.values())
    mean = QQ(sum(even.values())) / count
    if n == 1:
        assert count == 1 and mean == 1
        continue
    assert count == size / 2
    if n == 2:
        assert even_types == {(1, 1): 1} and mean == 2 and harmonic(n) == QQ(3) / 2
    if n == 3:
        assert even_types == {(1, 1, 1): 1, (3,): 2}
        assert sorted(map(len, even_types.elements()), reverse=True) == [3, 1, 1]
        assert [even[k] for k in lengths] == [3, 0, 2]
        assert count / QQ(2) == QQ(3) / 2 and count / QQ(3) == 1
        assert odd == {2: 3} and QQ(sum(odd.elements())) / sum(odd.values()) == 2
        assert mean == QQ(5) / 3 and (mean + 2) / 2 == harmonic(n) == QQ(11) / 6
    if n == 4:
        assert even_types == {(1, 1, 1, 1): 1, (2, 2): 3, (1, 3): 8}
        assert mean == QQ(13) / 6 and harmonic(n) == QQ(25) / 12
    if n >= 3:
        assert QQ(even[1]) / count == 1
    assert mean - harmonic(n) == QQ((-1) ** n) / (n * (n - 1))
    print(f"A{n}: mean {mean}, difference {mean - harmonic(n)}, fixed mean {QQ(even[1]) / count}")
