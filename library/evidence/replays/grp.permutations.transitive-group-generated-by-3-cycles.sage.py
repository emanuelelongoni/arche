"""Finite tests of transitive generation by 3-cycles, using Sage and GAP."""

from itertools import combinations
from math import comb
from random import Random

from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap


def cycles(n):
    result = []
    for a, b, c in combinations(range(1, n + 1), 3):
        t = gap.eval(f"({a},{b},{c})")
        result.extend([t, t**-1])
    assert len(result) == 2 * comb(n, 3)
    return result


def census(n):
    symmetric = gap.SymmetricGroup(n)
    alternating = gap.AlternatingGroup(n)
    points = list(range(1, n + 1))
    triples = cycles(n)
    if n <= 7:
        source = "GAP conjugacy classes of subgroups"
        reps = (cl.Representative() for cl in symmetric.ConjugacyClassesSubgroups())
        groups = (k for k in reps if gap.IsTransitive(k, points))
    else:
        source = "GAP transitive groups library"
        groups = (gap.TransitiveGroup(n, i)
                  for i in range(1, int(gap.NrTransitiveGroups(n)) + 1))
    total = hits = 0
    for k in groups:
        assert gap.IsTransitive(k, points)
        total += 1
        h = symmetric.Subgroup([t for t in triples if t in k])
        if gap.IsTransitive(h, points):
            assert h == alternating, (n, k)
            hits += 1
    assert total == {3: 2, 4: 5, 5: 5, 6: 16, 7: 7, 8: 50, 9: 34}[n]
    assert hits == 2  # A_n and S_n
    print(f"n={n} ({source}): {total} transitive classes, {hits} transitive H, all H = A_n")


def sample_sets(n, rng):
    symmetric = gap.SymmetricGroup(n)
    alternating = gap.AlternatingGroup(n)
    points = list(range(1, n + 1))
    triples = cycles(n)
    hits = 0
    for _ in range(2000):
        chosen = rng.sample(triples, rng.randint(1, min(n, len(triples))))
        h = symmetric.Subgroup(chosen)
        transitive = bool(gap.IsTransitive(h, points))
        assert transitive == (h == alternating), (n, chosen)
        hits += transitive
    print(f"n={n}: 2000 random sets, {hits} transitive and equal to A_n, {2000-hits} neither")


if __name__ == "__main__":
    print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
    for degree in range(3, 8):
        census(degree)
    if gap.LoadPackage("transgrp"):
        for degree in (8, 9):
            census(degree)
    else:
        print("GAP transitive groups library unavailable, skipping census for n=8,9")
    random_source = Random(138)
    for degree in range(3, 10):
        sample_sets(degree, random_source)
    group = gap.eval("Group((1,2,3),(4,5,6))")
    assert group.Size() == 9
    assert not gap.IsTransitive(group, list(range(1, 7)))
    print("S_6: (1 2 3) and (4 5 6) generate an intransitive group of order 9")
