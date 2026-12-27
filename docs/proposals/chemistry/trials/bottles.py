"""A virtual lab tried without its bench: which bottle holds which pair? Standard library only.

Three bottles hold the three molecules with two of six equal places changed. The reader changes a third place in
each, separates what comes out, and may miss a product that makes up too small a share. The shape (six places on a
hexagon), the numbers of places and the counting are exact. The shares are invented: how strongly one place is
preferred is drawn at random, so this says how an argument behaves, and nothing about real yields.

Run: python3 docs/proposals/chemistry/trials/bottles.py
"""
from itertools import combinations, permutations
from math import exp
from random import Random

TURNS = [tuple((s * i + k) % 6 for i in range(6)) for s in (1, -1) for k in range(6)]


def kind(places):
    """The name of a pattern: the smallest of its images under the symmetries of the hexagon."""
    return min(tuple(sorted(g[i] for i in places)) for g in TURNS)


PAIRS = sorted({kind(p) for p in combinations(range(6), 2)})  # neighbours, one between, opposite
WAYS = {}  # for each pair, each product and the number of places that lead to it
for p in PAIRS:
    WAYS[p] = {}
    for k in set(range(6)) - set(p):
        t = kind(p + (k,))
        WAYS[p][t] = WAYS[p].get(t, 0) + 1
TRIPLES = sorted({t for w in WAYS.values() for t in w})


def run(rng, spread, threshold):
    """What the reader sees in each bottle: the products whose share reaches the threshold."""
    seen = []
    for p in PAIRS:
        share = {t: n * exp(rng.gauss(0, spread)) for t, n in WAYS[p].items()}
        whole = sum(share.values())
        seen.append(frozenset(t for t in share if share[t] / whole >= threshold))
    return seen


def by_presence(seen):
    """Trusts only what was found. A product has no name yet, only 'the same as in that other bottle'.
    Returns every way to name the bottles for which some naming of the products explains all that was found."""
    return [names for names in permutations(PAIRS)
            if any(all(new[TRIPLES.index(t)] in WAYS[p] for s, p in zip(seen, names) for t in s)
                   for new in permutations(TRIPLES))]


def bottles_with_two(seen):
    """What a hasty reader takes for the pair of neighbours: one bottle read alone, because it gave two products."""
    return [i for i, s in enumerate(seen) if len(s) == 2]


if __name__ == "__main__":
    n = 20000
    print("products of each pair, with the number of places leading to each:")
    for p in PAIRS:
        print("  ", p, WAYS[p])
    print(f"\n{n} readers a line\nspread  smallest share seen | all three named from what was found: right, not yet"
          " | one bottle with two products called 'neighbours': wrong")
    for spread in (0.5, 1.0, 1.5):
        for threshold in (0.10, 0.03, 0.01):
            rng, right, wrong, open_, twos, bad = Random(1874), 0, 0, 0, 0, 0
            for _ in range(n):
                seen = run(rng, spread, threshold)
                left = by_presence(seen)
                assert tuple(PAIRS) in left  # what was found never excludes the truth, so 'only one left' is right
                right += len(left) == 1
                open_ += len(left) > 1
                for i in bottles_with_two(seen):
                    twos += 1
                    bad += PAIRS[i] != PAIRS[0]
            print(f"  {spread:3}    {threshold:4.0%}  | {right / n:6.1%} {open_ / n:6.1%}"
                  f"  | {bad / twos:6.1%} of {twos}")
