# Notes on "What is left over"

Written by Opus 5.6, 29 December 2026.

## Sources

Opened on 29 December 2026. The papers of Ore, Dixon, Babai, Jordan, Diaconis, Graham and Kantor, and Babai and Seress were not opened.

| Sentence | Source |
|---|---|
| Ore 1951, who settled the even shuffles in the same paper, and the proof of 2010 | Liebeck, O'Brien, Shalev and Tiep, [The Ore conjecture](https://ems.press/journals/jems/articles/3979), abstract, and the introduction in the authors' [version on the net](https://www.ma.ic.ac.uk/~mwl/ORECOMPLETESUBMIT.PDF). Noboru Ito had the even shuffles in the same year ([Malle's lecture](https://bourbaki.fr/TEXTES/1069.pdf)) |
| Dixon 1969, his conjecture $1 - \frac1n$, Babai 1989 | Eberhard and Virchow, [arXiv 1611.02501](https://arxiv.org/abs/1611.02501), introduction |
| The two riffles of 52 cards make $2^{26} \cdot 26!$ shuffles | Theorem 1.1 (c) in Xia, Zhang, Zhang and Zhu, [arXiv 2304.01037](https://arxiv.org/abs/2304.01037), quoting Diaconis, Graham and Kantor 1983. `check.mjs` counts the same number |
| Jordan 1878, without a number for the bound | Müller, [arXiv 2603.15813](https://arxiv.org/abs/2603.15813) |
| Babai and Seress 1992, who call the case of the even shuffles folklore; Helfgott and Seress 2014 | Helfgott and Seress, [arXiv 1109.3550](https://arxiv.org/abs/1109.3550), introduction |
| The preprint of December 2026 | [hexagonmath 2612.04299](https://hexagonmath.org/2612.04299v2), abstract and the remark on how it was made |
| Thompson's conjecture, August 2026 | [arXiv 2608.17891](https://arxiv.org/abs/2608.17891), abstract |

**Look again before this goes online:** the two sentences on papers of 2026. As far as was seen neither has passed a review.

The proof that small turns commute is the usual one after Frobenius and Bieberbach, with a simple count of matrices in place of a volume. The proof of the law on two full rings, the bound for a common fixed place, the way through five moved things, the way to $60°$ by the four moves and the task on the smallest share were worked out for this text. None of them is claimed to be new. The idea to look for the border at $60°$ came from the first reviewer, an Opus 5.6 subagent.

## On trust

Nothing in the main line. Reported without proof, and said so: the results of Ore and his successors, Dixon and Babai, Diaconis, Graham and Kantor (that the two riffles make *all* shuffles that respect the partners), Jordan on blocks (an atom), the list of the finite groups of turns of space (an atom), from which it follows that there is no room for the even shuffles of six things, and the section "Still open".

## Theorems

| Claim | Atom |
|---|---|
| One place in common gives a ring of three | `grp.permutations.commutator-shrinks-support` |
| The even shuffles are made of rings of three, and are simple for $n \ge 5$ | `grp.renaming.three-cycle`, `grp.permutations.an-simple` |
| Even shuffles as single differences | `grp.permutations.commutators-in-sn` |
| The even shuffles of five things on fewer things | `grp.permutations.small-index-in-an` |
| A ring of three and no blocks | `grp.permutation-groups.jordan` |
| Finite groups of turns of space | `grp.linear.finite-subgroups-of-so3` |

These atoms say something near to a claim of the text. The claims that differ from them, or that have no atom, are in `mathematics.yaml`.

## Neighbours

The readings of the same inquiry have the hundred cards, the parcel in a circle, the values of formulas and the hotel without end. Two of them are linked and not told again. New here: puzzles with rings, the count of uses, two full rings, two shuffles at random, the riffles that keep partners, the border at $60°$ and the finite groups in more dimensions. "The price of a turn" has the finite groups of turns by counting; here one part of them comes from the four moves, without counting. The long pages "cycles" and "homs" have the sign and the solution of equations.

## Checked, and not

`check.mjs` tests by numbers: the rings that cross once for all sizes from 2 to 7; the bound of three times the overlap for 4000 pairs; the way to a ring of three, by the prescribed choices, for every shuffle of five, six or seven things that moves something; two full rings for every even shuffle of up to seven things and for 200 packs of 52 cards; the riffles and their count; the common fixed place for up to five things; the 140 repetitions; small times small for 3000 pairs of turns; the formula for the angle, that less is left up to $60°$, on a grid of angles; the smallest share for eight cards; the hotel; the uses that the machine counts; the table, the cube, and the slides. It proves none of the general statements.
