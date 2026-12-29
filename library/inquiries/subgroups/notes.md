# Notes on "In between"

Written by Opus 5.6, 28 December 2026. Design: `subgroups`.

## Sources

Opened or searched on 28 December 2026.

| Sentence | Source |
|---|---|
| Kőnig 1936, Frucht 1939 | [Frucht's theorem](https://en.wikipedia.org/wiki/Frucht%27s_theorem), opened. The proof with tails is ours to write down, the idea is the usual one |
| Schreier in the twenties, Sims 1970 | [Schreier–Sims algorithm](https://en.wikipedia.org/wiki/Schreier%E2%80%93Sims_algorithm), opened; the twenties from memory |
| Golomb and Welch, more than fifty years | their paper is of 1970 (from memory). The proof of October 2026: abstracts of [arXiv 2610.34291](https://arxiv.org/abs/2610.34291) and 2610.33983, opened. A paper of the day after, arXiv 2610.34805, still speaks of the conjecture. Look again before this goes online |
| Scorza 1926 | quoted in [Rings as the unions of proper subrings](https://arxiv.org/abs/1001.3984): **search** |
| Covering numbers up to 129; seven never occurs; infinitely many missing for a family of groups | [Garonzi, Kappe, Swartz](https://arxiv.org/abs/1805.09047), Experimental Mathematics 2022: **search** |
| Neumann 1954 | from memory |
| Marton's conjecture, 2023 and 2025, $2K^{12}$ copies | [Annals 201 (2025)](https://annals.math.princeton.edu/2025/201-2/p05): **search**. [arXiv 2311.05762](https://arxiv.org/abs/2311.05762), abstract opened on 29 December 2026; the bound is its Theorem 1.2, as quoted in the review of 29 December |
| Olshanskii 1979: prime orders that may differ. 1982: one fixed large prime | [the announcement](https://www.mathnet.ru/eng/dan42623) and [the paper](https://www.mathnet.ru/eng/al1786). The two theorems as quoted in the review of 29 December 2026, which corrected the text here |
| Fifteen puzzle: Johnson and Story 1879, all even shuffles can be reached | [15 puzzle](https://en.wikipedia.org/wiki/15_puzzle), opened on 29 December 2026 |

## Theorems

| Here | Atom | |
|---|---|---|
| The algorithm of Schreier and Sims | `grp.permutation-groups.schreier-sims` | linked |
| Three places decide | `grp.linear.projective-line-triples-uniquely-related` | linked, statement read |
| Three subgroups can cover | `grp.foundations.false-never-union-of-three` | same example |
| Size times looks | `grp.actions.orbit-stabiliser-bijection` | near |
| Shifts by halves | `grp.zoo.pair-dyadic-rationals-and-two-power-roots` | near |

All other statements are in `mathematics.yaml`, without a certificate so far. Some of them (two subgroups, `A_4`, index two) are surely in the library under other names; the entries were not compared one by one.

## Checked, and not

`check.mjs` tests by numbers: all 256 paintings of the tile and the colours of its corners; the rules for even shuffles of three to five things; the net; the 120 orders, the staircase on all 720, and Schreier's elements; the grid for four pairs of arrows and the numbers of subgroups for $n \le 6$; both plans for wells; the lines on the boards; the law on less than one half more for all sets on six clocks and among six shuffles; the problems. What concerns infinite groups is argued and not calculated, and so is the net without colours.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Nothing is taken on trust. Marton's conjecture, Olshanskii's groups, the covering numbers and the theorem on wells with longer walks are told as history, and no argument needs them.

Changed on 29 December 2026 after the review by GPT-6.3 Astra. New tests: the board without a line, the word that doubles, the two maps for $p = 3$, and that five smaller subgroups are needed for the even shuffles of four cards. That every even shuffle of the fifteen pieces can be reached is quoted and not proved here.
