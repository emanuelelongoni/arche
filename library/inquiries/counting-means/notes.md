# Notes on "As many, and nobody counted"

Written by Opus 5.6, 2 January 2027. A draft: no second and third pass, no certificate, no independent review. The design is `counting-means`. The readings say what a count is, give the rules for sums and products, count tables in two ways, and count what overlaps. Here two things are compared without a number: by matchings that are calculated with, by pairs of plus and minus, by chance. At the end stand two things that are equally many for no fair reason.

## Sources

Opened on 2 January 2027. "In a search result" means that only the extract was read.

| Sentence | Source |
|---|---|
| Euler 1748, Glaisher 1883 | [Glaisher's theorem](https://en.wikipedia.org/wiki/Glaisher%27s_theorem) |
| Euler saw the staircase numbers in 1740 and had a proof in 1750 | [Bell](https://arxiv.org/abs/math/0510054) and a paper of Andrews and Bell, in a search result |
| Franklin 1881 | [Pentagonal number theorem](https://en.wikipedia.org/wiki/Pentagonal_number_theorem) |
| Rogers 1894, Ramanujan | [Rogers–Ramanujan identities](https://en.wikipedia.org/wiki/Rogers%E2%80%93Ramanujan_identities) |
| Garsia and Milne | [Pak's survey](https://www.math.ucla.edu/~pak/papers/psurvey.pdf), in a search result. The year 1981 is that of the paper |
| Morris 1977 | [Approximate counting](https://en.wikipedia.org/wiki/Approximate_counting_algorithm) |
| Knuth 1975 | [Estimating the efficiency of backtrack programs](https://www.ams.org/journals/mcom/1975-29-129/S0025-5718-1975-0373371-6/home.html), in a search result |
| Tables and piles, no matching known | [arXiv 2312.03564](https://arxiv.org/abs/2312.03564); still so in [arXiv 2612.19942](https://arxiv.org/abs/2612.19942), both in a search result |
| 27 queens | [World records](http://www.nqueens.de/sub/WorldRecord.en.html) and TU Dresden, in a search result |

Look again before the page goes online: both open questions, and whether 28 queens have been counted.

## Theorems

| Here | Entry |
|---|---|
| The staircase | `comb.partitions.pentagonal`, linked; Franklin's moves are given in full |
| The same formula for every prime number | `comb.partitions.gaussian`, linked |

All other theorems are in `mathematics.yaml`, open. Some of them are close to entries: `odd-different` to `comb.partitions.odd-distinct` and `x.comb.partitions.repeated-parts`, `few-before` to `comb.partitions.recursion`, `closed-sets` and `backwards` to `comb.partitions.gaussian`, `in-no-club` to `comb.tally.exactly`. They are listed because the statement here is in other words, or says more.

## On trust

Nothing that a proof here rests on. Told as news: the identities of Rogers and Ramanujan, tables and piles.

## Checked, and not

`check.mjs` joins and breaks all sums up to 20, walks 2,000 times, moves all staircases up to 40, calculates p(100) both ways, counts closed sets for up to four lamps, goes through the whole tree of the queens, calculates the fingers exactly up to 199 cars, and tries all 720 matchings for three people. No other person has read the mathematics.
