# Notes on "All of it in one line"

Written by Opus 5.6, 2 January 2027. A draft: no second and third pass, no certificate, no independent review. The design is `series-memory`. The readings say what the product of two series counts, what names change, and what a linear recurrence knows of its solutions. Here the line is asked: for a waiting time, for a winner, for growth, for odd and even. And it is said what it does not know.

## Sources

Opened on 2 January 2027. "In a search result" means that only the extract was read.

| Sentence | Source |
|---|---|
| The bet, Penney 1969 | [Penney's game](https://en.wikipedia.org/wiki/Penney%27s_game) |
| Conway's rule | [arXiv 2404.06585](https://arxiv.org/abs/2404.06585), in a search result. The series for overlaps are in Guibas and Odlyzko, 1981, in a search result |
| Cartier and Foata 1969; machines that do several things at once | [Trace monoid](https://en.wikipedia.org/wiki/Trace_monoid) |
| André, nineteenth century; the triangle (Seidel 1877) | [Alternating permutation](https://en.wikipedia.org/wiki/Alternating_permutation) |
| Christol | [Automatic sequence](https://en.wikipedia.org/wiki/Automatic_sequence). "Around 1980" is from memory: papers of 1979 and 1980 |
| At least about N^(3/4) of each kind, 2026 | [arXiv 2611.10899](https://arxiv.org/abs/2611.10899), the abstract. Exactly: N^(3/4) divided by log N and by log log N |
| The pattern 1324: between 10.27 and 13.5 | [arXiv 1711.10325](https://arxiv.org/abs/1711.10325), in a search result. Better upper bounds were announced in 2026 |

Look again before the page goes online: both open questions, and the bound of 2026.

## Theorems

| Here | Entry |
|---|---|
| A function with a complex derivative in a disc has a power series that converges there | `ana.complex.analytic`, linked |
| Fractions and short memory | `comb.partitions.recurrence`, linked |
| One over the series of p(n), for odd and even | `comb.partitions.pentagonal`, only in "Still open" |

All other theorems are in `mathematics.yaml`, open. That binomial numbers are odd in a number of cases that is a power of two is old; the equation for races is also in the reading on names.

## On trust

Nothing that a proof here rests on. Told as news: Christol's theorem, the two open questions.

## Checked, and not

`check.mjs` counts words without each word of up to five letters, calculates all 56 chances between words of three letters, builds all piles of up to six dominoes on strips of four and five squares, goes through all rows of up to seven numbers, compares odd and even with the exact numbers up to 512, and finds the shortest rules. No other person has read the mathematics.
