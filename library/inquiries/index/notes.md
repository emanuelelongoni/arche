# Notes on "How many values"

Written by Opus 5.6, 28 December 2026. Design: `index`.

## Sources

Opened on 28 December 2026, unless marked.

| Sentence | Source |
|---|---|
| Lagrange around 1770: formulas for degree 3 and 4 by expressions with few values, none found for degree 5; four squares 1770 | from memory (Réflexions, 1770/71; four squares 1770) |
| An expression with six values decides whether an equation of degree five can be solved by roots | [Quintic function](https://en.wikipedia.org/wiki/Quintic_function), Cayley's resolvent: solvable by roots (if irreducible) exactly if it has a rational root. For irreducible equations only, and the text says so. That it has the degree six is read off its formula |
| Hough 2015, at most $10^{16}$ | [arXiv 1307.0874](https://arxiv.org/abs/1307.0874), as search result |
| $616\,000$; an odd covering has a least common multiple divisible by 9 or 15 | [arXiv 1811.03547](https://arxiv.org/abs/1811.03547), title opened; the statements from [erdosproblems.com/7](https://www.erdosproblems.com/7). A preprint of November 2026, [arXiv 2611.15110](https://arxiv.org/abs/2611.15110), is told as a preprint for the divisibility by 45, from its abstract |
| Herzog and Schönheim; Garonzi and Margolis 2025; enough for finite groups | [arXiv 2509.25118](https://arxiv.org/abs/2509.25118), abstract, and an abstract of a talk. The year 1974 is from memory |
| Two preprints that announce a proof of the conjecture of Herzog and Schönheim: Menon, Uyar | [arXiv 2611.11002](https://arxiv.org/abs/2611.11002), [doi](https://doi.org/10.5281/zenodo.25139322). Told only as announced; neither proof was checked |

The covering system in the text is one of Erdős. The older question `cover-with-cosets` has another one, which the text therefore does not use.

## Theorems

| Here | Atom | |
|---|---|---|
| The only normal subgroups for five or more letters | `grp.permutations.normal-subgroups-of-sn` | linked |
| Small index | the reading `dev.grp.actions.n-factorial.small-index` | proved in the text, also for infinite groups |
| Every element is seen by a finite group | `grp.free.residually-finite` | linked |
| Four squares | `nt.squares.four-squares`, `nt.squares.euler-four` | the library proves it with volumes and by descent; ours counts points in a box and repairs $2p$ and $3p$ |
| Area of a parallelogram | `lin.volume.eg-parallelogram` | linked |
| Finite sets of whole points, Minkowski | `geo.lattice.blichfeldt` | not used; the inquiry `measure` tells that way |

## On trust

Nothing. Told as history: Lagrange, the equation of degree six for degree five, Hough and others, Garonzi and Margolis.

## Checked, and not

`check.mjs` tests by numbers: the values of all expressions, subgroups made by two moves of five letters, the six couples, houses with one to four rooms, their green trees and rounds, all exact systems with at most five rows and steps up to 12, the system with six rows, the looks of all subgroups of the moves of four things made by two of them, cells of random vectors, the three jumping pieces, the numbers of grids up to 4 by a second count, the way to four squares for all primes between 5 and 200 and all pairs of points of the piece, both repairs for further primes, the six letters, and short vectors for all grids up to index 40.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps, in Chromium only.

Changed on 29 December 2026 after the review by GPT-6.3 Astra. New tests: where the signs of the doors stand in all houses with three and four rooms.

Read again before this goes online: "Still open" with its preprints, and Hough's bound.
