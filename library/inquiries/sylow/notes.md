# Notes on "The blind waiter"

Written by Opus 5.6, 28 December 2026. Design: `sylow`.

## Sources

Opened on 28 December 2026, unless marked.

| Sentence | Source |
|---|---|
| The puzzle of the four glasses, solvable for powers of two | [Four glasses puzzle](https://en.wikipedia.org/wiki/Four_glasses_puzzle); [Kagey, arXiv 2210.09408](https://arxiv.org/abs/2210.09408). Known since Martin Gardner's column of 1979; Ehrenborg and Skinner, The Blind Bartender's Problem, 1995, is cited there |
| The game with differences is named after Ducci | [Ducci sequence](https://en.wikipedia.org/wiki/Ducci_sequence) |
| Sylow 1872 | from memory; the atoms name him |
| The number of $p$-elements is due to Frobenius | from memory. The proof here is the usual one by parts, written out by us |
| P. Hall 1928, M. Hall 1967, no $22$ for $p = 3$ and $p = 7$ | [Sambale, arXiv 1812.08988](https://arxiv.org/abs/1812.08988), introduction. That $15$ does not occur for $p = 7$ is a case of the theorem proved there on $2p + 1$ |
| Share of the numbers that occur tends to $0$ for odd $p$ | [Lucchini and Spiga, arXiv 2512.23390](https://arxiv.org/abs/2512.23390), abstract |
| McKay's conjecture is proved | [Cabanes and Späth, Annals of Mathematics 203-3, 2026](https://annals.math.princeton.edu/2026/203-3/p05) |
| Numbers of groups of order $1024$ and up to $2000$ | $49\,487\,367\,289$ in Kagey's article, section 4.4. [Counting groups](https://www.math.auckland.ac.nz/~obrien/research/gnu.pdf) still has the older number $49\,487\,365\,422$. The total $49\,910\,531\,351$ is from the atom `grp.classification.eg-census-of-small-groups`: the older total $49\,910\,529\,484$ with the corrected number for order $1024$ |
| Order $2048$: not known, and the number of those of exponent-$2$ class $2$ | [Conway, Dietrich and O'Brien, Counting groups](https://www.math.auckland.ac.nz/~obrien/research/gnu.pdf). So it is a lower bound, and not the best one known |
| Two manuscripts on the share of the groups that belong to $2$ | [arXiv 2610.11092](https://arxiv.org/abs/2610.11092) and [arXiv 2610.14509](https://arxiv.org/abs/2610.14509). We have not examined the proofs |
| Two switches with six positions: the list of 2022 and its mistake | The list is Example 27 of arXiv 2210.09408. We tested it through all plays: it fails, and no list is certain (proved in the text). The reason: a turn between two moves changes the order in which they act on the difference. Found by others before us: [the announcement](https://github.com/6/clank-lab/pull/220) says that a reader noticed it in December 2025 and that the author agreed |
| The answer for all $S$, claimed in November 2026 | the same announcement, which says that no expert has reviewed it. We have not seen the manuscript |

## Theorems

| Here | Atom | |
|---|---|---|
| Sylow | `grp.sylow.existence`, `grp.sylow.conjugacy`, `grp.sylow.counting`, `grp.sylow.containment` | the readings are linked; for eight teams proved in the text |
| Cauchy | `grp.actions.cauchy` | linked |
| A group of $p$-power size keeps a vector | `tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag` | linked, for the stairs of any table |
| Burnside, on elements of an abelian Sylow subgroup | `grp.extensions.burnside-fusion` | linked, and proved in the text |

The older questions are not answered here: `chains-and-triangular-matrices` (the word "stairs" is used for patterns on a table, without matrices) and `more-than-one-prime`.

## On trust

Nothing. Told as history: Hall and Hall, Lucchini and Spiga, McKay with Cabanes and Späth, the numbers of groups, the two manuscripts, the manuscript on switches. No argument leans on them.

## Checked, and not

`check.mjs` tests by numbers: the lists for two, four and eight glasses and for three dials, against all beginnings and all turns; that none exists for three, five and six glasses, nor for two dials with three positions, by following all sets of patterns that are still possible; the stairs; which patterns die out in rings with up to twelve places; three hundred rings of whole numbers for each length; the $315$ brackets and $4480$ seatings, and the four seatings with the same symmetries; the numbers of elements in the groups of up to eight things; parts of all moves of six things; the marked numbers; the icosahedron through the even moves of five things; the square; the two stranger switches.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps, in Chromium only.

Read again before this goes online: "Almost everything is two", the numbers of Sylow subgroups, and "Still open".
