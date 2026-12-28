# Notes on "One out, one in"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Search" means that the sentence was read in the extract of a search, and the original was not opened.

| Sentence | Source |
|---|---|
| Shannon's game, around 1950 | [Shannon switching game](https://en.wikipedia.org/wiki/Shannon_switching_game), and [a thesis](https://dspace.cuni.cz/handle/20.500.11956/210161), search. The sources give 1949 to 1951 |
| Equal angles: the bound is reached in 2, 3, 7 and 23 dimensions, others are not known | [arXiv 1809.05739](https://arxiv.org/abs/1809.05739), and [1311.3219](https://arxiv.org/abs/1311.3219) for the 276 lines, search |
| A construction with more than $2.2304^n$ cards, November 2026 | Lu, [arXiv 2611.30110](https://arxiv.org/abs/2611.30110), abstract, a preprint |

The number of Bernoulli was calculated again in `check.mjs`. From memory, without a source that was opened: Bernoulli's sentence about half of a quarter of an hour (*Ars conjectandi*, 1713), Cramer and Euler around 1750, Pascal's age, Ellenberg and Gijswijt after Croot, Lev and Pach in May 2016, Tao's form of the proof, and that 20 is the largest number of cards in the game Set. Look at these again, and at "Still open", before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| One out, one in | `lin.exchange.steinitz` | linked |
| Trees and forests; greed | `comb.matroids.graphic`, `comb.matroids.greedy` | the claims here are stronger or of another kind, see `mathematics.yaml` |
| Lines with equal angles | `comb.algebraic.equiangular` | same |
| Losing nothing and reaching everything | `lin.dimension.injective-iff-surjective` | same |
| Cards without a line | `comb.algebraic.cap-set` | same, with 2.756 in place of 2.76. The atom proves it by the rank of a table, the text by slices |
| Bases of the same size in the infinite case | `lin.further.basis-size` | linked |
| One is two | `mod.first.eg-no-rank` | linked, for the ring of all linear maps of a space with an endless basis |
| A needle in every direction | `comb.algebraic.kakeya` | the case of the plane |
| Nine points over an algebraically closed field | `geo.plane-curves.nine-points` | here with lines and real numbers |

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers the pieces (the game against every play of the scissors, all nets of seven villages, the six lines, the ninth point for each choice of eight, all sets of cards without a line), and the problems in small cases. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
