# Notes on "Quick here, strong there"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Abstract" means that only the abstract was read.

| Sentence | Source |
|---|---|
| The upper bound 1.7813 for Grothendieck's constant, a preprint with the help of a computer | [arXiv 2609.20074](https://arxiv.org/abs/2609.20074), abstract |
| The lower bound raised in the twenty-sixth place, and 1.6769 of Davie and Reeds, 1984 and 1991 | [arXiv 2603.22616](https://arxiv.org/abs/2603.22616), abstract |
| Tables without sixteen ones: about $n^{5/3}$ is reached for four and four | [Erdős problems, Turán number for complete balanced bipartite graphs](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/TuranKrr.html), extract of a search |

From memory, without a source that was opened: Tusi in the thirteenth century; Mercator 1569; the areas of Greenland and Africa; that crystallographers use the best fit since the seventies (Kabsch 1976); the article of Trefethen, Trefethen, Reddy and Driscoll of 1993 and the growth by many thousands; the Nobel prize of 2022; Grothendieck 1953; Krivine's bound of 1977. Look at these again, and at "Still open", before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| A cross that remains a cross | `lin.svd.existence`, `lin.svd.uniqueness` | linked; proved here for the plane by the two wheels |
| The turn hidden in a table | `lin.svd.polar` | linked |
| Keeping only the largest | `lin.svd.low-rank` | linked |
| More than $2\sqrt2$ is impossible | `ana.quantum.tsirelson` | linked |
| Arrows are not much better than signs | `ana.interpolation.grothendieck` | linked, same with the constant 1.7822 |

The four readings of the design (`dev.lin.svd.*`) are on the working branch and not on this one, so the text does not name them.

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers the pieces, the formulas for the half axes against a walk round the circle, the places of the towers, the best fits with and without turning over, the pond, all parts of the table of signs with their bound, points and lines for q = 2, 3 and 5 at random, the four arrows at random, and the repaired calculation for one table. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
