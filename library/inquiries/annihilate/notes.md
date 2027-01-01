# Notes on "Nothing new"

Written by Opus 5.6, 28 December 2026 to 2 January 2027. This is a first draft: no second session has lifted it yet.

## Sources

| Sentence | Source |
|---|---|
| Straubing 1983, the proof by exchange | [doi 10.1016/0012-365X(83)90164-4](https://doi.org/10.1016/0012-365X(83)90164-4): abstract and bibliography through a search, the paper itself was not opened. The proof here was worked out again |
| Berlekamp for codes, Massey 1969 for boxes | [Berlekamp and Massey](https://en.wikipedia.org/wiki/Berlekamp%E2%80%93Massey_algorithm), Wikipedia, read through a summary |
| Wiedemann 1986 | [the paper](https://www.csd.uwo.ca/~mmorenom/CS424/Ressources/WIEDEMANN-IEEE-1986.pdf), abstract through a search |
| Amitsur and Levitzki 1950, Rosset 1976 | [Wikipedia](https://en.wikipedia.org/wiki/Amitsur%E2%80%93Levitzki_theorem) and the [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Amitsur-Levitzki_theorem), search |
| Corominas and Sunyer i Balaguer 1954 | [arXiv 0704.3232](https://ar5iv.labs.arxiv.org/html/0704.3232), introduction, read through a summary |
| Drensky's two equations for two rows, Kemer 1987, no list for three rows | Drensky's survey, [arXiv 2007.13634](https://arxiv.org/abs/2007.13634), opened |
| Two rows: no method decides whether zero can be made | Quartz, Shevchenko, De Sterck and Liu, [arXiv 2611.06562](https://arxiv.org/abs/2611.06562), abstract opened. The proof was not checked here, and we found no report that others have |
| Three rows, since 1970 | the same abstract |

From memory: that the theorem on bounded degrees is due to Kaplansky, and that Amitsur and Levitzki's first proof was a long calculation. Look at "Still open" again before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| The shortest equation and its multiples | `lin.annihilate.equation` | linked |
| A vector with the whole minimal polynomial | `lin.annihilate.vector` | linked, used in "A bound is enough" |
| Cayley and Hamilton | `lin.charpoly.cayley-hamilton` | linked; proved here in another way |
| Traces zero, so nilpotent | `lin.charpoly.nilpotent-traces` | proved here again by the exchange, and over rings in which one can divide |
| Anticommuting letters | `lin.exterior.power` | linked |
| Derivative on polynomials | `lin.annihilate.false-vector-by-vector` | linked |
| Baire | `top.baire.nested` | linked; the text uses it for closed sets, by taking complements within the closed set X, which is complete |

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers: the knight's list; the shortest rule of all 256 lists of eight signs against all rules; the period of the twenty boxes; the theorem on loops and Newton's formulas for random tables up to four rows; the exchange on every pair in nets of three and of four points; the cube; the sum over all orders for one to three rows and two to six tables, and the staircase up to four rows; the lists with a zero below each place; the dominoes; rank one. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
