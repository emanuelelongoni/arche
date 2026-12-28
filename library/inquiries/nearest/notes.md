# Notes on "The smallest correction"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Abstract" means that only the page with the abstract was read.

| Sentence | Source |
|---|---|
| Kaczmarz 1937, found again in 1970 by Gordon, Bender and Herman | the article on the Kaczmarz method in Wikipedia, with its references |
| Jordan and von Neumann 1935 | On inner products in linear, metric spaces, [Annals of Mathematics 36, 719–723](https://doi.org/10.2307/1968653), bibliographic data and later papers that cite it. The proof in the text is written out here |
| Müntz 1914 | the article on the theorem of Müntz and Szász in Wikipedia |
| Sets in which every point has one nearest point; the question of Efimov, Stechkin and Klee; the manuscript of December 2026 | Bardamov and Skvortsov, [Nonconvex Chebyshev sets in real Hilbert spaces](https://arxiv.org/abs/2612.13653), version 1 of 8 December 2026, introduction. Section 5 and the [authors' formal version](https://github.com/iuraskvortsov/chebyshev-hilbert-lean) report checks by Lean and by a second program, Nanoda; the formal statement for the space of square-summable sequences was read, the check was not repeated. No review by an expert was found. The authors say that artificial intelligence was used |
| Grids: hard even if the factor stays well below the square root of $n$ | several manuscripts of 2026, among them Hair and Sahai, [arXiv 2612.12869](https://arxiv.org/abs/2612.12869) (abstract; on the shortest vector), and the article on lattice problems in Wikipedia, which says that hardness for the shortest vector gives the same hardness for the nearest one |

From memory, without a source that was opened: Euler 1737 on the primes, that the exact nearest point of a grid is NP-hard. Both paragraphs of "Still open" describe news of December 2026: read them again before the text goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. Titles were compared, not every word, and no certificate was looked at. The right angle and the formula with perpendicular arrows stand in the cluster `lin.nearest` (readings `dev.lin.nearest.shadow.stick-and-table`, `.steps.parabola-and-lines`, `.best.three-points`). The best line through points and how certain it is are left to the inquiry on that subject. `spectral` has other uses of symmetrical tables, `helly` the nearest point of a convex set in finite dimension.

`mathematics.yaml` lists what no atom was found to hold, and the law of the right angle because the whole text rests on it.

Nothing is on trust. The theorem of Jordan and von Neumann is `lin.nearest.parallelogram`, written with this text on 28 December 2026; its proof has no certificate yet. Used and said to be known: every continuous function on an interval can be approximated by polynomials, the sum over the primes is infinite.

## Checked, and not

`check.mjs` tests by numbers the hill and its best heights, 200 random nearest points, the currents, the method with 2, 4 and 8 directions against the solution that is nearest to the empty picture, a ghost for four directions, contradictory equations, the functions with bends, the distance of a missing power and the coefficients for 100 choices, the three averages, the shapes that touch a line, rounding in the grid, and the problems. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece and brought it to its goal. Safari, Firefox and a real phone were not tried. The claims in `mathematics.yaml` have Lean certificates by GPT-6.3 Astra (28 December 2026), compared with the claims by Opus 5.6. Nobody has reviewed the text independently.
