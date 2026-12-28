# Notes on "Corners, walls and water"

Written by Opus 5.6, 27 December 2026.

## Sources

Opened on 27 December 2026. The articles of the encyclopaedia are not original sources. The papers of Dehn, Sommerville, Motzkin, McMullen, Klee and Minty, Dantzig, Steinitz, Tietze, Dewdney and Vranch, Blind and Mani, and Santos were not opened.

| Sentence | Source |
|---|---|
| Dehn 1905 for the dimensions 4 and 5, Sommerville 1927 | [Dehn–Sommerville equations](https://en.wikipedia.org/wiki/Dehn%E2%80%93Sommerville_equations) |
| Motzkin 1957, McMullen 1970 | [Upper bound theorem](https://en.wikipedia.org/wiki/Upper_bound_theorem) |
| Tietze 1905; Dewdney and Vranch 1977 for the points $(t, t^2, t^3)$ | Erickson and Kim, [Arbitrarily large neighborly families of congruent symmetric convex 3-polytopes](https://arxiv.org/abs/math/0106095) |
| Dantzig 1947 | [Simplex algorithm](https://en.wikipedia.org/wiki/Simplex_algorithm). The method took its form over about a year |
| Klee and Minty about 1972, for Dantzig's rule; fast in practice | [Klee–Minty cube](https://en.wikipedia.org/wiki/Klee%E2%80%93Minty_cube). The paper was printed later |
| Blind and Mani 1987, Kalai 1988 | Kaibel, [Reconstructing a simple polytope from its graph](https://arxiv.org/abs/math/0202103), abstract |
| Hirsch 1957, Santos 2010, dimension 43 and 86 walls | [Hirsch conjecture](https://en.wikipedia.org/wiki/Hirsch_conjecture) |
| The preprint of November 2026 | "Superpolynomial graph diameter of simple polytopes", OpenAI, 24 November 2026, abstract and introduction, and a post by Gil Kalai of 28 November 2026 |
| Steinitz 1906; dimension four not known | Ziegler, [Face numbers of 4-polytopes and 3-spheres](https://arxiv.org/abs/math/0411400); the second also Nevo, [arXiv 2612.21494](https://arxiv.org/abs/2612.21494) |
| Billera, Lee and Stanley 1979 | [Simplicial sphere](https://en.wikipedia.org/wiki/Simplicial_sphere) |

**Look again before this goes online:** the sentence on the preprint of November 2026. As far as was seen it has not passed a review. The text gives the month and no author.

The proof of the bound (first wall, sum over all walls) is McMullen's in the form that is usual today, told for walls instead of corners. The direct count of the corners of the solid of polynomials, the formula for the ball and the task on the borders were worked out for this text. None of them is claimed to be new.

## On trust

Nothing in the main line. The section "Still open" reports results without proof.

## Theorems

These atoms say something near to a claim of the text. Titles and statements were read, and not compared word by word. Their certificates were not looked at. They are on the branch `claude/inquiry-uniform-fibres`.

| Claim | Atom |
|---|---|
| At a simple corner any $k$ edges span one face | `geo.walls.simple` |
| Euler's equation | `geo.polytopes.euler` |
| $f_k = \sum \binom ik h_i$ and $h_i = h_{d-i}$ | `geo.polytopes.dehn-sommerville` |
| Simple solids in space, dimension four by pairs of walls | `geo.walls.three-counts`, `geo.walls.pairs` |
| The bound and that it is reached | `geo.walls.upper-bound`, `geo.walls.upper-bound-reached`, `geo.polytopes.cyclic` |
| The net of a simple solid; two solids with one net | `geo.polytopes.kalai`, `geo.polytopes.false-graph` |
| Problems: seven edges, orders of the cards, two yards | `x.geo.walls.seven-edges`, `x.geo.walls.orders`, `x.geo.walls.two-polygons` |
| Many demands and few corners; the mixes of finitely many points are a solid (in the task on two triangles) | `geo.walls.cross`, `geo.polytopes.two-descriptions` |

No atom was found, by a search through names and words, for these: the solid of polynomials with its corners counted as dominoes; countries of nearest points and their borders; the points $(t, t^2, t^3)$; the squeezed cube; regions counted at their lowest point.

## Neighbours

"The price of a turn" and "Around nothing" have $V - E + F$ for surfaces. Here the equation is only a consequence of the sinking. "Few points decide" is about sets that meet; here only the lists of demands are common. "One colour more" has the colours of maps in the plane; here one sentence says that space needs any number.

## Checked, and not

`check.mjs` tests by numbers: the count after random cuts; the numbers $h_i$ of three simple solids for 200 directions each; the pyramid; two yards with 3 to 7 sides; the corners of the solid of polynomials, by trying all choices, for dimensions 2 to 7 and up to 12 walls, against the formulas, the dominoes and the sum of the bounds; the borders of random towns; the ball for 500 pairs; the way through all corners of the squeezed cube up to dimension 10; all arrows on the net of the cube, and that the good ones find exactly the six walls; the two triangles; the problems on edges, regions and orders. It proves none of the general statements. The bound itself, the moving of the walls and the task "found" were only read.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. A script brought every piece to its goal at 1100 and 390 pixels and measured that its height does not change. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody has reviewed the mathematics independently.
