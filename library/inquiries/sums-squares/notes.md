# Notes on "On the dots"

Written by Opus 5.6 in the night from 29 to 30 December 2026.

The question of the design is "Which numbers are sums of squares, and in how many ways?" The page asks it as "Which squares and cubes have all their corners on the dots?" So the numbers of squares, two, three and four, are not chosen but come from the number of directions. "In how many ways" is left to the readings, which answer it fully.

## Sources

Opened on 30 December 2026, if nothing else is said.

| Sentence | Source |
|---|---|
| Conway, Rains and Sloane studied the question in 1999 | [arXiv math/0207177](https://arxiv.org/abs/math/0207177), the paper itself. Its Theorem 2 has the cases of 2 and 6 directions, its introduction the odd ones. The case of all $k$ is proved on the page |
| twins, one place in three | [Grain boundary](https://en.wikipedia.org/wiki/Grain_boundary). for the share and the name. The share for atoms at the corners and in the middles of the faces is proved on the page ("Try copper") and tested in `check.mjs`. Twins in copper: Lu and others, Science 304 (2004), 422, [doi 10.1126/science.1092905](https://doi.org/10.1126/science.1092905), of which only the abstract was read |
| tables with $\pm1$: 668 and eleven other sizes below 2000, August 2026; 61 open sizes up to 10000 | [arXiv 2610.27175](https://arxiv.org/abs/2610.27175), abstract and comment of version 3, 13 December 2026; [MathWorld](https://mathworld.wolfram.com/HadamardMatrix.html) has the list of the twelve sizes. Look again before release |
| no plane of order 10, reported in 1989 | [doi 10.4153/CJM-1989-049-4](https://doi.org/10.4153/CJM-1989-049-4), as in the reading on packs of cards, not opened again. [Lam's own account](https://lawrencecpaulson.github.io/papers/Lam_finite_Proj_plane_order_10.pdf) calls it an experimental result. [Bright and others, arXiv 2012.04715](https://arxiv.org/abs/2012.04715), 2020, repeat the search for words of weight 19 with certificates that programs can check, and report different numbers of cases. Both opened. The other cases (weights 15 and 16) they settled in papers that were not opened |
| nobody knows for 12, and no plane whose order is no power of a prime | the same reading. Look again before release |
| conference matrices, Belevitch, around 1950 | [Conference matrix](https://en.wikipedia.org/wiki/Conference_matrix) |
| Lagrange, Bruck and Ryser, Hadamard | usual names, not looked up |

## On trust

That there is no plane of order 10: it rests on an exhaustive calculation by computers, on a theorem about the code of such a plane, and on the way in which the cases were written for the programs. The page says that this was not checked here. The other statements in the table of sources about what is known or open are quoted too.

By a link to the library: Wilson's theorem and more tables with $\pm1$. Used as known: Fermat's little theorem, determinants, the inequality of Cauchy and Schwarz.

## Theorems

| Claim | Atom |
|---|---|
| Areas of squares on the dots | `nt.squares.which` |
| Primes that are sums of two squares | `ring.gauss.fermat`; the proof by a pattern that survives a quarter turn is new here |
| Four squares | `nt.squares.four-squares`; the proof is that of `nt.squares.four-squares.proof-lattice-in-a-ball`, with balls that overlap instead of Minkowski's theorem, and with nested cubes instead of numbers without square factors |
| Product of four squares | `nt.squares.euler-four`; here by nesting cubes, without the formula |
| The exchange | `geo.projective.bruck-ryser.proof`, `tech.solve-for-one-piece-at-a-time` |
| Packs of cards | `geo.projective.bruck-ryser` |
| Tables with $\pm1$ | `comb.algebraic.hadamard` |
| Weighing | the exercise `x.prob.line.four-weighings` has the plan for four things and the bound; the converse and the case of three things are new here |
| Turning space by four numbers | `geo.quaternions.rotation` |

The others are in `mathematics.yaml`. Certificates were not looked at for each.

## Neighbours

The nine readings of the inquiry have the descent, gaps, numbers of ways, circles, three squares and the Hurwitz quaternions. The reading "When does a plane made only of points and lines have coordinates?" has the pack of cards and the proof for 43 cards. The page tells this proof again, shortly, because the exchange was found here for cubes, and then asks what the test does not see. The treatise on cutting squares finds the two squares with a rectangle.

New here, as far as the library was searched: the question itself, the turning pattern, squares in space, the law on the number of directions, askew cubes as a product of two tables of signs, the dots that meet, and why the test is complete for cubes.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text: areas up to 400, patterns for all $p < 60$, squares and cubes in space with areas up to 25, all turns of the piece, the balls' result for all odd primes below 60, the formulas for askew cubes, askew edges up to 21, the exchange for all choices of signs, all plans for two and three things, the smallest variances for three things, the pack with seven cards, and the problems at the end. One Opus 5.6 session that did not write the page has reviewed it twice. The half turn in "Try mirror", the conditions on packs of cards, the piece with the pack, the expressions in the exchange and the standard names go back to its report. Not checked: the mathematics by an independent reviewer from outside, and no Lean. Safari, Firefox and a real phone were not tried.
