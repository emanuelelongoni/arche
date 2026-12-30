# Notes on "What may still follow"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source |
|---|---|
| Shannon 1948: the telegraph with 2, 4, 3 and 6 units, no two spaces together, the equation with 2, 4, 5, 7, 8, 10 and the value 0.539; the chances of the freest writer (Theorem 8) | C. E. Shannon, [A Mathematical Theory of Communication](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x), Sections 1 and 8, read in the copy on people.math.harvard.edu |
| Compact disc: at least two and at most ten zeros between ones, 8 bits as 14 signs and 3 more, 17 in all | [Wikipedia, Eight-to-fourteen modulation](https://en.wikipedia.org/wiki/Eight-to-fourteen_modulation) |
| Hard discs with (2, 7) and the rate 1/2 | [Wikipedia, Run-length limited](https://en.wikipedia.org/wiki/Run-length_limited) |
| Adler, Coppersmith, Hassner 1983: for a rule of finite type and p/q at most its freedom there is such a machine with a bounded look when reading | B. Marcus, R. Roth, P. Siegel, [An Introduction to Coding for Constrained Systems](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/chapters1-9.pdf), Theorems 4.1 and 4.8, read there |
| Parry 1964: only one freest writer among all, for finitely many connected places | abstract of R. Burton, J. Steif, [Non-uniqueness of measures of maximal entropy](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/nonuniqueness-of-measures-of-maximal-entropy-for-subshifts-of-finite-type/DC241B7D4FC7CCFCF6DEEAB3EB798359), opened by the reviewer; the year 1964 (Trans. Amer. Math. Soc. 112, 55 to 66) from the bibliography of the book by Marcus, Roth and Siegel; Parry's paper itself was not opened |
| The machine with weights 2 and 1 | found by our own calculation; it is also Example 5.1 with Figure 5.13 of the book by Marcus, Roth and Siegel |
| Krieger 1974: exactly two for the brackets | reported in [arXiv 2310.18855](https://arxiv.org/abs/2310.18855), Section on the Dyck shift, read there |
| Baxter 1980, hexagons, 1.395486; no exact solution for squares | [Wikipedia, Hard hexagon model](https://en.wikipedia.org/wiki/Hard_hexagon_model) |
| The digits 1.503048...; no closed form known | [OEIS A085850](https://oeis.org/A085850) and [MathWorld](https://mathworld.wolfram.com/HardSquareEntropyConstant.html), seen in a search; the first digits are calculated in `check.mjs` |
| A paper of 2025 with more digits | K. Liang, [arXiv 2507.04007](https://arxiv.org/abs/2507.04007), abstract |
| One way for z < 2.538, several for z > 5.3506, supposed change near 3.796 | A. Blanca, Y. Chen, D. Galvin, D. Randall, P. Tetali, [arXiv 1611.01115](https://arxiv.org/abs/1611.01115), abstract, version of March 2018; the first number is by Sinclair, Srivastava, Štefankovič and Yin |
| Berger 1966 | [Wikipedia, Wang tile](https://en.wikipedia.org/wiki/Wang_tile) |
| Which numbers are the freedom of a sheet | M. Hochman, T. Meyerovitch, [arXiv math/0703206](https://arxiv.org/abs/math/0703206), abstract |

**Look again before this goes online:** the two bounds for z. A search on 30 December 2026 showed unreviewed claims of 2026 for better ones (uniqueness up to 2.580, several ways from 4.75 on), none of which could be opened as a paper. The text says "in the paper of 2018 that we have quoted".

## On trust

Nothing in the main line. Told as history: the general theorem on machines, Parry's uniqueness among all writers, Krieger's "exactly two", the freezing of the sheet, Berger, Hochman and Meyerovitch, Baxter.

Used without a proof in the text: the law of large numbers for the pairs in the second half of the task `tenth`, and that the number for sheets is a limit in both directions.

## Theorems

| Claim | Entry |
|---|---|
| Kept row and column, simple root | `lin.positive.frobenius` |
| Limit of the roots | `ana.series.fekete` |
| All large numbers are sums of the lengths | `prob.chains.aperiodic.proof` |
| Only one stationary distribution | `lin.positive.frobenius`, for the transposed table of chances |
| A smaller entry | `lin.positive.monotone` |
| A row of magnets | `prob.ising.one-dimension` |
| Freezing for magnets in a sheet | `prob.ising.peierls` |
| Finitely many futures | `top.symbolic.sofic` |
| Growth of a rule by a matrix | proved here; also `top.symbolic.perron` |
| Rayleigh's quotient for symmetric tables | used in the task `below`, stated there |

What else the text states and proves is in `mathematics.yaml`, without a certificate.

## Neighbours

The readings of `positive-matrices` ask what a table without negative entries does: a kept direction, zeros, bounds, an economy, links, a timetable. Here the tables count, and the question is the freedom. The page `lin.positive.frobenius` treats the clock, which is left out here. The entries `prob.entropy.*` treat independent choices and prefix codes; the entries `top.symbolic.*` have the growth of shifts of finite type in the language of dynamics. No reading, treatise or inquiry on the branch treats rules for rows, coding for discs or the freest writer (searched on 30 December 2026).

## Checked, and not

`check.mjs` counts rows for all 256 rules by blocks of three, tests the machine on all rows of ten bits and with every single scratch, the ceiling for coins, the law of the freest writer on 200 tables with weights and writers by chance, the prices, the brackets up to length 7, and the bounds for sheets up to the width 10. Not tested by a computer: the proofs.
